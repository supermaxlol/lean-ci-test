import MedianStrategyProof

/-! Stage 756 (draft): learning from the bottom reaches the least foreseen profile (684/697/707's open item "that the
least profile is the one reached by adaptive learning"; T4 of CLOSE_PLAN_2).

(i)   `kleene_cube`: for a monotone self-map `f` of the cube `[0,1]^J`, the iterates from `0` rise, stay below every
      pre-fixed point, and converge coordinatewise to their supremum `s`. If `f` is continuous from below along
      rising sequences, `s` is a fixed point and the LEAST pre-fixed point (Kleene's theorem written out on the cube).
(ii)  `rmed_mono`, `rmed_cont`: the lowest weighted median (712's `rmed`) is monotone in the favourites and
      continuous from below along rising sequences (the lower set at the limit equals the lower set at some finite
      date, because there are finitely many voters).
(iii) `least_from_bottom`: adaptive learning `τ_{n+1, j} = rmed (w_j) (fav_j(τ_n))` from `τ_0 = 0`, with monotone
      favourites (707's assumption), rises and never overshoots any foreseen profile. If, in addition, favourites
      are continuous from below in the anticipation, it converges to a foreseen profile that lies below every
      foreseen profile: it reaches EXACTLY 707's least foreseen profile.
(iv)  `reacting_cycle` (NEGATIVE, 697's reacting weights): two voters with favourites 0 and 1 and weights `(τ, 1 − τ)`
      that react to the anticipated rate. Learning from 0 alternates 0, 1, 0, 1, ... for ever, although `τ = 1/2` is
      a foreseen rate. So (iii) needs weights that do not react against the favourites.
Not claimed: learning from other starting points (from the top it reaches the greatest profile by the dual argument,
on paper); a general monotonicity condition for reacting weights (sufficient: the weight share of `{fav ≤ m}` does not
rise with the anticipation, for every `m`; on paper); favourites that jump upward (then the limit can be a
non-foreseen profile; the unconditional part (iii) still holds).
Status: PROVED (REPL-clean 2026-12-02). -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Finset Set Filter Topology

namespace LeastFromBottom
open ControlVotesForeseen SelectProfile ForeseenLoop RetentionVote MedianStrategyProof

section cube
variable {J : Type*} {f : (J → ℝ) → (J → ℝ)}

lemma zero_cube : (0 : J → ℝ) ∈ cube J := fun _ _ => ⟨le_rfl, zero_le_one⟩

lemma iter_cube (hmap : ∀ τ ∈ cube J, f τ ∈ cube J) : ∀ n, f^[n] 0 ∈ cube J := by
  intro n
  induction n with
  | zero => exact zero_cube
  | succ n ih => rw [Function.iterate_succ_apply']; exact hmap _ ih

lemma iter_mono (hmap : ∀ τ ∈ cube J, f τ ∈ cube J)
    (hmono : ∀ τ ∈ cube J, ∀ τ' ∈ cube J, τ ≤ τ' → f τ ≤ f τ') : Monotone fun n => f^[n] 0 := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact fun j => ((hmap 0 zero_cube) j (mem_univ _)).1
  | succ n ih =>
      have ih' : f^[n] 0 ≤ f^[n + 1] 0 := ih
      have e1 := Function.iterate_succ_apply' f (n + 1) (0 : J → ℝ)
      have e2 := Function.iterate_succ_apply' f n (0 : J → ℝ)
      show f^[n + 1] 0 ≤ f^[n + 1 + 1] 0
      rw [e1, e2]; rw [e2] at ih'
      exact hmono _ (iter_cube hmap n) _ (hmap _ (iter_cube hmap n)) ih'

lemma iter_le (hmono : ∀ τ ∈ cube J, ∀ τ' ∈ cube J, τ ≤ τ' → f τ ≤ f τ') (hmap : ∀ τ ∈ cube J, f τ ∈ cube J)
    {p : J → ℝ} (hp : p ∈ cube J) (hfp : f p ≤ p) : ∀ n, f^[n] 0 ≤ p := by
  intro n
  induction n with
  | zero => exact fun j => (hp j (mem_univ _)).1
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hmono _ (iter_cube hmap n) _ hp ih).trans hfp

/-- (i) Kleene on the cube. -/
theorem kleene_cube (hmap : ∀ τ ∈ cube J, f τ ∈ cube J)
    (hmono : ∀ τ ∈ cube J, ∀ τ' ∈ cube J, τ ≤ τ' → f τ ≤ f τ')
    (hcont : ∀ τ : ℕ → J → ℝ, Monotone τ → (∀ n, τ n ∈ cube J) →
      f (fun i => ⨆ n, τ n i) ≤ fun i => ⨆ n, f (τ n) i) :
    (fun i => ⨆ n, (f^[n] 0) i) ∈ cube J ∧ f (fun i => ⨆ n, (f^[n] 0) i) = (fun i => ⨆ n, (f^[n] 0) i) ∧
      (∀ p ∈ cube J, f p ≤ p → (fun i => ⨆ n, (f^[n] 0) i) ≤ p) ∧
      ∀ j, Tendsto (fun n => (f^[n] 0) j) atTop (𝓝 (⨆ n, (f^[n] 0) j)) := by
  set x : ℕ → J → ℝ := fun n => f^[n] 0 with hx
  have hxc : ∀ n, x n ∈ cube J := iter_cube hmap
  have hxm : Monotone x := iter_mono hmap hmono
  have bdd : ∀ j, BddAbove (range fun n => x n j) := fun j =>
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (hxc n j (mem_univ _)).2⟩
  set s : J → ℝ := fun i => ⨆ n, x n i with hs
  have hsc : s ∈ cube J := fun j _ =>
    ⟨(hxc 0 j (mem_univ _)).1.trans (le_ciSup (bdd j) 0), ciSup_le fun n => (hxc n j (mem_univ _)).2⟩
  have hxs : ∀ n, x n ≤ s := fun n j => le_ciSup (bdd j) n
  have hsucc : ∀ n, x (n + 1) = f (x n) := fun n => Function.iterate_succ_apply' f n 0
  have h1 : s ≤ f s := fun j => ciSup_le fun n => by
    have a := hxm (Nat.le_succ n) j
    have b := hmono _ (hxc n) _ hsc (hxs n) j
    rw [hsucc n] at a
    exact a.trans b
  have h2 : f s ≤ s := fun j => by
    have := hcont x hxm hxc j
    refine this.trans (ciSup_le fun n => ?_)
    rw [← hsucc n]; exact hxs (n + 1) j
  refine ⟨hsc, le_antisymm h2 h1, fun p hp hfp j => ciSup_le fun n => iter_le hmono hmap hp hfp n j,
    fun j => tendsto_atTop_ciSup (fun a b hab => hxm hab j) (bdd j)⟩

end cube

section med
variable {ι : Type*} [Fintype ι]

/-- (ii) The lowest median is monotone in the favourites. -/
theorem rmed_mono {w t t' : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (ht' : ∀ k, t' k ∈ Icc (0 : ℝ) 1) (h : ∀ k, t k ≤ t' k) : rmed w t ≤ rmed w t' :=
  rmed_le hw ht (rmed_mem hw ht') (low_mono_set hw (fun k hk => (h k).trans hk) (rmed_low hw ht'))

/-- (ii) The lowest median is continuous from below along rising sequences. -/
theorem rmed_cont {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {t : ℕ → ι → ℝ} (hmono : Monotone t)
    (ht : ∀ n k, t n k ∈ Icc (0 : ℝ) 1) :
    rmed w (fun k => ⨆ n, t n k) ≤ ⨆ n, rmed w (t n) := by
  have bk : ∀ k, BddAbove (range fun n => t n k) := fun k => ⟨1, by rintro _ ⟨n, rfl⟩; exact (ht n k).2⟩
  have bm : BddAbove (range fun n => rmed w (t n)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (rmed_mem hw (ht n)).2⟩
  set L := ⨆ n, rmed w (t n) with hLdef
  have hts : ∀ k, (fun k => ⨆ n, t n k) k ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨(ht 0 k).1.trans (le_ciSup (bk k) 0), ciSup_le fun n => (ht n k).2⟩
  have hL : L ∈ Icc (0 : ℝ) 1 :=
    ⟨(rmed_mem hw (ht 0)).1.trans (le_ciSup bm 0), ciSup_le fun n => (rmed_mem hw (ht n)).2⟩
  have hn : ∀ k, ∃ n, L < (⨆ m, t m k) → L < t n k := fun k => by
    by_cases h : L < ⨆ m, t m k
    · obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup h
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose nk hnk using hn
  set N := univ.sup nk
  have hlowN : Low w (t N) L :=
    low_mono_set hw (fun k hk => hk.trans (le_ciSup bm N)) (rmed_low hw (ht N))
  have hlow : Low w (fun k => ⨆ n, t n k) L := low_mono_set hw (fun k hk => by
    by_contra hc
    have h1 := hnk k (not_le.mp hc)
    have h2 : t (nk k) k ≤ t N k := hmono (Finset.le_sup (Finset.mem_univ k)) k
    linarith) hlowN
  exact rmed_le hw hts hL hlow

end med

section learn
variable {J Hh : Type*} [Fintype Hh]

/-- The learning map: next anticipation = lowest median of the favourites given the current anticipation. -/
def learn (fav : J → Hh → (J → ℝ) → ℝ) (wc : J → Hh → ℝ) (τ : J → ℝ) : J → ℝ :=
  fun j => rmed (wc j) (fun k => fav j k τ)

/-- (iii) Learning from the bottom. -/
theorem least_from_bottom {fav : J → Hh → (J → ℝ) → ℝ} {wc : J → Hh → ℝ} (hw : ∀ j k, 0 ≤ wc j k)
    (hI : ∀ j k τ, fav j k τ ∈ Icc (0 : ℝ) 1)
    (hmono : ∀ j k (τ τ' : J → ℝ), τ ≤ τ' → fav j k τ ≤ fav j k τ') :
    Monotone (fun n => (learn fav wc)^[n] 0) ∧
    (∀ τ' ∈ Fore fav (fun j k _ => wc j k), ∀ n, (learn fav wc)^[n] 0 ≤ τ') ∧
    ((∀ j k (τ : ℕ → J → ℝ), Monotone τ → (∀ n, τ n ∈ cube J) →
        fav j k (fun i => ⨆ n, τ n i) ≤ ⨆ n, fav j k (τ n)) →
      (fun i => ⨆ n, ((learn fav wc)^[n] 0) i) ∈ Fore fav (fun j k _ => wc j k) ∧
      (∀ τ' ∈ Fore fav (fun j k _ => wc j k), (fun i => ⨆ n, ((learn fav wc)^[n] 0) i) ≤ τ') ∧
      ∀ j, Tendsto (fun n => ((learn fav wc)^[n] 0) j) atTop (𝓝 (⨆ n, ((learn fav wc)^[n] 0) j))) := by
  have hmap : ∀ τ ∈ cube J, learn fav wc τ ∈ cube J := fun τ _ j _ =>
    rmed_mem (hw j) (fun k => hI j k τ)
  have hmo : ∀ τ ∈ cube J, ∀ τ' ∈ cube J, τ ≤ τ' → learn fav wc τ ≤ learn fav wc τ' :=
    fun τ _ τ' _ h j => rmed_mono (hw j) (fun k => hI j k τ) (fun k => hI j k τ') (fun k => hmono j k _ _ h)
  have hpre : ∀ τ' ∈ Fore fav (fun j k _ => wc j k), learn fav wc τ' ≤ τ' := fun τ' hτ' j =>
    rmed_le (hw j) (fun k => hI j k τ') (hτ'.1 j (mem_univ _)) (hτ'.2 j).1
  refine ⟨iter_mono hmap hmo, fun τ' hτ' => iter_le hmo hmap hτ'.1 (hpre τ' hτ'), fun hc => ?_⟩
  have hcont : ∀ τ : ℕ → J → ℝ, Monotone τ → (∀ n, τ n ∈ cube J) →
      learn fav wc (fun i => ⨆ n, τ n i) ≤ fun i => ⨆ n, learn fav wc (τ n) i := by
    intro τ hτ hτc j
    have hu : Monotone fun n => fun k => fav j k (τ n) := fun a b hab k => hmono j k _ _ (hτ hab)
    have bu : ∀ k, BddAbove (range fun n => fav j k (τ n)) :=
      fun k => ⟨1, by rintro _ ⟨n, rfl⟩; exact (hI j k _).2⟩
    have hus : ∀ k, (fun k => ⨆ n, fav j k (τ n)) k ∈ Icc (0 : ℝ) 1 := fun k =>
      ⟨(hI j k _).1.trans (le_ciSup (bu k) 0), ciSup_le fun n => (hI j k _).2⟩
    have a := rmed_mono (hw j) (fun k => hI j k (fun i => ⨆ n, τ n i)) hus (fun k => hc j k τ hτ hτc)
    exact a.trans (rmed_cont (hw j) hu (fun n k => hI j k (τ n)))
  obtain ⟨hsc, hfix, hleast, htend⟩ := kleene_cube hmap hmo hcont
  refine ⟨⟨hsc, fun j => ?_⟩, fun τ' hτ' => hleast τ' hτ'.1 (hpre τ' hτ'), htend⟩
  have e := congrFun hfix j
  simp only [learn] at e
  dsimp only
  rw [← e]
  exact ⟨rmed_low (hw j) (fun k => hI j k _), rmed_high (hw j) (fun k => hI j k _)⟩

end learn

section react
/-- Two voters with favourites 0 and 1. -/
def t0 : Fin 2 → ℝ := ![0, 1]
/-- Weights reacting to the anticipated rate: `(τ, 1 − τ)`. -/
def wr (τ : Unit → ℝ) : Fin 2 → ℝ := ![τ (), 1 - τ ()]
/-- Learning with reacting weights. -/
def learnR (τ : Unit → ℝ) : Unit → ℝ := fun _ => rmed (wr τ) t0

lemma t0_mem : ∀ k, t0 k ∈ Icc (0 : ℝ) 1 := by
  intro k; fin_cases k <;> simp [t0]

lemma learnR_zero : learnR 0 = fun _ => 1 := by
  funext u
  have hw : ∀ k, 0 ≤ wr 0 k := by intro k; fin_cases k <;> simp [wr]
  have hm := rmed_mem hw t0_mem
  refine le_antisymm hm.2 ?_
  by_contra hlt
  have hl1 : rmed (wr 0) t0 < 1 := not_le.mp hlt
  have hl := rmed_low hw t0_mem
  generalize rmed (wr 0) t0 = m at hl hm hl1
  unfold Low at hl
  rw [Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two] at hl
  simp [wr, t0, not_le.2 hl1] at hl
  norm_num at hl

lemma learnR_one : learnR (fun _ => 1) = 0 := by
  funext u
  have hw : ∀ k, 0 ≤ wr (fun _ => 1) k := by intro k; fin_cases k <;> simp [wr]
  have hm := rmed_mem hw t0_mem
  refine le_antisymm (rmed_le hw t0_mem ⟨le_rfl, zero_le_one⟩ ?_) hm.1
  unfold Low
  rw [Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [wr, t0]

/-- T4c (NEGATIVE): with weights that react to the anticipation, learning from the bottom can cycle for ever
(0, 1, 0, 1, ...) although a foreseen rate (1/2) exists. -/
theorem reacting_cycle :
    (∀ n, learnR^[2 * n] 0 = 0 ∧ learnR^[2 * n + 1] 0 = fun _ => 1) ∧
    Low (wr fun _ => 1 / 2) t0 (1 / 2) ∧ High (wr fun _ => 1 / 2) t0 (1 / 2) := by
  refine ⟨fun n => ?_, ?_, ?_⟩
  · induction n with
    | zero => exact ⟨rfl, by simp [learnR_zero]⟩
    | succ n ih =>
        have e1 : learnR^[2 * (n + 1)] 0 = 0 := by
          rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Function.iterate_succ_apply', ih.2, learnR_one]
        refine ⟨e1, ?_⟩
        rw [show 2 * (n + 1) + 1 = 2 * (n + 1) + 1 from rfl, Function.iterate_succ_apply', e1, learnR_zero]
  · unfold Low; rw [Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]; simp [wr, t0]; norm_num
  · unfold High; rw [Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]; simp [wr, t0]; norm_num

end react

end LeastFromBottom

end

#print axioms LeastFromBottom.kleene_cube
#print axioms LeastFromBottom.rmed_cont
#print axioms LeastFromBottom.least_from_bottom
#print axioms LeastFromBottom.reacting_cycle
