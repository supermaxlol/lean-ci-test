import UtilTree

/-! Stage 576: equilibrium with log utility (`γ = 1`), the last step of the Gap C redesign.

Stage 575 (`UtilTree`) gives an equilibrium for any `Util`. Take every household's utility to be
stage 574's `logCap E`: `log c` up to `E`, and `log E + 1 − E / c` above. Choose `E` above the
total endowment. The proof then has two steps.

1. Each household's equilibrium consumption is below aggregate consumption. That equals aggregate
   endowment, which is below `E`. So `ũ = log` along every equilibrium plan.
2. The plan is also log-optimal. Above `E`, `ũ` lies below `log`, so a pointwise comparison does
   not work. Suppose instead some masked plan with positive consumption had strictly higher
   expected log utility. Then a small step toward it keeps consumption below `E`, where
   `ũ = log`. Concavity of `log` makes that step strictly better, which contradicts
   `ũ`-optimality.

Result `log_equilibrium_exists`: the conclusion of stage 390's `equilibrium_exists`, for
`u = log` (`γ = 1`).

Status: PROVED (Lean-clean 2026-11-29, axioms propext/Classical.choice/Quot.sound). With stages
574–575 this closes Gap C at `γ = 1`. -/

noncomputable section

open Finset Filter Topology
open UtilFloor UtilTree

namespace LogEquilibrium

variable {Nd J I : Type*} [Fintype Nd] [Fintype J] [Fintype I] [DecidableEq Nd] [DecidableEq J]

/-- Expected log utility. -/
def Ulog (π c : Nd → ℝ) : ℝ := ∑ n, π n * Real.log (c n)

omit [DecidableEq Nd] in
theorem U_logCap_eq {E : ℝ} (hE : 0 < E) (π c : Nd → ℝ) (h : ∀ n, c n ≤ E) :
    U (logCap E hE) π c = Ulog π c := by
  unfold U Ulog
  exact Finset.sum_congr rfl fun n _ => by rw [logCap_u_eq hE (h n)]

omit [DecidableEq Nd] in
theorem Ulog_comb (π c c' : Nd → ℝ) (hπ : ∀ n, 0 < π n) (hc : ∀ n, 0 < c n)
    (hc' : ∀ n, 0 < c' n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Ulog π c + t * Ulog π c' ≤ Ulog π (fun n => (1 - t) * c n + t * c' n) := by
  unfold Ulog
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  have h := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 (hc n)) (Set.mem_Ioi.2 (hc' n))
    (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul] at h
  have := mul_le_mul_of_nonneg_left h (hπ n).le
  linarith

/-- **Equilibrium with log utility (`γ = 1`).** Positive traded prices, masked portfolios with
positive consumption, each plan log-optimal among all masked plans with positive consumption,
every asset market clearing, and aggregate consumption equal to aggregate endowment. -/
theorem log_equilibrium_exists [Nonempty I] (par : Nd → Option Nd) (rank : Nd → ℕ)
    (hrank : ∀ n m, par n = some m → rank m < rank n) (R : ℕ) (hR : ∀ n, rank n < R)
    (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n) (tr : Nd → J → Bool) (M : ℝ) (hM : 0 ≤ M)
    (hinvM : ∀ m (v : J → ℝ) (b : ℝ), 0 ≤ b → (∀ j, tr m j = false → v j = 0) →
      (∀ n, par n = some m → |∑ j, v j * d j n| ≤ b) → ∀ j, |v j| ≤ M * b)
    (π e : I → Nd → ℝ) (hπ : ∀ i n, 0 < π i n) (he : ∀ i n, 0 < e i n) :
    ∃ q : Nd → J → ℝ, (∀ n j, tr n j = true → 0 < q n j) ∧ ∃ θ : I → Nd → J → ℝ,
      (∀ i n j, tr n j = false → θ i n j = 0) ∧
      (∀ i n, 0 < cons par d q (e i) (θ i) n) ∧
      (∀ i (θ' : Nd → J → ℝ), (∀ n j, tr n j = false → θ' n j = 0) →
        (∀ n, 0 < cons par d q (e i) θ' n) →
        Ulog (π i) (cons par d q (e i) θ') ≤ Ulog (π i) (cons par d q (e i) (θ i))) ∧
      ∀ n, (∀ j, Zθ θ n j = 0) ∧ ∑ i, cons par d q (e i) (θ i) n = ∑ i, e i n := by
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = 1 + ∑ n, ∑ l, e l n := ⟨_, rfl⟩
  have hS : 0 ≤ ∑ n, ∑ l, e l n :=
    Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun l _ => (he l n).le
  have hE : 0 < E := by linarith
  obtain ⟨q, hq, θ, hmask, hpos, hopt, hclr⟩ := UtilTree.equilibrium_exists (I := I) par rank
    hrank R hR d hd tr M hM hinvM (fun _ => logCap E hE) π e hπ he
  -- step 1: equilibrium consumption is strictly below `E`
  have hlt : ∀ i n, cons par d q (e i) (θ i) n < E := by
    intro i n
    have h1 : cons par d q (e i) (θ i) n ≤ ∑ i', cons par d q (e i') (θ i') n :=
      Finset.single_le_sum (f := fun i' => cons par d q (e i') (θ i') n)
        (fun i' _ => (hpos i' n).le) (Finset.mem_univ i)
    have h2 : ∑ l, e l n ≤ ∑ n', ∑ l, e l n' :=
      Finset.single_le_sum (f := fun n' => ∑ l, e l n')
        (fun n' _ => Finset.sum_nonneg fun l _ => (he l n').le) (Finset.mem_univ n)
    rw [(hclr n).2] at h1
    linarith
  refine ⟨q, hq, θ, hmask, hpos, fun i θ' hm' hp' => ?_, hclr⟩
  -- step 2: log-optimality, by a small step towards any rival plan
  by_contra hcon
  push Not at hcon
  set c := cons par d q (e i) (θ i) with hcdef
  set c' := cons par d q (e i) θ' with hc'def
  let θt : ℝ → Nd → J → ℝ := fun t n j => (1 - t) * θ i n j + t * θ' n j
  have hct : ∀ t n, cons par d q (e i) (θt t) n = (1 - t) * c n + t * c' n := fun t n => by
    simp only [θt, hcdef, hc'def]
    rw [cons_comb]; ring
  -- consumption along the segment tends to `c` as `t → 0`
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n, (1 - t) * c n + t * c' n < E := by
    rw [Filter.eventually_all]
    intro n
    have hcont : Tendsto (fun t : ℝ => (1 - t) * c n + t * c' n) (𝓝[>] 0) (𝓝 (c n)) := by
      have : Continuous fun t : ℝ => (1 - t) * c n + t * c' n := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hcont.eventually (gt_mem_nhds (hlt i n))
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  have hposT : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, htE, ht1, ht0⟩ := (hnear.and (hsmall.and hposT)).exists
  have hpt : ∀ n, 0 < (1 - t) * c n + t * c' n := fun n => by
    have := hpos i n; have := hp' n
    nlinarith [mul_pos (sub_pos.2 ht1) (hpos i n), mul_pos ht0 (hp' n)]
  have hmt : ∀ n j, tr n j = false → θt t n j = 0 := fun n j h => by
    simp only [θt, hmask i n j h, hm' n j h, mul_zero, add_zero]
  have hle := hopt i (θt t) hmt fun n => by rw [hct]; exact hpt n
  have hfun : cons par d q (e i) (θt t) = fun n => (1 - t) * c n + t * c' n := funext (hct t)
  rw [hfun, U_logCap_eq hE _ _ fun n => (htE n).le,
    U_logCap_eq hE _ _ fun n => (hlt i n).le] at hle
  have hcomb := Ulog_comb (π i) c c' (hπ i) (hpos i) hp' ht0.le ht1.le
  have : (1 - t) * Ulog (π i) c + t * Ulog (π i) c' > Ulog (π i) c := by
    nlinarith [mul_lt_mul_of_pos_left hcon ht0]
  linarith

end LogEquilibrium

end

#print axioms LogEquilibrium.log_equilibrium_exists
