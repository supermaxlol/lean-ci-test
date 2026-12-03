import UnequalSaving

/-! Stage 520 (draft): a pooling rate that is voted after saving and foreseen before it.

Beliefs are common, so after the pool household `h` has `((1−τ) S_h + τ m) w_s / A`, where `m` is mean savings
(stages 503, 509). Households choose savings foreseeing `τ`; the rate is then put to a majority vote. A rate is
consistent if it is undefeated given the savings chosen in anticipation of it.

(i) `value_order`: the household's ranking of rates is the ranking of `(1−τ) S_h + τ m`.
(ii) `undefeated_of`: a rate is undefeated if at least half save at most the mean and at least half at least the mean;
     the top rate needs only the first, the zero rate only the second.
(iii) `sav_iff`, `sav_exists`, `sav_unique`: for each foreseen rate exactly one savings profile, the one of stage 509.
(iv) `upSet_closed`, `downSet_closed`: rates after which at least half are at or below (above) the mean form closed
     sets.
(v) `foreseen_vote_exists`: a consistent rate exists, for any incomes and saving rates.
(vi) `poor_majority_full`: with a common saving rate, full pooling is consistent whenever at least half of incomes
     are at or below the mean.
(vii) `zero_rate_saving`: foreseeing no pooling, each saves `γ y/(1+γ)`.

Limits: common beliefs and log utility; one vote per household; the consistent rate need not be unique; households
take the rate as given and do not vote strategically through their savings. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace ForeseenVote
open ForeseenPool UnequalSaving

variable {Sx Hh : Type*} [Fintype Sx] [Fintype Hh]

/-- (i) Rates are ranked by the scalar `(1−τ) S + τ m`. -/
theorem value_order {π w : Sx → ℝ} (hπ1 : ∑ s, π s = 1) (hw : ∀ s, 0 < w s) {k k' : ℝ}
    (hk : 0 < k) (hk' : 0 < k') :
    ∑ s, π s * Real.log (k * w s) ≤ ∑ s, π s * Real.log (k' * w s) ↔ k ≤ k' := by
  have e : ∀ x : ℝ, 0 < x → ∑ s, π s * Real.log (x * w s)
      = Real.log x + ∑ s, π s * Real.log (w s) := fun x hx => by
    have : ∀ s, π s * Real.log (x * w s) = π s * Real.log x + π s * Real.log (w s) := fun s => by
      rw [Real.log_mul hx.ne' (hw s).ne']; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, hπ1, one_mul]
  rw [e k hk, e k' hk', add_le_add_iff_right, Real.log_le_log_iff hk hk']

/-- At least half of households save at most the mean. -/
def AtMost (S : Hh → ℝ) : Prop :=
  (Fintype.card Hh : ℝ) ≤ 2 * ((Finset.univ.filter fun h =>
    S h ≤ (∑ k, S k) / Fintype.card Hh).card : ℝ)

/-- At least half of households save at least the mean. -/
def AtLeast (S : Hh → ℝ) : Prop :=
  (Fintype.card Hh : ℝ) ≤ 2 * ((Finset.univ.filter fun h =>
    (∑ k, S k) / Fintype.card Hh ≤ S h).card : ℝ)

/-- The rate is undefeated by any other in a pairwise majority vote. -/
def Unbeaten (S : Hh → ℝ) (τ : ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, (Fintype.card Hh : ℝ) ≤ 2 * ((Finset.univ.filter fun h =>
    (1 - x) * S h + x * ((∑ k, S k) / Fintype.card Hh)
      ≤ (1 - τ) * S h + τ * ((∑ k, S k) / Fintype.card Hh)).card : ℝ)

theorem one_side (S : Hh → ℝ) : AtMost S ∨ AtLeast S := by
  unfold AtMost AtLeast
  set m := (∑ k, S k) / (Fintype.card Hh : ℝ) with hm
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hu : (Finset.univ : Finset Hh) ⊆ (Finset.univ.filter fun h => S h ≤ m) ∪
      (Finset.univ.filter fun h => m ≤ S h) := fun h _ => by
    rcases le_total (S h) m with a | a
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ h, a⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ h, a⟩)
  have h3 := le_trans (Finset.card_le_card hu) (Finset.card_union_le _ _)
  rw [Finset.card_univ] at h3
  have h4 : (Fintype.card Hh : ℝ) ≤ ((Finset.univ.filter fun h => S h ≤ m).card : ℝ)
      + ((Finset.univ.filter fun h => m ≤ S h).card : ℝ) := by exact_mod_cast h3
  linarith

/-- (ii) When a rate is undefeated. -/
theorem undefeated_of {S : Hh → ℝ} {τ : ℝ} (_hτ : τ ∈ Icc (0 : ℝ) 1)
    (hup : τ < 1 → AtLeast S) (hdn : 0 < τ → AtMost S) : Unbeaten S τ := by
  intro x hx
  set m := (∑ k, S k) / (Fintype.card Hh : ℝ) with hm
  have key : ∀ P : Hh → Prop, (∀ h, P h → (1 - x) * S h + x * m ≤ (1 - τ) * S h + τ * m) →
      (Fintype.card Hh : ℝ) ≤ 2 * ((Finset.univ.filter P).card : ℝ) →
      (Fintype.card Hh : ℝ) ≤ 2 * ((Finset.univ.filter fun h =>
        (1 - x) * S h + x * m ≤ (1 - τ) * S h + τ * m).card : ℝ) := fun P hP h1 => by
    have h2 : (Finset.univ.filter P).card ≤ (Finset.univ.filter fun h =>
        (1 - x) * S h + x * m ≤ (1 - τ) * S h + τ * m).card :=
      Finset.card_le_card fun h hh =>
        Finset.mem_filter.2 ⟨Finset.mem_univ h, hP h (Finset.mem_filter.1 hh).2⟩
    have h3 : ((Finset.univ.filter P).card : ℝ) ≤ ((Finset.univ.filter fun h =>
        (1 - x) * S h + x * m ≤ (1 - τ) * S h + τ * m).card : ℝ) := by exact_mod_cast h2
    linarith
  rcases lt_trichotomy x τ with h | h | h
  · refine key (fun h => S h ≤ m) (fun k hk => ?_) (hdn (lt_of_le_of_lt hx.1 h))
    have := mul_nonneg (sub_pos.2 h).le (sub_nonneg.2 hk)
    linarith
  · refine key (fun _ => True) (fun k _ => by rw [h]) ?_
    rw [Finset.filter_true, Finset.card_univ]
    have : (0 : ℝ) ≤ Fintype.card Hh := Nat.cast_nonneg _
    linarith
  · refine key (fun h => m ≤ S h) (fun k hk => ?_) (hup (lt_of_lt_of_le h hx.2))
    have := mul_nonneg (sub_pos.2 h).le (sub_nonneg.2 hk)
    linarith

/-- Savings chosen foreseeing the rate `τ`, in product form. -/
def Sav (γ y : Hh → ℝ) (τ : ℝ) (S : Hh → ℝ) : Prop :=
  ∀ h, 0 ≤ S h ∧
    keep τ (Fintype.card Hh) * γ h * (y h - S h)
      ≤ (1 - τ) * S h + τ / Fintype.card Hh * ∑ k, S k ∧
    S h * ((1 - τ) * S h + τ / Fintype.card Hh * (∑ k, S k)
      - keep τ (Fintype.card Hh) * γ h * (y h - S h)) = 0

theorem one_le_card [Nonempty Hh] : (1 : ℝ) ≤ Fintype.card Hh := by
  exact_mod_cast Fintype.card_pos

/-- (iii) The product form is the answer of stage 509. -/
theorem sav_iff [Nonempty Hh] {γ y : Hh → ℝ} (hγ : ∀ h, 0 < γ h) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {S : Hh → ℝ} :
    Sav γ y τ S ↔ ∀ h, S h = best τ (Fintype.card Hh) (γ h) (y h) (∑ k, S k) := by
  refine forall_congr' fun h => ?_
  rw [← kkt_iff hτ one_le_card (hγ h)]
  refine and_congr_right fun h0 => and_congr_right fun _ => ?_
  constructor
  · intro h1 hp
    have := (mul_eq_zero.1 h1).resolve_left hp.ne'
    linarith
  · intro h1
    rcases eq_or_lt_of_le h0 with h2 | h2
    · rw [← h2, zero_mul]
    · rw [h1 h2, sub_self, mul_zero]

theorem sav_exists [Nonempty Hh] {γ y : Hh → ℝ} (hγ : ∀ h, 0 < γ h) (hy : ∀ h, 0 < y h) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : ∃ S, Sav γ y τ S ∧ 0 < ∑ k, S k ∧ ∀ h, 0 ≤ S h ∧ S h < y h := by
  obtain ⟨S, h1, h2, h3⟩ := profile_exists hτ (one_le_card (Hh := Hh)) hγ hy
  exact ⟨S, (sav_iff hγ hτ).2 h1, h2, h3⟩

theorem sav_unique [Nonempty Hh] {γ y : Hh → ℝ} (hγ : ∀ h, 0 < γ h) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {S T : Hh → ℝ} (hS : Sav γ y τ S) (hT : Sav γ y τ T) : S = T :=
  profile_unique hτ (one_le_card (Hh := Hh)) hγ ((sav_iff hγ hτ).1 hS) ((sav_iff hγ hτ).1 hT)

/-- Rates with a foreseen profile satisfying `Q` form a closed set when `Q` is closed. -/
theorem rates_closed [Nonempty Hh] (γ y : Hh → ℝ) {Q : Set (Hh → ℝ)} (hQ : IsClosed Q) :
    IsClosed {τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧
      ∃ S : Hh → ℝ, Sav γ y τ S ∧ (∀ h, S h ∈ Icc 0 (y h)) ∧ S ∈ Q} := by
  set C : Set (ℝ × (Hh → ℝ)) := Icc (0 : ℝ) 1 ×ˢ (Set.univ.pi fun h => Icc 0 (y h)) with hC
  have hCc : IsCompact C := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hG : IsClosed {p : ℝ × (Hh → ℝ) | Sav γ y p.1 p.2} := by
    unfold Sav keep
    simp only [Set.ofPred_forall, Set.ofPred_and]
    refine isClosed_iInter fun h => ?_
    refine IsClosed.inter (isClosed_le continuous_const (by fun_prop)) (IsClosed.inter ?_ ?_)
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
  have hK : IsCompact (C ∩ ({p | Sav γ y p.1 p.2} ∩ Prod.snd ⁻¹' Q)) :=
    hCc.inter_right (hG.inter (hQ.preimage continuous_snd))
  have he : {τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧
      ∃ S : Hh → ℝ, Sav γ y τ S ∧ (∀ h, S h ∈ Icc 0 (y h)) ∧ S ∈ Q}
      = Prod.fst '' (C ∩ ({p | Sav γ y p.1 p.2} ∩ Prod.snd ⁻¹' Q)) := by
    ext τ
    constructor
    · rintro ⟨hτ, S, h1, h2, h3⟩
      exact ⟨(τ, S), ⟨⟨hτ, fun h _ => h2 h⟩, h1, h3⟩, rfl⟩
    · rintro ⟨⟨τ', S⟩, ⟨⟨hτ, h2⟩, h1, h3⟩, rfl⟩
      exact ⟨hτ, S, h1, fun h => h2 h (Set.mem_univ h), h3⟩
  rw [he]
  exact (hK.image continuous_fst).isClosed

theorem mean_continuous : Continuous fun S : Hh → ℝ => (∑ k, S k) / (Fintype.card Hh : ℝ) :=
  (continuous_finsetSum _ fun k _ => continuous_apply k).div_const _

/-- Majority at or below the mean is a closed condition. -/
theorem atMost_closed : IsClosed {S : Hh → ℝ | AtMost S} := by
  have he : {S : Hh → ℝ | AtMost S} = ⋃ G ∈ (Finset.univ.filter fun G : Finset Hh =>
      (Fintype.card Hh : ℝ) ≤ 2 * (G.card : ℝ)),
      ⋂ h ∈ G, {S : Hh → ℝ | S h ≤ (∑ k, S k) / (Fintype.card Hh : ℝ)} := by
    ext S
    simp only [Set.mem_iUnion, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · intro h
      exact ⟨_, h, fun k hk => (Finset.mem_filter.1 hk).2⟩
    · rintro ⟨G, hG, h⟩
      have h1 : G.card ≤ (Finset.univ.filter fun k =>
          S k ≤ (∑ k, S k) / (Fintype.card Hh : ℝ)).card :=
        Finset.card_le_card fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ k, h k hk⟩
      have h2 : (G.card : ℝ) ≤ ((Finset.univ.filter fun k =>
          S k ≤ (∑ k, S k) / (Fintype.card Hh : ℝ)).card : ℝ) := by exact_mod_cast h1
      change (Fintype.card Hh : ℝ) ≤ _
      linarith
  rw [he]
  exact (Finset.finite_toSet _).isClosed_biUnion fun G _ =>
    isClosed_biInter fun h _ => isClosed_le (continuous_apply h) mean_continuous

/-- Majority at or above the mean is a closed condition. -/
theorem atLeast_closed : IsClosed {S : Hh → ℝ | AtLeast S} := by
  have he : {S : Hh → ℝ | AtLeast S} = ⋃ G ∈ (Finset.univ.filter fun G : Finset Hh =>
      (Fintype.card Hh : ℝ) ≤ 2 * (G.card : ℝ)),
      ⋂ h ∈ G, {S : Hh → ℝ | (∑ k, S k) / (Fintype.card Hh : ℝ) ≤ S h} := by
    ext S
    simp only [Set.mem_iUnion, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · intro h
      exact ⟨_, h, fun k hk => (Finset.mem_filter.1 hk).2⟩
    · rintro ⟨G, hG, h⟩
      have h1 : G.card ≤ (Finset.univ.filter fun k =>
          (∑ k, S k) / (Fintype.card Hh : ℝ) ≤ S k).card :=
        Finset.card_le_card fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ k, h k hk⟩
      have h2 : (G.card : ℝ) ≤ ((Finset.univ.filter fun k =>
          (∑ k, S k) / (Fintype.card Hh : ℝ) ≤ S k).card : ℝ) := by exact_mod_cast h1
      change (Fintype.card Hh : ℝ) ≤ _
      linarith
  rw [he]
  exact (Finset.finite_toSet _).isClosed_biUnion fun G _ =>
    isClosed_biInter fun h _ => isClosed_le mean_continuous (continuous_apply h)

/-- Rates after which at least half are at or below (`Q = AtMost`) or above the mean. -/
def RateSet (γ y : Hh → ℝ) (Q : Set (Hh → ℝ)) : Set ℝ :=
  {τ : ℝ | τ ∈ Icc (0 : ℝ) 1 ∧
    ∃ S : Hh → ℝ, Sav γ y τ S ∧ (∀ h, S h ∈ Icc 0 (y h)) ∧ S ∈ Q}

/-- (iv) Closedness. -/
theorem upSet_closed [Nonempty Hh] (γ y : Hh → ℝ) :
    IsClosed (RateSet γ y {S | AtMost S}) := rates_closed γ y atMost_closed

theorem downSet_closed [Nonempty Hh] (γ y : Hh → ℝ) :
    IsClosed (RateSet γ y {S | AtLeast S}) := rates_closed γ y atLeast_closed

/-- A rate that is undefeated given the savings made in anticipation of it. -/
def Consistent (γ y : Hh → ℝ) (τ : ℝ) (S : Hh → ℝ) : Prop :=
  τ ∈ Icc (0 : ℝ) 1 ∧ Sav γ y τ S ∧ Unbeaten S τ

/-- (v) A consistent rate exists. -/
theorem foreseen_vote_exists [Nonempty Hh] {γ y : Hh → ℝ} (hγ : ∀ h, 0 < γ h)
    (hy : ∀ h, 0 < y h) : ∃ τ S, Consistent γ y τ S ∧ 0 < ∑ k, S k ∧ ∀ h, 0 ≤ S h ∧ S h < y h := by
  set U := RateSet γ y {S | AtMost S} with hU
  set D := RateSet γ y {S | AtLeast S} with hD
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have finish : ∀ τ ∈ Icc (0 : ℝ) 1, (τ < 1 → τ ∈ D) → (0 < τ → τ ∈ U) →
      ∃ τ S, Consistent γ y τ S ∧ 0 < ∑ k, S k ∧ ∀ h, 0 ≤ S h ∧ S h < y h := by
    intro τ hτ hd hu
    obtain ⟨S, hS, hpos, hb⟩ := sav_exists hγ hy hτ
    refine ⟨τ, S, ⟨hτ, hS, undefeated_of hτ (fun h => ?_) (fun h => ?_)⟩, hpos, hb⟩
    · obtain ⟨-, T, hT, -, hQ⟩ := hd h
      rw [sav_unique hγ hτ hS hT]
      exact hQ
    · obtain ⟨-, T, hT, -, hQ⟩ := hu h
      rw [sav_unique hγ hτ hS hT]
      exact hQ
  have hcover : ∀ τ ∈ Icc (0 : ℝ) 1, τ ∈ U ∨ τ ∈ D := by
    intro τ hτ
    obtain ⟨S, hS, -, hb⟩ := sav_exists hγ hy hτ
    have hb' : ∀ h, S h ∈ Icc 0 (y h) := fun h => ⟨(hb h).1, (hb h).2.le⟩
    rcases one_side S with h | h
    · exact Or.inl ⟨hτ, S, hS, hb', h⟩
    · exact Or.inr ⟨hτ, S, hS, hb', h⟩
  by_cases hu1 : (1 : ℝ) ∈ U
  · exact finish 1 h1I (fun h => absurd h (lt_irrefl 1)) (fun _ => hu1)
  by_cases hd0 : (0 : ℝ) ∈ D
  · exact finish 0 h0I (fun _ => hd0) (fun h => absurd h (lt_irrefl 0))
  have hd1 : (1 : ℝ) ∈ D := (hcover 1 h1I).resolve_left hu1
  have hu0 : (0 : ℝ) ∈ U := (hcover 0 h0I).resolve_right hd0
  obtain ⟨τ, hτ, hτU, hτD⟩ := (isPreconnected_closed_iff.1 (isPreconnected_Icc (a := (0 : ℝ))
    (b := 1))) U D (upSet_closed γ y) (downSet_closed γ y) (fun τ hτ => hcover τ hτ)
    ⟨0, h0I, hu0⟩ ⟨1, h1I, hd1⟩
  exact finish τ hτ (fun _ => hτD) (fun _ => hτU)

/-- (vi) With a common saving rate, a majority at or below mean income gives full pooling. -/
theorem poor_majority_full [Nonempty Hh] {g : ℝ} (hg : 0 < g) {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    (hmaj : AtMost y) : ∃ S, Consistent (fun _ => g) y 1 S := by
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨S, hS, -, -⟩ := sav_exists (γ := fun _ : Hh => g) (fun _ => hg) hy h1I
  refine ⟨S, h1I, hS, undefeated_of h1I (fun h => absurd h (lt_irrefl 1)) fun _ => ?_⟩
  have hSb := (sav_iff (fun _ => hg) h1I).1 hS
  have hN : (0 : ℝ) < Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card Hh : ℝ) with hNd
  set A := ∑ k, S k with hA
  have hform : ∀ h, S h = max 0 (y h - A / g) := fun h => by
    rw [hSb h]
    unfold best keep
    have e1 := hN.ne'
    have e2 := hg.ne'
    congr 1
    field_simp
    ring
  have hmean : ∀ h, y h ≤ (∑ k, y k) / N → S h ≤ A / N := fun h hh => by
    rw [hform h]
    refine max_le (div_nonneg ?_ hN.le) ?_
    · exact Finset.sum_nonneg fun k _ => (hS k).1
    · rw [le_div_iff₀ hN]
      have h1 : ∑ k, (y k - A / g) ≤ A := by
        rw [hA]
        exact Finset.sum_le_sum fun k _ => by rw [hform k]; exact le_max_right _ _
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
      have h2 := (le_div_iff₀ hN).1 hh
      rw [← hNd] at h1
      linarith
  unfold AtMost at hmaj ⊢
  have h2 : (Finset.univ.filter fun h => y h ≤ (∑ k, y k) / N).card
      ≤ (Finset.univ.filter fun h => S h ≤ A / N).card :=
    Finset.card_le_card fun h hh =>
      Finset.mem_filter.2 ⟨Finset.mem_univ h, hmean h (Finset.mem_filter.1 hh).2⟩
  have h3 : ((Finset.univ.filter fun h => y h ≤ (∑ k, y k) / N).card : ℝ)
      ≤ ((Finset.univ.filter fun h => S h ≤ A / N).card : ℝ) := by exact_mod_cast h2
  linarith

/-- (vii) Savings when no pooling is foreseen. -/
theorem zero_rate_saving [Nonempty Hh] {γ y : Hh → ℝ} (hγ : ∀ h, 0 < γ h) (hy : ∀ h, 0 < y h)
    {S : Hh → ℝ} (hS : Sav γ y 0 S) (h : Hh) : S h = γ h * y h / (1 + γ h) := by
  have h1 := (sav_iff hγ ⟨le_rfl, zero_le_one⟩).1 hS h
  have e : best 0 (Fintype.card Hh) (γ h) (y h) (∑ k, S k)
      = max 0 (γ h * y h / (1 + γ h)) := by
    unfold best keep
    congr 1
    rw [zero_div, zero_mul, sub_zero, sub_zero, add_zero, one_mul, add_comm]
  rw [h1, e]
  exact max_eq_right (div_nonneg (mul_pos (hγ h) (hy h)).le (by have := hγ h; linarith))

end ForeseenVote

end

#print axioms ForeseenVote.value_order
#print axioms ForeseenVote.undefeated_of
#print axioms ForeseenVote.sav_iff
#print axioms ForeseenVote.sav_exists
#print axioms ForeseenVote.sav_unique
#print axioms ForeseenVote.foreseen_vote_exists
#print axioms ForeseenVote.poor_majority_full
#print axioms ForeseenVote.zero_rate_saving
