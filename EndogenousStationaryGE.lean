/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import JointHouseholdSaving
import LabourConverge
import OwnerWeights

/-!
# The stationary ownership equilibrium with chosen saving (Stage 1131)

Stage 1130 built the joint owner and worker equilibrium path. This stage finds its stationary
state, shows the path converges to it, and checks that it is the stationary state of the
programme's capstone family with the saving share chosen by households.

Setting as in Stage 1130: Cobb-Douglas output `A K^α` with one unit of labour, log utility, one
discount `β`, full depreciation.

* `stationary_iff`: positive capital is stationary exactly when it is
  `Ks = (α β A)^(1 / (1 - α))`.
* `converges`: from any positive start, capital converges to `Ks`. So does each household's
  capital, to `k0 i / K0 · Ks` (`holding_converges`).
* `stationary_return`: at `Ks` the gross return is `1 / β`. The wage is the marginal product of
  labour at `Ks`.
* `stationary_equilibrium`: starting at `Ks`, capital, prices, every household's capital and
  consumption stay constant, every household is optimal, and capital and goods clear.
* `matches_capstone`: the households' saving share `α β` is Stage 974-978's `sstar α β 1`, and
  `Ks` is the Solow state `ks A α (sstar α β 1) 1` of Stages 976 and 1028's family, which is
  `kstar_d α A β 1` (Stage 1022). The share that the capstone took as given is the one households
  choose.
* `distribution_free` (NEGATIVE): any division of `Ks` among households is a stationary
  equilibrium with the same capital, prices and output. The economy pins aggregates, not who
  owns what. Ownership follows history.
* `distribution_free_equal_patience_share_step` (composition with Stage 1122, at share
  level only): for an interior division `x i = k0 i / Ks` of the stationary capital, every
  household's capital stays at `k0 i` in this stage's equilibrium, the Stage 1122 share
  step `stepK γ 1 (fun _ => β) x` fixes `x` at the common discount factor, and for any
  positive patience profile `β'` that same share step fixes `x` exactly when all `β'`
  agree (Stage 1122 `interior_stationary_iff` applied at this `x`). Equal patience is
  therefore the exact boundary of division freedom in the share-step model. The models
  differ outside the shares: Stage 1122 owners live on returns with every unit sold,
  while households here also earn wages, so this composition does not prove unequal
  patience nonexistence in this stage's economy; that remains not proved here.
* `stationary_equilibrium_witness`: a concrete instance. It takes `A = 2`, `α = β = 1 / 2`
  and two households. Then `Ks = 1 / 4`. One division splits `Ks` equally. The other gives
  all of `Ks` to household `0`. Both satisfy every hypothesis. Both are stationary equilibria.

**Built on.** Stage 1130 (`JointHouseholdSaving`), Stage 1129 (`WorkerCapital`), Stage 976
(`LabourTransition.ks`, `ks_pow_one_sub`), Stages 974-978 (`LabourConverge.sstar`, `ks_sstar`),
Stage 1022 (`DepreciationGolden.kstar_d`), Stage 966 (`FactorPrices`), Stage 1122
(`OwnerWeights.interior_stationary_iff`, applied at the stationary division shares in
`distribution_free_equal_patience_share_step`; share level only, as stated there).

**Status: PARTIAL. Log utility, one discount factor and full depreciation. Household optimality is a gain bound. Distribution freedom is a construction fact. Unequal patience nonexistence is not proved here.

**Not claimed.** Partial depreciation (Stage 1117: shares then move along the transition).
Different discount factors. Labour choice. Shocks (Stage 1132).
-/

namespace EndogenousStationaryGE

open scoped BigOperators
open Finset Filter Topology JointHouseholdSaving

variable {A α β K0 : ℝ}

/-- The stationary capital. -/
noncomputable def Ks (A α β : ℝ) : ℝ := (α * β * A) ^ (1 / (1 - α))

theorem Ks_pos (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) : 0 < Ks A α β :=
  Real.rpow_pos_of_pos (by positivity) _

theorem Ks_pow (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    Ks A α β ^ (1 - α) = α * β * A := by
  have h0 : 0 ≤ α * β * A := by positivity
  unfold Ks
  rw [← Real.rpow_mul h0, one_div_mul_cancel (by linarith), Real.rpow_one]

theorem step_eq (A α β K : ℝ) : α * β * FactorPrices.output A α K 1 = α * β * A * K ^ α := by
  rw [output_one]; ring

/-- **Positive capital is stationary exactly at `Ks`.** -/
theorem stationary_iff (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) {K : ℝ}
    (hK : 0 < K) : α * β * FactorPrices.output A α K 1 = K ↔ K = Ks A α β := by
  rw [step_eq]
  have hKa : 0 < K ^ α := Real.rpow_pos_of_pos hK α
  have hsplit : K = K ^ (1 - α) * K ^ α := by
    rw [← Real.rpow_add hK]; simp
  constructor
  · intro h
    have e : K ^ (1 - α) * K ^ α = α * β * A * K ^ α := by rw [← hsplit]; exact h.symm
    have h1 : K ^ (1 - α) = α * β * A := mul_right_cancel₀ hKa.ne' e
    have hne : (1 : ℝ) - α ≠ 0 := by linarith
    have := Real.rpow_rpow_inv hK.le hne
    rw [h1, ← one_div] at this
    exact this.symm
  · intro h
    have h1 := Ks_pow hA hα hα1 hβ
    rw [← h] at h1
    calc α * β * A * K ^ α = K ^ (1 - α) * K ^ α := by rw [h1]
      _ = K := hsplit.symm

theorem log_step (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) {K : ℝ} (hK : 0 < K) :
    Real.log (α * β * FactorPrices.output A α K 1) =
      Real.log (α * β * A) + α * Real.log K := by
  rw [step_eq, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hK α).ne', Real.log_rpow hK]

/-- **Capital converges to `Ks`.** -/
theorem converges (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hK0 : 0 < K0) :
    Tendsto (Kp A α β K0) atTop (𝓝 (Ks A α β)) := by
  have hKs := Ks_pos hA hα hβ
  have hfix := (stationary_iff hA hα hα1 hβ hKs).2 rfl
  have hls := log_step hA hα hβ hKs
  rw [hfix] at hls
  have hd : ∀ t, Real.log (Kp A α β K0 t) - Real.log (Ks A α β) =
      α ^ t * (Real.log K0 - Real.log (Ks A α β)) := by
    intro t
    induction t with
    | zero => simp [Kp]
    | succ t ih =>
      rw [show Kp A α β K0 (t + 1) = α * β * FactorPrices.output A α (Kp A α β K0 t) 1 from rfl,
        log_step hA hα hβ (Kp_pos hA hα hβ hK0 t), pow_succ]
      linear_combination α * ih - hls
  have hlim : Tendsto (fun t => Real.log (Kp A α β K0 t)) atTop (𝓝 (Real.log (Ks A α β))) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hα.le hα1).mul_const
      (Real.log K0 - Real.log (Ks A α β))
    rw [zero_mul] at h0
    have := h0.add_const (Real.log (Ks A α β))
    rw [zero_add] at this
    refine this.congr fun t => ?_
    linarith [hd t]
  have := (Real.continuous_exp.tendsto _).comp hlim
  rw [Real.exp_log hKs] at this
  refine this.congr fun t => ?_
  simp [Real.exp_log (Kp_pos hA hα hβ hK0 t)]

variable {ι : Type*} [Fintype ι]

/-- **Each household's capital converges.** -/
theorem holding_converges (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hK0 : 0 < K0)
    (h : Households ι K0) (i : ι) :
    Tendsto (fun t => kap A α β K0 h i t) atTop (𝓝 (h.k0 i / K0 * Ks A α β)) := by
  have e : ∀ t, kap A α β K0 h i t = h.k0 i / K0 * Kp A α β K0 t := fun t => by
    unfold kap
    rw [WorkerCapital.holding_eq (Kp_pos hA hα hβ hK0) law]; rfl
  simp_rw [e]
  exact (converges hA hα hα1 hβ hK0).const_mul _

/-- **Starting at `Ks`, capital stays there.** -/
theorem Kp_const (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    ∀ t, Kp A α β (Ks A α β) t = Ks A α β
  | 0 => rfl
  | t + 1 => by
    rw [show Kp A α β (Ks A α β) (t + 1) =
      α * β * FactorPrices.output A α (Kp A α β (Ks A α β) t) 1 from rfl,
      Kp_const hA hα hα1 hβ t]
    exact (stationary_iff hA hα hα1 hβ (Ks_pos hA hα hβ)).2 rfl

/-- **The stationary gross return is `1 / β`.** -/
theorem stationary_return (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (t : ℕ) :
    WorkerCapital.R α (Yp A α β (Ks A α β)) (Kp A α β (Ks A α β)) t = 1 / β := by
  have hKs := Ks_pos hA hα hβ
  have hfix := (stationary_iff hA hα hα1 hβ hKs).2 rfl
  unfold WorkerCapital.R Yp
  rw [Kp_const hA hα hα1 hβ t]
  have : FactorPrices.output A α (Ks A α β) 1 = Ks A α β / (α * β) := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [this]
  field_simp

/-- **Constant consumption in the stationary equilibrium.** -/
theorem stationary_cons (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (h : Households ι (Ks A α β)) (i : ι) (t : ℕ) :
    kap A α β (Ks A α β) h i t = h.k0 i ∧
    con A α β (Ks A α β) h i t =
      h.ℓ i * FactorPrices.wage A α (Ks A α β) 1 + (1 - β) / β * h.k0 i := by
  have hKs := Ks_pos hA hα hβ
  have hk : kap A α β (Ks A α β) h i t = h.k0 i := by
    unfold kap
    rw [WorkerCapital.holding_eq (Kp_pos hA hα hβ hKs) law]
    simp only [Kp_const hA hα hα1 hβ]
    field_simp
  refine ⟨hk, ?_⟩
  unfold con WorkerCapital.cons
  rw [show WorkerCapital.kpath α β (Yp A α β (Ks A α β)) (Kp A α β (Ks A α β)) (h.k0 i) t =
    h.k0 i from hk, stationary_return hA hα hα1 hβ, wage_eq, Kp_const hA hα hα1 hβ]
  ring

/-- **The stationary equilibrium.** -/
theorem stationary_equilibrium (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (h : Households ι (Ks A α β)) :
    (∀ t, Kp A α β (Ks A α β) t = Ks A α β) ∧
    (∀ t, WorkerCapital.R α (Yp A α β (Ks A α β)) (Kp A α β (Ks A α β)) t = 1 / β) ∧
    (∀ i t, kap A α β (Ks A α β) h i t = h.k0 i ∧
      con A α β (Ks A α β) h i t =
        h.ℓ i * FactorPrices.wage A α (Ks A α β) 1 + (1 - β) / β * h.k0 i) ∧
    (∀ t, ∑ i, con A α β (Ks A α β) h i t + Kp A α β (Ks A α β) (t + 1) =
      Yp A α β (Ks A α β) t) ∧
    (∀ i {a' c' : ℕ → ℝ}, a' 0 = inc A α β (Ks A α β) h i 0 →
      (∀ t, a' (t + 1) = FactorPrices.rent A α (Kp A α β (Ks A α β) (t + 1)) 1 * (a' t - c' t) +
        h.ℓ i * FactorPrices.wage A α (Kp A α β (Ks A α β) (t + 1)) 1) →
      (∀ t, 0 < c' t) → (∀ t, c' t ≤ a' t) → ∀ n,
      ∑ t ∈ range n, β ^ t * (Real.log (c' t) - Real.log (con A α β (Ks A α β) h i t)) ≤
        β ^ n / (1 - β)) := by
  have hKs := Ks_pos hA hα hβ
  obtain ⟨_, _, hg, _, hopt⟩ := equilibrium hA hα hα1 hβ hβ1 hKs h
  exact ⟨Kp_const hA hα hα1 hβ, stationary_return hA hα hα1 hβ,
    fun i t => stationary_cons hA hα hα1 hβ h i t, hg, hopt⟩

/-- **The chosen saving share is the capstone family's, and `Ks` is its stationary state.** -/
theorem matches_capstone (hβ : 0 < β) (hβ1 : β < 1) :
    LabourConverge.sstar α β 1 = α * β ∧
    LabourTransition.ks A α (LabourConverge.sstar α β 1) 1 = Ks A α β ∧
    DepreciationGolden.kstar_d α A β 1 = Ks A α β := by
  have hs : LabourConverge.sstar α β 1 = α * β := by
    unfold LabourConverge.sstar; simp
  have hk : LabourTransition.ks A α (LabourConverge.sstar α β 1) 1 = Ks A α β := by
    rw [hs]; unfold LabourTransition.ks Ks; congr 1; ring
  refine ⟨hs, hk, ?_⟩
  rw [← LabourConverge.ks_sstar hβ hβ1 one_pos, hk]

/-- **NEGATIVE: the division of capital is not pinned.** Two households' divisions of `Ks`
give the same capital, prices and output, and both are stationary equilibria. -/
theorem distribution_free (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (h h' : Households ι (Ks A α β)) (t : ℕ) :
    ∑ i, kap A α β (Ks A α β) h i t = ∑ i, kap A α β (Ks A α β) h' i t ∧
    (∀ i, kap A α β (Ks A α β) h i t = h.k0 i) ∧ (∀ i, kap A α β (Ks A α β) h' i t = h'.k0 i) := by
  have hKs := Ks_pos hA hα hβ
  refine ⟨by rw [capital_clears hA hα hβ hKs, capital_clears hA hα hβ hKs], fun i => ?_,
    fun i => ?_⟩
  · exact (stationary_cons hA hα hα1 hβ h i t).1
  · exact (stationary_cons hA hα hα1 hβ h' i t).1

/-- **Composition with Stage 1122 at share level: equal patience is
the boundary of division freedom.** For an interior division of
the stationary capital, with shares `x i = h.k0 i / Ks A α β`
(positive, summing to one by `h.k0_sum`), every household's capital
stays at `h.k0 i` in the stationary equilibrium; the Stage 1122
share step at the common discount factor fixes `x`; and for any
positive patience profile `β'`, that share step fixes this same
`x` exactly when all `β'` agree, by Stage 1122
`interior_stationary_iff`. The Stage 1122 model is owners living
on returns with every unit sold (`lam = 1`); households here also
earn wages. The composition is therefore at the level of shares
only and does not prove unequal patience nonexistence in this
stage's economy. The hypotheses are satisfiable, for example the
equal division in `stationary_equilibrium_witness`. -/
theorem distribution_free_equal_patience_share_step [Nonempty ι]
    (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (h : Households ι (Ks A α β)) (hk0 : ∀ i, 0 < h.k0 i)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (∀ i t, kap A α β (Ks A α β) h i t = h.k0 i) ∧
    ConstrainedShares.stepK γ 1 (fun _ => β)
        (fun i => h.k0 i / Ks A α β)
      = (fun i => h.k0 i / Ks A α β) ∧
    ∀ β' : ι → ℝ, (∀ i, 0 < β' i) →
      (ConstrainedShares.stepK γ 1 β' (fun i => h.k0 i / Ks A α β)
          = (fun i => h.k0 i / Ks A α β)
        ↔ ∀ i j, β' i = β' j) := by
  have hKs : 0 < Ks A α β := Ks_pos hA hα hβ
  have hx : ∀ i, 0 < h.k0 i / Ks A α β :=
    fun i => div_pos (hk0 i) hKs
  have hsum : ∑ i, h.k0 i / Ks A α β = 1 := by
    rw [← Finset.sum_div, h.k0_sum, div_self hKs.ne']
  refine ⟨fun i t => (stationary_cons hA hα hα1 hβ h i t).1, ?_,
    fun β' hβ' => OwnerWeights.interior_stationary_iff hβ' hx hsum hγ⟩
  exact (OwnerWeights.interior_stationary_iff (β := fun _ => β)
    (fun _ => hβ) hx hsum hγ).2 (fun _ _ => rfl)

/-- **Non-vacuity witness.** Take `A = 2`, `α = β = 1 / 2` and two households.
Then `Ks = 1 / 4`. Each household has labour `1 / 2`.
The first division gives each household `Ks / 2` of capital.
The second gives all of `Ks` to household `0` and none to household `1`.
The divisions differ. Every hypothesis holds. Both divisions are stationary equilibria.
They also have the same total capital at every date, by `distribution_free`. -/
theorem stationary_equilibrium_witness :
    ∃ h h' : Households (Fin 2) (Ks 2 (1 / 2) (1 / 2)),
      (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 2 < 1 ∧ (0 : ℝ) < 1 / 2 ∧
      (1 : ℝ) / 2 < 1 ∧
      Ks 2 (1 / 2) (1 / 2) = 1 / 4 ∧ 0 < Ks 2 (1 / 2) (1 / 2) ∧
      h.ℓ = (fun _ => (1 : ℝ) / 2) ∧ h.k0 = (fun _ => Ks 2 (1 / 2) (1 / 2) / 2) ∧
      h'.ℓ = (fun _ => (1 : ℝ) / 2) ∧ h'.k0 0 = Ks 2 (1 / 2) (1 / 2) ∧ h'.k0 1 = 0 ∧
      h.k0 0 ≠ h'.k0 0 ∧
      ((∀ t, Kp 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) t = Ks 2 (1 / 2) (1 / 2)) ∧
      (∀ t, WorkerCapital.R (1 / 2) (Yp 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)))
        (Kp 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2))) t = 1 / (1 / 2)) ∧
      (∀ i t, kap 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) h i t = h.k0 i ∧
        con 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) h i t =
          h.ℓ i * FactorPrices.wage 2 (1 / 2) (Ks 2 (1 / 2) (1 / 2)) 1 +
            (1 - 1 / 2) / (1 / 2) * h.k0 i) ∧
      (∀ t, ∑ i, con 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) h i t +
          Kp 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) (t + 1) =
        Yp 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) t) ∧
      (∀ i {a' c' : ℕ → ℝ}, a' 0 = inc 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) h i 0 →
        (∀ t, a' (t + 1) =
          FactorPrices.rent 2 (1 / 2) (Kp 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) (t + 1)) 1 *
            (a' t - c' t) +
          h.ℓ i * FactorPrices.wage 2 (1 / 2)
            (Kp 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) (t + 1)) 1) →
        (∀ t, 0 < c' t) → (∀ t, c' t ≤ a' t) → ∀ n,
        ∑ t ∈ range n, (1 / 2 : ℝ) ^ t *
            (Real.log (c' t) - Real.log (con 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) h i t)) ≤
          (1 / 2 : ℝ) ^ n / (1 - 1 / 2))) ∧
      ((∀ t, Kp 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) t = Ks 2 (1 / 2) (1 / 2)) ∧
      (∀ t, WorkerCapital.R (1 / 2) (Yp 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)))
        (Kp 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2))) t = 1 / (1 / 2)) ∧
      (∀ i t, kap 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) h' i t = h'.k0 i ∧
        con 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) h' i t =
          h'.ℓ i * FactorPrices.wage 2 (1 / 2) (Ks 2 (1 / 2) (1 / 2)) 1 +
            (1 - 1 / 2) / (1 / 2) * h'.k0 i) ∧
      (∀ t, ∑ i, con 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) h' i t +
          Kp 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) (t + 1) =
        Yp 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) t) ∧
      (∀ i {a' c' : ℕ → ℝ}, a' 0 = inc 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) h' i 0 →
        (∀ t, a' (t + 1) =
          FactorPrices.rent 2 (1 / 2) (Kp 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) (t + 1)) 1 *
            (a' t - c' t) +
          h'.ℓ i * FactorPrices.wage 2 (1 / 2)
            (Kp 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) (t + 1)) 1) →
        (∀ t, 0 < c' t) → (∀ t, c' t ≤ a' t) → ∀ n,
        ∑ t ∈ range n, (1 / 2 : ℝ) ^ t *
            (Real.log (c' t) -
              Real.log (con 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) h' i t)) ≤
          (1 / 2 : ℝ) ^ n / (1 - 1 / 2))) ∧
      ∀ t, ∑ i, kap 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) h i t =
          ∑ i, kap 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) h' i t ∧
        (∀ i, kap 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) h i t = h.k0 i) ∧
        ∀ i, kap 2 (1 / 2) (1 / 2) (Ks 2 (1 / 2) (1 / 2)) h' i t = h'.k0 i := by
  have hKs : Ks 2 (1 / 2) (1 / 2) = 1 / 4 := by
    unfold Ks
    rw [show (1 : ℝ) / 2 * (1 / 2) * 2 = 1 / 2 by norm_num,
      show (1 : ℝ) / (1 - 1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hKs_pos : 0 < Ks 2 (1 / 2) (1 / 2) := Ks_pos (by norm_num) (by norm_num) (by norm_num)
  have hne : Ks 2 (1 / 2) (1 / 2) / 2 ≠ Ks 2 (1 / 2) (1 / 2) := by
    rw [hKs]
    norm_num
  refine ⟨{ ℓ := fun _ => 1 / 2
            k0 := fun _ => Ks 2 (1 / 2) (1 / 2) / 2
            ℓ_nonneg := fun _ => by norm_num
            k0_nonneg := fun _ => div_nonneg hKs_pos.le (by norm_num)
            has := fun _ => Or.inl (by norm_num)
            ℓ_sum := by rw [Fin.sum_univ_two]; norm_num
            k0_sum := by rw [Fin.sum_univ_two]; ring },
    { ℓ := fun _ => 1 / 2
      k0 := fun i => if i = 0 then Ks 2 (1 / 2) (1 / 2) else 0
      ℓ_nonneg := fun _ => by norm_num
      k0_nonneg := fun i => by split <;> [exact hKs_pos.le; exact le_refl 0]
      has := fun _ => Or.inl (by norm_num)
      ℓ_sum := by rw [Fin.sum_univ_two]; norm_num
      k0_sum := by rw [Fin.sum_univ_two]; simp },
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hKs, hKs_pos, rfl, rfl, rfl, by simp, by simp,
    by exact hne,
    stationary_equilibrium (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) _,
    stationary_equilibrium (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) _,
    fun t => distribution_free (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ t⟩

end EndogenousStationaryGE

#print axioms EndogenousStationaryGE.stationary_iff
#print axioms EndogenousStationaryGE.converges
#print axioms EndogenousStationaryGE.holding_converges
#print axioms EndogenousStationaryGE.stationary_return
#print axioms EndogenousStationaryGE.stationary_equilibrium
#print axioms EndogenousStationaryGE.matches_capstone
#print axioms EndogenousStationaryGE.distribution_free
#print axioms EndogenousStationaryGE.distribution_free_equal_patience_share_step
#print axioms EndogenousStationaryGE.stationary_equilibrium_witness
