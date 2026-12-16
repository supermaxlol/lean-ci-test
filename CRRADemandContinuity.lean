/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import IncompleteMultiAsset
import CRRAValueIteration

/-!
# CRRA demand moves continuously with state prices (Stage 1113)

Setting: Stage 380. One date, finitely many states with probabilities `π s > 0`, finitely many
assets with any payoffs `d j s` (markets may be incomplete). A household has marginal utility
`c^{-γ}` with any `γ > 0` and an endowment portfolio `e` that pays a positive amount in every
state. It faces state prices `ψ s > 0`, so asset `j` costs `∑ ψ s d j s`.

**Results.**
* `floor_bound`: at an optimum, every state's consumption below half the endowment's smallest
  payoff obeys `π s x_s^{-γ} (m/2) ≤ (∑ π) m^{-γ} (W/c)`, where `c` is any lower bound on the
  state prices and `W` any upper bound on wealth.
* `floor_pos`: so consumption has a positive floor in every state that holds uniformly over
  all state prices bounded below by `c` with wealth at most `W`. This is the uniform interiority
  bound that Stage 380 named as missing.
* `upper_bound`: consumption is at most `W / c` in every state.
* `payoff_continuous`: if state prices `ψ_n → ψ` (all positive), the optimal payoffs at `ψ_n`
  converge to the optimal payoff at `ψ`.
* `portfolio_continuous`: with non-redundant assets the optimal portfolios themselves converge.
* `payoff_without_probability_NEGATIVE` (NEGATIVE): without positive state probabilities,
  optimal payoffs need not converge. Every affordable payoff is then optimal.

**What this closes.** Stage 380 proved the optimum exists and is unique at each price, and left
continuity in the state prices OPEN. That is the second of the three ingredients that Stages
371 and 375 named for equilibrium with many assets, incomplete markets and heterogeneous CRRA.

**Built on.** Stage 380 (`exists_optimum`, `optimum_payoff_unique`, `portfolio_unique`,
`hasDeriv_line`, `deriv_nonpos`, `isClosed_Mset`, `cost_qp`, `pay_line`, `cost_line`),
Stage 768 (`root_pow`).

**Not claimed here.** The fixed point over prices, which must handle state prices tending to
zero (the third ingredient). Continuity in asset prices when several state-price vectors give
the same asset prices (Stage 414 states demand in asset prices). Equilibrium existence for
Stages 375, 380 and 414 stays OPEN.
-/

noncomputable section
open scoped BigOperators Classical
open Finset Filter Topology Set IncompleteMultiAsset

namespace CRRADemandContinuity

variable {S J : Type*} [Fintype S] [Fintype J]

/-- `θ` is optimal at state prices `ψ` for endowment portfolio `e`. -/
def Opt (π : S → ℝ) (u : ℝ → ℝ) (d : J → S → ℝ) (e : J → ℝ) (ψ : S → ℝ) (θ : J → ℝ) : Prop :=
  cost (qp ψ d) θ ≤ cost (qp ψ d) e ∧ (∀ s, 0 < pay d θ s) ∧
    ∀ θ', cost (qp ψ d) θ' ≤ cost (qp ψ d) e → (∀ s, 0 < pay d θ' s) →
      EU π u d θ' ≤ EU π u d θ

/-- Stage 380: an optimum exists. -/
theorem opt_exists [Nonempty S] (π : S → ℝ) (hπ : ∀ s, 0 < π s) (γ : ℝ) (hγ : 0 < γ)
    (u : ℝ → ℝ) (hu : ∀ c, 0 < c → HasDerivAt u (c ^ (-γ)) c) (d : J → S → ℝ)
    (ψ : S → ℝ) (hψ : ∀ s, 0 < ψ s) (e : J → ℝ) (he : ∀ s, 0 < pay d e s) :
    ∃ θ, Opt π u d e ψ θ :=
  exists_optimum π hπ γ hγ u hu d ψ hψ e he

omit [Fintype S] in
lemma pay_smul (d : J → S → ℝ) (c : ℝ) (θ : J → ℝ) (s : S) :
    pay d (fun j => c * θ j) s = c * pay d θ s := by
  unfold pay
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma cost_smul (q : J → ℝ) (c : ℝ) (θ : J → ℝ) : cost q (fun j => c * θ j) = c * cost q θ := by
  unfold cost
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- Consumption is at most `W / c`. -/
theorem upper_bound {π : S → ℝ} {u : ℝ → ℝ} {d : J → S → ℝ} {e : J → ℝ} {ψ : S → ℝ}
    {c W : ℝ} (hc : 0 < c) (hcψ : ∀ s, c ≤ ψ s) (hW : ∑ s, ψ s * pay d e s ≤ W)
    {θ : J → ℝ} (hθ : Opt π u d e ψ θ) (s : S) : pay d θ s ≤ W / c := by
  obtain ⟨hb, hpos, -⟩ := hθ
  rw [cost_qp, cost_qp] at hb
  have hψ0 : ∀ s, 0 ≤ ψ s := fun s => hc.le.trans (hcψ s)
  rw [le_div_iff₀ hc]
  have h1 : ψ s * pay d θ s ≤ ∑ t, ψ t * pay d θ t :=
    single_le_sum (f := fun t => ψ t * pay d θ t)
      (fun t _ => mul_nonneg (hψ0 t) (hpos t).le) (mem_univ s)
  have h2 : pay d θ s * c ≤ pay d θ s * ψ s := mul_le_mul_of_nonneg_left (hcψ s) (hpos s).le
  have := mul_comm (pay d θ s) (ψ s)
  linarith

/-- The marginal-utility bound at an optimum. -/
theorem floor_bound (π : S → ℝ) (hπ : ∀ s, 0 < π s) (γ : ℝ) (hγ : 0 < γ) (u : ℝ → ℝ)
    (hu : ∀ c, 0 < c → HasDerivAt u (c ^ (-γ)) c) (d : J → S → ℝ) (e : J → ℝ)
    {m : ℝ} (hm0 : 0 < m) (hm : ∀ s, m ≤ pay d e s) {ψ : S → ℝ} {c W : ℝ} (hc : 0 < c)
    (hcψ : ∀ s, c ≤ ψ s) (hW : ∑ s, ψ s * pay d e s ≤ W) {θ : J → ℝ}
    (hθ : Opt π u d e ψ θ) (s0 : S) (hs0 : pay d θ s0 ≤ m / 2) :
    π s0 * pay d θ s0 ^ (-γ) * (m / 2) ≤ (∑ s, π s) * (m ^ (-γ) * (W / c)) := by
  have hub := upper_bound hc hcψ hW hθ
  obtain ⟨hb, hpos, hopt⟩ := hθ
  obtain ⟨x, hpx⟩ : ∃ x : S → ℝ, ∀ s, pay d θ s = x s := ⟨_, fun s => rfl⟩
  have hxpos : ∀ s, 0 < x s := fun s => hpx s ▸ hpos s
  have he : ∀ s, 0 < pay d e s := fun s => lt_of_lt_of_le hm0 (hm s)
  have hψ0 : ∀ s, 0 ≤ ψ s := fun s => hc.le.trans (hcψ s)
  have hW0 : 0 ≤ W := le_trans (sum_nonneg fun s _ => mul_nonneg (hψ0 s) (he s).le) hW
  have hWc : 0 ≤ W / c := div_nonneg hW0 hc.le
  have hmr : 0 ≤ m ^ (-γ) := Real.rpow_nonneg hm0.le _
  have hD : ∑ s, π s * x s ^ (-γ) * (pay d e s - x s) ≤ 0 := by
    refine deriv_nonpos _ _ (hasDeriv_line π γ u hu x (fun s => pay d e s) hxpos) ?_
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
    have hpt : ∀ s, 0 < pay d (fun j => θ j + t * (e j - θ j)) s := fun s => by
      rw [pay_line, pay_sub, hpx]
      have := hxpos s
      have := he s
      nlinarith [ht.1, ht.2]
    have hct : cost (qp ψ d) (fun j => θ j + t * (e j - θ j)) ≤ cost (qp ψ d) e := by
      rw [cost_line, cost_sub]
      nlinarith [ht.1, ht.2]
    have h := hopt _ hct hpt
    have e1 : EU π u d (fun j => θ j + t * (e j - θ j)) =
        V π u (fun s => x s + t * (pay d e s - x s)) := by
      unfold EU V
      exact sum_congr rfl fun s _ => by rw [pay_line, pay_sub, hpx]
    have e2 : EU π u d θ = V π u x := by
      unfold EU V
      simp only [hpx]
    rw [e1, e2] at h
    simpa using h
  have hterm : ∀ s, -(π s * (m ^ (-γ) * (W / c))) ≤ π s * x s ^ (-γ) * (pay d e s - x s) := by
    intro s
    have hr : 0 ≤ x s ^ (-γ) := Real.rpow_nonneg (hxpos s).le _
    have hcst : 0 ≤ π s * (m ^ (-γ) * (W / c)) := mul_nonneg (hπ s).le (mul_nonneg hmr hWc)
    rcases le_or_gt (x s) (pay d e s) with h | h
    · have : 0 ≤ π s * x s ^ (-γ) * (pay d e s - x s) :=
        mul_nonneg (mul_nonneg (hπ s).le hr) (by linarith)
      linarith
    · have hxm : m ≤ x s := by linarith [hm s]
      have hpow : x s ^ (-γ) ≤ m ^ (-γ) := Real.rpow_le_rpow_of_nonpos hm0 hxm (by linarith)
      have h1 : m ^ (-γ) * (pay d e s - x s) ≤ x s ^ (-γ) * (pay d e s - x s) :=
        mul_le_mul_of_nonpos_right hpow (by linarith)
      have hxw : x s ≤ W / c := hpx s ▸ hub s
      have h2 : m ^ (-γ) * (-(W / c)) ≤ m ^ (-γ) * (pay d e s - x s) :=
        mul_le_mul_of_nonneg_left (by linarith [he s]) hmr
      have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) (hπ s).le
      linarith
  have hb0 : π s0 * x s0 ^ (-γ) * (m / 2) ≤ π s0 * x s0 ^ (-γ) * (pay d e s0 - x s0) := by
    have hdp : 0 ≤ π s0 * x s0 ^ (-γ) := mul_nonneg (hπ s0).le (Real.rpow_nonneg (hxpos s0).le _)
    have : x s0 ≤ m / 2 := hpx s0 ▸ hs0
    exact mul_le_mul_of_nonneg_left (by linarith [hm s0]) hdp
  have hsplit := (add_sum_erase univ
    (fun s => π s * x s ^ (-γ) * (pay d e s - x s)) (mem_univ s0)).symm
  have hrest : -((∑ s, π s) * (m ^ (-γ) * (W / c))) ≤
      ∑ s ∈ univ.erase s0, π s * x s ^ (-γ) * (pay d e s - x s) := by
    have h1 : ∑ s ∈ univ.erase s0, -(π s * (m ^ (-γ) * (W / c))) ≤
        ∑ s ∈ univ.erase s0, π s * x s ^ (-γ) * (pay d e s - x s) :=
      sum_le_sum fun s _ => hterm s
    have h2 : ∑ s ∈ univ.erase s0, π s * (m ^ (-γ) * (W / c)) ≤
        ∑ s, π s * (m ^ (-γ) * (W / c)) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        fun s _ _ => mul_nonneg (hπ s).le (mul_nonneg hmr hWc)
    rw [sum_neg_distrib] at h1
    rw [sum_mul]
    linarith
  rw [hpx s0]
  linarith

/-- A positive floor on consumption in state `s`, uniform over all state prices at least `c`
with wealth at most `W`. -/
theorem floor_pos (π : S → ℝ) (hπ : ∀ s, 0 < π s) (γ : ℝ) (hγ : 0 < γ) (u : ℝ → ℝ)
    (hu : ∀ c, 0 < c → HasDerivAt u (c ^ (-γ)) c) (d : J → S → ℝ) (e : J → ℝ)
    {m : ℝ} (hm0 : 0 < m) (hm : ∀ s, m ≤ pay d e s) {c W : ℝ} (hc : 0 < c) (hW0 : 0 ≤ W)
    (s : S) : ∃ δ > 0, ∀ ψ : S → ℝ, (∀ t, c ≤ ψ t) → ∑ t, ψ t * pay d e t ≤ W →
      ∀ θ, Opt π u d e ψ θ → δ ≤ pay d θ s := by
  set A1 := (∑ t, π t) * (m ^ (-γ) * (W / c)) + 1 with hA1
  have hA0 : 0 ≤ (∑ t, π t) * (m ^ (-γ) * (W / c)) :=
    mul_nonneg (sum_nonneg fun t _ => (hπ t).le)
      (mul_nonneg (Real.rpow_nonneg hm0.le _) (div_nonneg hW0 hc.le))
  have hA1p : 0 < A1 := by linarith
  have hK : 0 < π s * (m / 2) / A1 := by have := hπ s; positivity
  refine ⟨min (m / 2) ((π s * (m / 2) / A1) ^ (1 / γ)),
    lt_min (by linarith) (Real.rpow_pos_of_pos hK _), fun ψ hcψ hW θ hθ => ?_⟩
  by_contra hlt
  push Not at hlt
  have hx0 : 0 < pay d θ s := hθ.2.1 s
  have h1 : pay d θ s ≤ m / 2 := (lt_of_lt_of_le hlt (min_le_left _ _)).le
  have hfb := floor_bound π hπ γ hγ u hu d e hm0 hm hc hcψ hW hθ s h1
  have h2 : pay d θ s < (π s * (m / 2) / A1) ^ (1 / γ) := lt_of_lt_of_le hlt (min_le_right _ _)
  have h3 := Real.rpow_lt_rpow hx0.le h2 hγ
  rw [CRRAValueIteration.root_pow hγ hK] at h3
  have hk : 0 < pay d θ s ^ γ := Real.rpow_pos_of_pos hx0 _
  rw [lt_div_iff₀ hA1p] at h3
  have h4 : A1 < π s * (m / 2) / pay d θ s ^ γ := by
    rw [lt_div_iff₀ hk]
    linarith
  have h5 : π s * pay d θ s ^ (-γ) * (m / 2) = π s * (m / 2) / pay d θ s ^ γ := by
    rw [Real.rpow_neg hx0.le]
    field_simp
  linarith

lemma V_contAt (π : S → ℝ) (γ : ℝ) (u : ℝ → ℝ) (hu : ∀ c, 0 < c → HasDerivAt u (c ^ (-γ)) c)
    {x : S → ℝ} (hx : ∀ s, 0 < x s) : ContinuousAt (V π u) x := by
  unfold V
  exact tendsto_finsetSum _ fun s _ => Filter.Tendsto.const_mul (π s)
    (ContinuousAt.comp (x := x) (hu _ (hx s)).continuousAt
      ((continuous_apply s : Continuous fun p : S → ℝ => p s).continuousAt))

/-- Optimal payoffs converge when state prices converge. -/
theorem payoff_continuous [Nonempty S] (π : S → ℝ) (hπ : ∀ s, 0 < π s) (γ : ℝ) (hγ : 0 < γ)
    (u : ℝ → ℝ) (hu : ∀ c, 0 < c → HasDerivAt u (c ^ (-γ)) c) (d : J → S → ℝ) (e : J → ℝ)
    (he : ∀ s, 0 < pay d e s) {ψ : S → ℝ} (hψ : ∀ s, 0 < ψ s) {ψn : ℕ → S → ℝ}
    (hψn : ∀ n s, 0 < ψn n s) (hlim : Tendsto ψn atTop (𝓝 ψ)) {θ : J → ℝ}
    (hθ : Opt π u d e ψ θ) {θn : ℕ → J → ℝ} (hθn : ∀ n, Opt π u d e (ψn n) (θn n)) :
    Tendsto (fun n => fun s => pay d (θn n) s) atTop (𝓝 fun s => pay d θ s) := by
  -- constants
  set m := univ.inf' univ_nonempty (fun s => pay d e s) with hmdef
  obtain ⟨slo, -, hslo⟩ := exists_mem_eq_inf' univ_nonempty (fun s => pay d e s)
  have hm0 : 0 < m := by rw [hmdef, hslo]; exact he slo
  have hm : ∀ s, m ≤ pay d e s := fun s => inf'_le (fun s => pay d e s) (mem_univ s)
  set qmin := univ.inf' univ_nonempty ψ with hqdef
  obtain ⟨sq, -, hsq⟩ := exists_mem_eq_inf' univ_nonempty ψ
  have hq0 : 0 < qmin := by rw [hqdef, hsq]; exact hψ sq
  have hqle : ∀ s, qmin ≤ ψ s := fun s => inf'_le ψ (mem_univ s)
  set c := qmin / 2 with hcdef
  have hc : 0 < c := by positivity
  set w := ∑ s, ψ s * pay d e s with hwdef
  have hw0 : 0 < w := sum_pos (fun s _ => mul_pos (hψ s) (he s)) univ_nonempty
  set W := w + 1 with hWdef
  have hW0 : 0 ≤ W := by linarith
  have hcoord : ∀ s, Tendsto (fun n => ψn n s) atTop (𝓝 (ψ s)) := tendsto_pi_nhds.1 hlim
  have hwn : Tendsto (fun n => ∑ s, ψn n s * pay d e s) atTop (𝓝 w) :=
    tendsto_finsetSum _ fun s _ => (hcoord s).mul_const _
  have ev1 : ∀ᶠ n in atTop, ∀ s, c ≤ ψn n s := eventually_all.2 fun s =>
    ((hcoord s).eventually (lt_mem_nhds (by linarith [hqle s] : c < ψ s))).mono fun _ h => h.le
  have ev2 : ∀ᶠ n in atTop, ∑ s, ψn n s * pay d e s ≤ W :=
    (hwn.eventually (gt_mem_nhds (by linarith : w < W))).mono fun _ h => h.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ev1.and ev2)
  choose δ hδ0 hδ using fun s => floor_pos π hπ γ hγ u hu d e hm0 hm hc hW0 s
  set C : Set (S → ℝ) := univ.pi fun s => Icc (δ s) (W / c) with hC
  have hCc : IsCompact C := isCompact_univ_pi fun s => isCompact_Icc
  have hinC : ∀ n, N ≤ n → (fun s => pay d (θn n) s) ∈ C := fun n hn => by
    rw [hC, Set.mem_univ_pi]
    intro s
    exact ⟨hδ s (ψn n) (hN n hn).1 (hN n hn).2 (θn n) (hθn n),
      upper_bound hc (hN n hn).1 (hN n hn).2 (hθn n) s⟩
  -- every subsequence has a further subsequence converging to the optimum
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨K, hK⟩ := eventually_atTop.1 (tendsto_atTop.1 hns N)
  set z : ℕ → S → ℝ := fun k => fun s => pay d (θn (ns (k + K))) s with hz
  have hzC : ∀ k, z k ∈ C := fun k => hinC _ (hK _ (by omega))
  obtain ⟨a, haC, φ, hφ, hza⟩ := hCc.tendsto_subseq hzC
  set r : ℕ → ℕ := fun k => ns (φ k + K) with hr
  have hrt : Tendsto r atTop atTop :=
    hns.comp (tendsto_atTop_mono (fun k => Nat.le_add_right (φ k) K) hφ.tendsto_atTop)
  have hψr : Tendsto (fun k => ψn (r k)) atTop (𝓝 ψ) := hlim.comp hrt
  have hcr : ∀ s, Tendsto (fun k => ψn (r k) s) atTop (𝓝 (ψ s)) := tendsto_pi_nhds.1 hψr
  have hzs : ∀ s, Tendsto (fun k => z (φ k) s) atTop (𝓝 (a s)) :=
    tendsto_pi_nhds.1 (by simpa [Function.comp_def] using hza)
  have hapos : ∀ s, 0 < a s := fun s => by
    have := (Set.mem_univ_pi.1 haC) s
    exact lt_of_lt_of_le (hδ0 s) this.1
  -- the limit is marketed
  have haM : a ∈ Mset d := (isClosed_Mset d).mem_of_tendsto hza
    (Eventually.of_forall fun k => ⟨θn (ns (φ k + K)), rfl⟩)
  obtain ⟨θa, hθa⟩ := haM
  have hpa : ∀ s, pay d θa s = a s := fun s => congrFun hθa s
  -- the limit is affordable
  have hwr : Tendsto (fun k => ∑ s, ψn (r k) s * pay d e s) atTop (𝓝 w) := hwn.comp hrt
  have haff : ∑ s, ψ s * a s ≤ w := by
    have hl : Tendsto (fun k => ∑ s, ψn (r k) s * z (φ k) s) atTop (𝓝 (∑ s, ψ s * a s)) :=
      tendsto_finsetSum _ fun s _ => (hcr s).mul (hzs s)
    refine le_of_tendsto_of_tendsto' hl hwr fun k => ?_
    have h := (hθn (r k)).1
    rw [cost_qp, cost_qp] at h
    exact h
  -- the limit is optimal
  have hopt : ∀ θ', cost (qp ψ d) θ' ≤ cost (qp ψ d) e → (∀ s, 0 < pay d θ' s) →
      EU π u d θ' ≤ EU π u d θa := by
    intro θ' hb' hp'
    rw [cost_qp, cost_qp] at hb'
    set y := fun s => pay d θ' s with hy
    have hyv : 0 < ∑ s, ψ s * y s := sum_pos (fun s _ => mul_pos (hψ s) (hp' s)) univ_nonempty
    set yn := fun k => ∑ s, ψn (r k) s * y s with hyn
    have hynpos : ∀ k, 0 < yn k := fun k =>
      sum_pos (fun s _ => mul_pos (hψn _ s) (hp' s)) univ_nonempty
    have hynt : Tendsto yn atTop (𝓝 (∑ s, ψ s * y s)) :=
      tendsto_finsetSum _ fun s _ => (hcr s).mul_const _
    set cn := fun k => min 1 ((∑ s, ψn (r k) s * pay d e s) / yn k) with hcn
    have hcnt : Tendsto cn atTop (𝓝 1) := by
      have h := tendsto_const_nhds (x := (1 : ℝ)).min (hwr.div hynt hyv.ne')
      have h1 : min 1 (w / ∑ s, ψ s * y s) = 1 :=
        min_eq_left ((one_le_div hyv).2 (by simpa [hy] using hb'))
      rwa [h1] at h
    have hcnpos : ∀ k, 0 < cn k := fun k => by
      have : 0 < ∑ s, ψn (r k) s * pay d e s :=
        sum_pos (fun s _ => mul_pos (hψn _ s) (he s)) univ_nonempty
      exact lt_min one_pos (div_pos this (hynpos k))
    have hstep : ∀ k, V π u (fun s => cn k * y s) ≤ V π u (z (φ k)) := fun k => by
      have hcost : cost (qp (ψn (r k)) d) (fun j => cn k * θ' j) ≤ cost (qp (ψn (r k)) d) e := by
        rw [cost_smul, cost_qp, cost_qp]
        have h1 : cn k ≤ (∑ s, ψn (r k) s * pay d e s) / yn k := min_le_right _ _
        rw [le_div_iff₀ (hynpos k)] at h1
        simpa [hyn, hy] using h1
      have hpos : ∀ s, 0 < pay d (fun j => cn k * θ' j) s := fun s => by
        rw [pay_smul]; exact mul_pos (hcnpos k) (hp' s)
      have h := (hθn (r k)).2.2 _ hcost hpos
      have e1 : EU π u d (fun j => cn k * θ' j) = V π u (fun s => cn k * y s) := by
        unfold EU V
        exact sum_congr rfl fun s _ => by rw [pay_smul]
      rw [e1] at h
      exact h
    have hlimy : Tendsto (fun k => V π u (fun s => cn k * y s)) atTop (𝓝 (V π u y)) := by
      have h1 : Tendsto (fun k => fun s => cn k * y s) atTop (𝓝 y) := by
        rw [tendsto_pi_nhds]
        intro s
        simpa using hcnt.mul_const (y s)
      exact (V_contAt π γ u hu hp').tendsto.comp h1
    have hlima : Tendsto (fun k => V π u (z (φ k))) atTop (𝓝 (V π u a)) :=
      (V_contAt π γ u hu hapos).tendsto.comp (by simpa [Function.comp_def] using hza)
    have := le_of_tendsto_of_tendsto' hlimy hlima hstep
    have e2 : EU π u d θa = V π u a := by
      unfold EU V
      simp only [hpa]
    rw [e2]
    exact this
  have hθaopt : Opt π u d e ψ θa := by
    refine ⟨?_, fun s => (hpa s).symm ▸ hapos s, hopt⟩
    rw [cost_qp, cost_qp]
    simpa [hpa] using haff
  have heq := optimum_payoff_unique π hπ γ hγ u hu d (qp ψ d) (cost (qp ψ d) e) θa θ
    hθaopt.1 hθ.1 hθaopt.2.1 hθ.2.1 hθaopt.2.2 hθ.2.2
  have ha : a = fun s => pay d θ s := funext fun s => by rw [← hpa s, heq s]
  refine ⟨fun k => φ k + K, ?_⟩
  rw [← ha]
  simpa [Function.comp_def, hz] using hza

/-- With non-redundant assets the optimal portfolios converge too. -/
theorem portfolio_continuous [Nonempty S] (π : S → ℝ) (hπ : ∀ s, 0 < π s) (γ : ℝ) (hγ : 0 < γ)
    (u : ℝ → ℝ) (hu : ∀ c, 0 < c → HasDerivAt u (c ^ (-γ)) c) (d : J → S → ℝ)
    (hli : ∀ v : J → ℝ, (∀ s, ∑ j, v j * d j s = 0) → v = 0) (e : J → ℝ)
    (he : ∀ s, 0 < pay d e s) {ψ : S → ℝ} (hψ : ∀ s, 0 < ψ s) {ψn : ℕ → S → ℝ}
    (hψn : ∀ n s, 0 < ψn n s) (hlim : Tendsto ψn atTop (𝓝 ψ)) {θ : J → ℝ}
    (hθ : Opt π u d e ψ θ) {θn : ℕ → J → ℝ} (hθn : ∀ n, Opt π u d e (ψn n) (θn n)) :
    Tendsto θn atTop (𝓝 θ) := by
  have hker : LinearMap.ker (payL d) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    apply hli v
    intro s
    have := congrFun hv s
    simpa [payL, pay] using this
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (payL d) hker
  have hp := payoff_continuous π hπ γ hγ u hu d e he hψ hψn hlim hθ hθn
  rw [Metric.tendsto_atTop] at hp ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hp (ε / (K + 1)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hK.le_mul_dist (θn n) θ
  have h2 := hN n hn
  have e1 : (payL d) (θn n) = fun s => pay d (θn n) s := rfl
  have e2 : (payL d) θ = fun s => pay d θ s := rfl
  rw [e1, e2] at h1
  have hK0 : (0 : ℝ) ≤ K := K.2
  calc dist (θn n) θ ≤ K * dist (fun s => pay d (θn n) s) (fun s => pay d θ s) := h1
    _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left h2.le hK0
    _ < ε := by
      rw [mul_div_assoc']
      rw [div_lt_iff₀ (by positivity)]
      nlinarith

/-- NEGATIVE. Drop positive state probabilities in `payoff_continuous`.
There is one state and one asset. The state probability is zero.
Utility is log. The asset and endowment payoffs are one and three.
State prices are constant at one. Every affordable positive payoff is optimal.
Choose payoffs alternating between one and two. They do not converge to one. -/
theorem payoff_without_probability_NEGATIVE :
    ¬ (∀ s : Unit, 0 < (fun _ : Unit => (0 : ℝ)) s) ∧
      (∀ c, 0 < c → HasDerivAt Real.log (c ^ (-(1 : ℝ))) c) ∧
      (∀ s : Unit, 0 < pay (fun _ _ : Unit => (1 : ℝ)) (fun _ : Unit => (3 : ℝ)) s) ∧
      (∀ s : Unit, 0 < (fun _ : Unit => (1 : ℝ)) s) ∧
      (∀ (n : ℕ) (s : Unit), 0 < (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) n s) ∧
      Tendsto (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) atTop
        (𝓝 fun _ : Unit => (1 : ℝ)) ∧
      Opt (fun _ : Unit => (0 : ℝ)) Real.log (fun _ _ : Unit => (1 : ℝ))
        (fun _ : Unit => (3 : ℝ)) (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ)) ∧
      (∀ n : ℕ, Opt (fun _ : Unit => (0 : ℝ)) Real.log (fun _ _ : Unit => (1 : ℝ))
        (fun _ : Unit => (3 : ℝ)) (fun _ : Unit => (1 : ℝ))
        (fun _ : Unit => if Even n then (1 : ℝ) else 2)) ∧
      ¬ Tendsto (fun n : ℕ => fun s : Unit => pay (fun _ _ : Unit => (1 : ℝ))
          (fun _ : Unit => if Even n then (1 : ℝ) else 2) s) atTop
        (𝓝 fun s : Unit => pay (fun _ _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ)) s) := by
  have hopt : ∀ θ : Unit → ℝ, θ () ≤ 3 → 0 < θ () →
      Opt (fun _ : Unit => (0 : ℝ)) Real.log (fun _ _ : Unit => (1 : ℝ))
        (fun _ : Unit => (3 : ℝ)) (fun _ : Unit => (1 : ℝ)) θ := by
    intro θ hle hpos
    unfold Opt
    refine ⟨?_, fun s => ?_, fun θ' _ _ => ?_⟩
    · simpa [cost, qp] using hle
    · simpa [pay] using hpos
    · simp [EU]
  refine ⟨by simp, fun c hc => ?_, fun s => by simp [pay], fun s => one_pos,
    fun n s => one_pos, tendsto_const_nhds, hopt _ (by norm_num) one_pos,
    fun n => hopt _ ?_ ?_, ?_⟩
  · rw [Real.rpow_neg_one]
    exact Real.hasDerivAt_log hc.ne'
  · by_cases hn : Even n <;> simp only [hn, ↓reduceIte] <;> norm_num
  · by_cases hn : Even n <;> simp [hn]
  · intro hlim
    have hcomp := hlim.comp
      (tendsto_atTop_mono (fun n : ℕ => by omega : ∀ n : ℕ, n ≤ 2 * n + 1)
        tendsto_id)
    have heq : (fun n => fun s => pay (fun _ _ : Unit => (1 : ℝ))
        (fun _ => if Even (2 * n + 1) then (1 : ℝ) else 2) s) =
        fun _ => fun _ : Unit => (2 : ℝ) := by
      funext n
      funext s
      have hn : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
      simp [pay, hn]
    have hlimθ : (fun s => pay (fun _ _ : Unit => (1 : ℝ))
        (fun _ : Unit => (1 : ℝ)) s) = fun _ : Unit => (1 : ℝ) := by
      funext s
      simp [pay]
    simp only [Function.comp_def] at hcomp
    rw [heq, hlimθ] at hcomp
    have huniq := tendsto_nhds_unique hcomp tendsto_const_nhds
    have hval := congrFun huniq ()
    norm_num at hval

end CRRADemandContinuity

#print axioms CRRADemandContinuity.payoff_without_probability_NEGATIVE
#print axioms CRRADemandContinuity.opt_exists
#print axioms CRRADemandContinuity.upper_bound
#print axioms CRRADemandContinuity.floor_bound
#print axioms CRRADemandContinuity.floor_pos
#print axioms CRRADemandContinuity.payoff_continuous
#print axioms CRRADemandContinuity.portfolio_continuous
