import PrimaryCRRAFormation
import EffortFixedPoint

/-! Stage 795 (draft): forward-looking formation. Buyers at date 0 price every later per-unit payout of the cycle,
and the valuation is an infinite-horizon fixed point.

In 399/404 and 794 a formation unit pays only its date-1 output. Here a unit also carries the claim to every later
per-unit payout of the cycle (reserve income, dividends, whatever the cycle pays per unit at dates `t ≥ 1`). Its
state-contingent value at date 1 is `V s`: the discounted sum of those payouts. Buyers value a unit at formation by
date-1 output plus `V s` (`lift`). Their holdings `a` in turn determine the cycle that follows, and so the payouts
that `V` is supposed to price. That map is `C : holdings → continuation value`. A forward-looking equilibrium
(`Forward`) is a value `V`, a price `q` and holdings `a` such that:
- `(q, a)` is a voluntary formation equilibrium (399) when a unit pays `output + V`;
- `C a = V`: the value buyers priced is the value the cycle actually pays, given the holdings they chose.

(i)   `demand_jcont`, `price_cont`, `hold_cont`: CRRA demand is jointly continuous in the continuation value and
      the price; the clearing price and every buyer's holdings are continuous in the continuation value.
(ii)  `forward_exists`: if every continuation value in the box `[0, M]^S` admits formation (399's cost-demand
      condition) and `C` is continuous and maps nonnegative holdings into the box, a forward-looking equilibrium
      exists (Brouwer, via the accepted `FixedPointTheorems.brouwer`).
(iii) `pv_mem`, `pv_continuous`, `forward_exists_stream`: the infinite-horizon case. If the cycle pays per unit
      `d t a s ∈ [0, D]` at date `t` and each date's payout is continuous in holdings, the present value
      `Σ_t βᵗ d t a s` (`β ∈ [0, 1)`) lies in `[0, D/(1 − β)]` and is continuous in holdings, so a forward-looking
      equilibrium exists with no further assumption.
(iv)  `forward_formation_unique`: given the continuation value, price and holdings are unique.
      `forward_unique`: under a contraction (`C ∘ holdings` Lipschitz with constant `< 1`) the whole forward-looking
      equilibrium is unique.
(v)   `forward_prorata`: when the cycle's per-unit payout depends on holdings only through their total (a pro-rata
      claim), the continuation value is pinned at `c(supply)`. A forward-looking equilibrium then exists iff 399's
      cost-demand condition holds at that value, and it is unique. No fixed-point theorem is needed.

Not claimed: that the 788 cycle's per-unit payout at each date is continuous in formation holdings. 788 does not
pay per unit (reserve income is paid by fixed fund shares `ω`). Here `C` (or the stream `d`) is a supplied
primitive with stated properties, not derived from the 788 step. -/
noncomputable section
open scoped BigOperators
open Set Finset Filter Topology
open scoped Classical

namespace ForwardFormation
open PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation EffortFixedPoint

variable {I S : Type*} [Fintype I] [Fintype S]

/-- Continuation value clipped to `[0, M]`: equal to `V s` on the box, always nonnegative. -/
def vclip (M : ℝ) (V : S → ℝ) (s : S) : ℝ := max (min (V s) M) 0

omit [Fintype S] in
theorem vclip_nonneg (M : ℝ) (V : S → ℝ) (s : S) : 0 ≤ vclip M V s := le_max_right _ _

/-- The box of continuation values. -/
def box (M : ℝ) : Set (S → ℝ) := Icc 0 (fun _ => M)

omit [Fintype S] in
theorem vclip_of_mem {M : ℝ} {V : S → ℝ} (hV : V ∈ box M) (s : S) : vclip M V s = V s := by
  have h1 : 0 ≤ V s := hV.1 s
  have h2 : V s ≤ M := hV.2 s
  unfold vclip
  rw [min_eq_left h2, max_eq_left h1]

omit [Fintype S] in
theorem vclip_mem {M : ℝ} (hM : 0 ≤ M) (V : S → ℝ) : (fun s => vclip M V s) ∈ box M :=
  ⟨fun s => vclip_nonneg M V s, fun _ => max_le (min_le_right _ _) hM⟩

omit [Fintype S] in
theorem vclip_idem {M : ℝ} (hM : 0 ≤ M) (V : S → ℝ) (s : S) :
    vclip M (fun s => vclip M V s) s = vclip M V s :=
  vclip_of_mem (vclip_mem hM V) s

omit [Fintype S] in
theorem vclip_continuous (M : ℝ) (s : S) : Continuous fun V : S → ℝ => vclip M V s :=
  ((continuous_apply s).min continuous_const).max continuous_const

/-- Formation economy whose unit pays date-1 output plus a nonnegative continuation value `U s`. -/
def liftU (E : Economy I S) (U : S → ℝ) (hU : ∀ s, 0 ≤ U s) : Economy I S where
  buyers i :=
    { cash := (E.buyers i).cash
      gamma := (E.buyers i).gamma
      income := (E.buyers i).income
      eta := (E.buyers i).eta
      weight := (E.buyers i).weight
      output := fun s => E.output s + U s
      cash_pos := (E.buyers i).cash_pos
      gamma_pos := (E.buyers i).gamma_pos
      income_pos := (E.buyers i).income_pos
      eta_pos := (E.buyers i).eta_pos
      weight_nonneg := (E.buyers i).weight_nonneg
      output_nonneg := fun s => add_nonneg (E.output_nonneg s) (hU s) }
  output s := E.output s + U s
  output_nonneg s := add_nonneg (E.output_nonneg s) (hU s)
  commonOutput _ _ := rfl

omit [Fintype I] [Fintype S] in
theorem liftU_congr (E : Economy I S) {U U' : S → ℝ} (h : U = U') (hU : ∀ s, 0 ≤ U s)
    (hU' : ∀ s, 0 ≤ U' s) : liftU E U hU = liftU E U' hU' := by
  subst h; rfl

/-- The forward-looking formation economy at continuation value `V` (clipped to the box). -/
def lift (E : Economy I S) (M : ℝ) (V : S → ℝ) : Economy I S :=
  liftU E (fun s => vclip M V s) (vclip_nonneg M V)

omit [Fintype I] [Fintype S] in
theorem lift_clip (E : Economy I S) {M : ℝ} (hM : 0 ≤ M) (V : S → ℝ) :
    lift E M (fun s => vclip M V s) = lift E M V :=
  liftU_congr E (funext fun s => vclip_idem hM V s) _ _

omit [Fintype I] [Fintype S] in
/-- Planned date-1 wealth in the forward economy: income plus holdings times (output + continuation value). -/
theorem lift_future (E : Economy I S) {M : ℝ} {V : S → ℝ} (hV : V ∈ box M) (i : I) (s : S) (a : ℝ) :
    future ((lift E M V).buyers i) s a = (E.buyers i).income s + a * (E.output s + V s) := by
  show (E.buyers i).income s + a * (E.output s + vclip M V s) = _
  rw [vclip_of_mem hV]

/-! ### (i) Continuity in the continuation value -/

omit [Fintype I] in
theorem score_cont (E : Economy I S) (M : ℝ) (i : I) {a : ℝ} (ha : 0 ≤ a) {V0 : S → ℝ} {q0 : ℝ}
    (hc : 0 < (E.buyers i).cash - q0 * a) :
    ContinuousAt (fun p : (S → ℝ) × ℝ => score ((lift E M p.1).buyers i) p.2 a) (V0, q0) := by
  have hfut : ∀ (p : (S → ℝ) × ℝ) s, 0 < (E.buyers i).income s + a * (E.output s + vclip M p.1 s) :=
    fun p s => by
      have h1 := (E.buyers i).income_pos s
      have h2 := mul_nonneg ha (add_nonneg (E.output_nonneg s) (vclip_nonneg M p.1 s))
      linarith
  show ContinuousAt (fun p : (S → ℝ) × ℝ =>
      (∑ s, (E.buyers i).weight s * (E.output s + vclip M p.1 s) *
        ((E.buyers i).income s + a * (E.output s + vclip M p.1 s)) ^ (-(E.buyers i).eta s)) -
      p.2 * ((E.buyers i).cash - p.2 * a) ^ (-(E.buyers i).gamma)) (V0, q0)
  have hv : ∀ s, Continuous fun p : (S → ℝ) × ℝ => E.output s + vclip M p.1 s :=
    fun s => continuous_const.add ((vclip_continuous M s).comp continuous_fst)
  have h1 : Continuous fun p : (S → ℝ) × ℝ =>
      ∑ s, (E.buyers i).weight s * (E.output s + vclip M p.1 s) *
        ((E.buyers i).income s + a * (E.output s + vclip M p.1 s)) ^ (-(E.buyers i).eta s) :=
    continuous_finsetSum _ fun s _ =>
      (continuous_const.mul (hv s)).mul
        ((continuous_const.add (continuous_const.mul (hv s))).rpow_const fun p => Or.inl (hfut p s).ne')
  exact h1.continuousAt.sub (continuousAt_snd.mul
    ((continuousAt_const.sub (continuousAt_snd.mul continuousAt_const)).rpow_const (Or.inl hc.ne')))

omit [Fintype I] in
/-- CRRA demand is jointly continuous in (continuation value, price) at every positive price. -/
theorem demand_jcont (E : Economy I S) (M : ℝ) (i : I) {V0 : S → ℝ} {q0 : ℝ} (hq : 0 < q0) :
    ContinuousAt (fun p : (S → ℝ) × ℝ => demand ((lift E M p.1).buyers i) p.2) (V0, q0) := by
  set H0 := (lift E M V0).buyers i with hH0
  have hq' : ∀ᶠ p : (S → ℝ) × ℝ in 𝓝 (V0, q0), 0 < p.2 :=
    continuousAt_snd.eventually (eventually_gt_nhds hq)
  apply tendsto_order.2
  constructor
  · intro l hl
    change l < demand H0 q0 at hl
    by_cases hn : l < 0
    · exact Eventually.of_forall (fun p => lt_of_lt_of_le hn (demand_nonnegative _ p.2))
    · have hl0 : 0 ≤ l := le_of_not_gt hn
      have hd : 0 < (E.buyers i).cash - q0 * demand H0 q0 := (demand_kkt H0 hq).1.2
      have hc0 : 0 < (E.buyers i).cash - q0 * l := by nlinarith [mul_pos hq (sub_pos.2 hl)]
      have hf : Feasible H0 q0 l := ⟨hl0, hc0⟩
      have hdpos : 0 < demand H0 q0 := lt_of_le_of_lt hl0 hl
      have hs : 0 < score H0 q0 l := by
        have h := score_strictAnti H0 hq hf (demand_kkt H0 hq).1 hl
        rw [owned_score_zero H0 hq hdpos] at h
        exact h
      have hcc : ContinuousAt (fun p : (S → ℝ) × ℝ => (E.buyers i).cash - p.2 * l) (V0, q0) :=
        continuousAt_const.sub (continuousAt_snd.mul continuousAt_const)
      have hec := hcc.eventually (eventually_gt_nhds hc0)
      have hes := (score_cont E M i hl0 hc0).eventually (eventually_gt_nhds hs)
      filter_upwards [hq', hec, hes] with p hp hc hs'
      exact positive_score_below _ hp ⟨hl0, hc⟩ hs'
  · intro u hu
    change demand H0 q0 < u at hu
    obtain ⟨b, hb0, hb⟩ := exists_between (lt_min hu (demand_upper H0 hq))
    have hbpos : 0 < b := lt_of_le_of_lt (demand_nonnegative H0 q0) hb0
    have hbu : b < u := lt_of_lt_of_le hb (min_le_left _ _)
    have hbe : b < (E.buyers i).cash / q0 := lt_of_lt_of_le hb (min_le_right _ _)
    have hc0 : 0 < (E.buyers i).cash - q0 * b := by
      have h := (lt_div_iff₀ hq).mp hbe
      linarith
    have hf : Feasible H0 q0 b := ⟨hbpos.le, hc0⟩
    have hs : score H0 q0 b < 0 :=
      lt_of_lt_of_le (score_strictAnti H0 hq (demand_kkt H0 hq).1 hf hb0) (demand_kkt H0 hq).2.1
    have hcc : ContinuousAt (fun p : (S → ℝ) × ℝ => (E.buyers i).cash - p.2 * b) (V0, q0) :=
      continuousAt_const.sub (continuousAt_snd.mul continuousAt_const)
    have hec := hcc.eventually (eventually_gt_nhds hc0)
    have hes := (score_cont E M i hbpos.le hc0).eventually (eventually_lt_nhds hs)
    filter_upwards [hq', hec, hes] with p hp hc hs'
    exact lt_trans (negative_score_above _ hp ⟨hbpos.le, hc⟩ hbpos hs') hbu

theorem agg_jcont (E : Economy I S) (M : ℝ) {V0 : S → ℝ} {q0 : ℝ} (hq : 0 < q0) :
    ContinuousAt (fun p : (S → ℝ) × ℝ => aggregate (lift E M p.1) p.2) (V0, q0) :=
  tendsto_finsetSum _ fun i _ => demand_jcont E M i hq

/-- Formation is admitted at every continuation value in the box (399's cost-demand condition). -/
def Admits (Pl : Plan) (E : Economy I S) (M : ℝ) : Prop :=
  ∀ V ∈ box M, supply Pl ≤ aggregate (lift E M V) (floorPrice Pl)

theorem admits_all {Pl : Plan} {E : Economy I S} {M : ℝ} (hM : 0 ≤ M) (hA : Admits Pl E M)
    (V : S → ℝ) : ∃ q a, Equilibrium Pl (lift E M V) q a := by
  have h := hA _ (vclip_mem hM V)
  rw [lift_clip E hM V] at h
  exact voluntary_formation_exists Pl _ h

/-- The formation price at continuation value `V`. -/
def price (Pl : Plan) (E : Economy I S) (M : ℝ) (V : S → ℝ) : ℝ :=
  if h : ∃ q a, Equilibrium Pl (lift E M V) q a then h.choose else 0

/-- Formation holdings at continuation value `V`. -/
def hold (Pl : Plan) (E : Economy I S) (M : ℝ) (V : S → ℝ) (i : I) : ℝ :=
  demand ((lift E M V).buyers i) (price Pl E M V)

theorem hold_eq {Pl : Plan} {E : Economy I S} {M : ℝ} {V : S → ℝ}
    (h : ∃ q a, Equilibrium Pl (lift E M V) q a) : Equilibrium Pl (lift E M V) (price Pl E M V) (hold Pl E M V) := by
  have hp : price Pl E M V = h.choose := by unfold price; simp only [dite_eq_left h]
  obtain ⟨a, ha⟩ := h.choose_spec
  rw [← hp] at ha
  have hid := actual_optimizer_identified Pl _ ha
  have : a = hold Pl E M V := funext hid
  rw [← this]; exact ha

theorem hold_nonneg (Pl : Plan) (E : Economy I S) (M : ℝ) (V : S → ℝ) (i : I) : 0 ≤ hold Pl E M V i :=
  demand_nonnegative _ _

theorem agg_price {Pl : Plan} {E : Economy I S} {M : ℝ} {V : S → ℝ}
    (h : ∃ q a, Equilibrium Pl (lift E M V) q a) : aggregate (lift E M V) (price Pl E M V) = supply Pl :=
  (hold_eq h).clearing

/-- (i) The formation price is continuous in the continuation value. -/
theorem price_cont {Pl : Plan} {E : Economy I S} {M : ℝ} (hM : 0 ≤ M) (hA : Admits Pl E M)
    (V0 : S → ℝ) : ContinuousAt (price Pl E M) V0 := by
  have hex := admits_all hM hA
  set q0 := price Pl E M V0
  have hq0 : 0 < q0 := (hold_eq (hex V0)).price_pos
  have hagg0 : aggregate (lift E M V0) q0 = supply Pl := agg_price (hex V0)
  have hpos : ∀ V, 0 < price Pl E M V := fun V => (hold_eq (hex V)).price_pos
  have hsec : ∀ {q : ℝ}, 0 < q → ContinuousAt (fun V : S → ℝ => aggregate (lift E M V) q) V0 :=
    fun hq => (agg_jcont E M hq).comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
  apply tendsto_order.2
  constructor
  · intro l hl
    set l' := max l (q0 / 2)
    have hl'0 : 0 < l' := lt_of_lt_of_le (by linarith) (le_max_right l (q0 / 2))
    have hl'q : l' < q0 := max_lt hl (by linarith)
    have hgt : supply Pl < aggregate (lift E M V0) l' := by
      have := aggregate_strict_on_positive (lift E M V0) hl'0 hq0 hl'q (by rw [hagg0]; exact supply_pos Pl)
      rwa [hagg0] at this
    filter_upwards [(hsec hl'0).eventually (eventually_gt_nhds hgt)] with V hV
    by_contra hn
    have hle : price Pl E M V ≤ l' := le_trans (le_of_not_gt hn) (le_max_left l (q0 / 2))
    have hm := aggregate_antitone (lift E M V) (hpos V) hl'0 hle
    rw [agg_price (hex V)] at hm
    linarith
  · intro u hu
    have hu0 : 0 < u := lt_trans hq0 hu
    have hlt : aggregate (lift E M V0) u < supply Pl := by
      rcases lt_or_eq_of_le (Finset.sum_nonneg fun i _ => demand_nonnegative ((lift E M V0).buyers i) u :
          0 ≤ aggregate (lift E M V0) u) with h | h
      · have := aggregate_strict_on_positive (lift E M V0) hq0 hu0 hu h
        rwa [hagg0] at this
      · have h0 : aggregate (lift E M V0) u = 0 := h.symm
        rw [h0]; exact supply_pos Pl
    filter_upwards [(hsec hu0).eventually (eventually_lt_nhds hlt)] with V hV
    by_contra hn
    have hm := aggregate_antitone (lift E M V) hu0 (hpos V) (le_of_not_gt hn)
    rw [agg_price (hex V)] at hm
    linarith

/-- (i) Every buyer's formation holdings are continuous in the continuation value. -/
theorem hold_cont {Pl : Plan} {E : Economy I S} {M : ℝ} (hM : 0 ≤ M) (hA : Admits Pl E M) :
    Continuous (hold Pl E M) := by
  apply continuous_pi; intro i
  apply continuous_iff_continuousAt.2; intro V0
  have hq0 : 0 < price Pl E M V0 := (hold_eq (admits_all hM hA V0)).price_pos
  exact (demand_jcont E M i hq0).comp_of_eq (continuousAt_id.prodMk (price_cont hM hA V0)) rfl

/-! ### (ii) Forward-looking equilibrium -/

/-- A forward-looking formation equilibrium: buyers price the continuation value `V`, form at `(q, a)`, and the
cycle that follows those holdings pays exactly `V`. -/
structure Forward (Pl : Plan) (E : Economy I S) (M : ℝ) (C : (I → ℝ) → S → ℝ) (V : S → ℝ) (q : ℝ)
    (a : I → ℝ) : Prop where
  in_box : V ∈ box M
  formation : Equilibrium Pl (lift E M V) q a
  consistent : C a = V

/-- (ii) Existence of a forward-looking equilibrium (Brouwer). -/
theorem forward_exists {Pl : Plan} {E : Economy I S} {M : ℝ} (hM : 0 ≤ M) (hA : Admits Pl E M)
    {C : (I → ℝ) → S → ℝ} (hC : Continuous C) (hCM : ∀ a : I → ℝ, (∀ i, 0 ≤ a i) → C a ∈ box M) :
    ∃ V q a, Forward Pl E M C V q a := by
  have hle : (0 : S → ℝ) ≤ fun _ => M := fun _ => hM
  obtain ⟨V, hV, hfix⟩ := effort_fixed (J := S) hle (Φ := fun V => C (hold Pl E M V))
    (hC.comp (hold_cont hM hA)).continuousOn (fun V _ => hCM _ (hold_nonneg Pl E M V))
  exact ⟨V, price Pl E M V, hold Pl E M V, hV, hold_eq (admits_all hM hA V), hfix⟩

/-! ### (iii) Infinite horizon: present value of a per-unit payout stream -/

/-- Present value of the per-unit payout stream `d t a s`, discounted at `β`. -/
def pv (β : ℝ) (d : ℕ → (I → ℝ) → S → ℝ) (a : I → ℝ) (s : S) : ℝ := ∑' t, β ^ t * d t a s

omit [Fintype I] [Fintype S] in
theorem pv_summable {β D : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {d : ℕ → (I → ℝ) → S → ℝ}
    (hd : ∀ t a s, 0 ≤ d t a s ∧ d t a s ≤ D) (a : I → ℝ) (s : S) :
    Summable fun t => β ^ t * d t a s :=
  Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hβ0 t) (hd t a s).1)
    (fun t => mul_le_mul_of_nonneg_left (hd t a s).2 (pow_nonneg hβ0 t))
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right D)

omit [Fintype I] [Fintype S] in
/-- (iii) The present value lies in `[0, D/(1 − β)]`. -/
theorem pv_mem {β D : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {d : ℕ → (I → ℝ) → S → ℝ}
    (hd : ∀ t a s, 0 ≤ d t a s ∧ d t a s ≤ D) (a : I → ℝ) : pv β d a ∈ box (D / (1 - β)) := by
  refine ⟨fun s => tsum_nonneg fun t => mul_nonneg (pow_nonneg hβ0 t) (hd t a s).1, fun s => ?_⟩
  show ∑' t, β ^ t * d t a s ≤ D / (1 - β)
  have hg := summable_geometric_of_lt_one hβ0 hβ1
  calc ∑' t, β ^ t * d t a s ≤ ∑' t, β ^ t * D :=
        Summable.tsum_le_tsum (fun t => mul_le_mul_of_nonneg_left (hd t a s).2 (pow_nonneg hβ0 t))
          (pv_summable hβ0 hβ1 hd a s) (hg.mul_right D)
    _ = D / (1 - β) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, div_eq_inv_mul]

omit [Fintype I] [Fintype S] in
/-- (iii) The present value is continuous in holdings when every date's payout is. -/
theorem pv_continuous {β D : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {d : ℕ → (I → ℝ) → S → ℝ}
    (hd : ∀ t a s, 0 ≤ d t a s ∧ d t a s ≤ D) (hdc : ∀ t s, Continuous fun a => d t a s) :
    Continuous (pv β d) := by
  apply continuous_pi; intro s
  refine continuous_tsum (u := fun t => β ^ t * D) (fun t => continuous_const.mul (hdc t s))
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right D) fun t a => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hβ0 t) (hd t a s).1)]
  exact mul_le_mul_of_nonneg_left (hd t a s).2 (pow_nonneg hβ0 t)

/-- (iii) Infinite-horizon forward-looking formation exists: buyers price the whole discounted per-unit stream. -/
theorem forward_exists_stream {Pl : Plan} {E : Economy I S} {β D : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hD : 0 ≤ D) (hA : Admits Pl E (D / (1 - β))) {d : ℕ → (I → ℝ) → S → ℝ}
    (hd : ∀ t a s, 0 ≤ d t a s ∧ d t a s ≤ D) (hdc : ∀ t s, Continuous fun a => d t a s) :
    ∃ V q a, Forward Pl E (D / (1 - β)) (pv β d) V q a :=
  forward_exists (div_nonneg hD (by linarith)) hA (pv_continuous hβ0 hβ1 hd hdc)
    (fun a _ => pv_mem hβ0 hβ1 hd a)

/-! ### (iv) Uniqueness -/

/-- (iv) Given the continuation value, price and holdings are unique. -/
theorem forward_formation_unique {Pl : Plan} {E : Economy I S} {M : ℝ} {C : (I → ℝ) → S → ℝ}
    {V : S → ℝ} {p q : ℝ} {a b : I → ℝ} (h1 : Forward Pl E M C V p a) (h2 : Forward Pl E M C V q b) :
    p = q ∧ a = b :=
  actual_formation_unique Pl _ h1.formation h2.formation

theorem forward_value_fixed {Pl : Plan} {E : Economy I S} {M : ℝ} {C : (I → ℝ) → S → ℝ}
    {V : S → ℝ} {q : ℝ} {a : I → ℝ} (h : Forward Pl E M C V q a) :
    q = price Pl E M V ∧ a = hold Pl E M V ∧ C (hold Pl E M V) = V := by
  have he := hold_eq ⟨q, a, h.formation⟩
  obtain ⟨hq, ha⟩ := actual_formation_unique Pl _ h.formation he
  exact ⟨hq, ha, ha ▸ h.consistent⟩

/-- (iv) Under a contraction the forward-looking equilibrium is unique. -/
theorem forward_unique {Pl : Plan} {E : Economy I S} {M : ℝ} {C : (I → ℝ) → S → ℝ} {L : ℝ}
    (hL0 : 0 ≤ L) (hL : L < 1)
    (hlip : ∀ V W : S → ℝ, ‖C (hold Pl E M V) - C (hold Pl E M W)‖ ≤ L * ‖V - W‖)
    {V W : S → ℝ} {p q : ℝ} {a b : I → ℝ} (h1 : Forward Pl E M C V p a) (h2 : Forward Pl E M C W q b) :
    V = W ∧ p = q ∧ a = b := by
  obtain ⟨hp, ha, hV⟩ := forward_value_fixed h1
  obtain ⟨hq, hb, hW⟩ := forward_value_fixed h2
  have hVW : V = W := effort_unique (Φ := fun V => C (hold Pl E M V)) hL0 hL hlip hV hW
  subst hVW
  exact ⟨rfl, hp.trans hq.symm, ha.trans hb.symm⟩

/-! ### (v) Pro-rata claims: the continuation value is pinned -/

/-- (v) When the per-unit payout depends on holdings only through their total, the forward-looking equilibrium
exists iff 399's cost-demand condition holds at `c(supply)`, and it is unique. -/
theorem forward_prorata {Pl : Plan} {E : Economy I S} {M : ℝ} {c : ℝ → S → ℝ}
    (hc : c (supply Pl) ∈ box M) :
    ((∃ V q a, Forward Pl E M (fun a => c (∑ i, a i)) V q a) ↔
        supply Pl ≤ aggregate (lift E M (c (supply Pl))) (floorPrice Pl)) ∧
      ∀ {V W : S → ℝ} {p q : ℝ} {a b : I → ℝ},
        Forward Pl E M (fun a => c (∑ i, a i)) V p a → Forward Pl E M (fun a => c (∑ i, a i)) W q b →
        V = W ∧ p = q ∧ a = b := by
  have hpin : ∀ {V q a}, Forward Pl E M (fun a => c (∑ i, a i)) V q a → V = c (supply Pl) := by
    intro V q a h
    rw [← h.consistent]
    show c (∑ i, a i) = c (supply Pl)
    rw [h.formation.clearing]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨V, q, a, h⟩
    have hV := hpin h
    subst hV
    exact (PrimaryCRRAFormation.formation_iff_cost_demand Pl _).mp ⟨q, a, h.formation⟩
  · intro hcd
    obtain ⟨q, a, he⟩ := voluntary_formation_exists Pl _ hcd
    refine ⟨c (supply Pl), q, a, hc, he, ?_⟩
    show c (∑ i, a i) = c (supply Pl)
    rw [he.clearing]
  · intro V W p q a b h1 h2
    have hV := hpin h1
    have hW := hpin h2
    subst hV; subst hW
    obtain ⟨hp, ha⟩ := actual_formation_unique Pl _ h1.formation h2.formation
    exact ⟨rfl, hp, ha⟩

#print axioms ForwardFormation.lift_future
#print axioms ForwardFormation.demand_jcont
#print axioms ForwardFormation.price_cont
#print axioms ForwardFormation.hold_cont
#print axioms ForwardFormation.forward_exists
#print axioms ForwardFormation.pv_mem
#print axioms ForwardFormation.pv_continuous
#print axioms ForwardFormation.forward_exists_stream
#print axioms ForwardFormation.forward_formation_unique
#print axioms ForwardFormation.forward_unique
#print axioms ForwardFormation.forward_prorata

end ForwardFormation

end
