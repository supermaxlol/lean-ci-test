import OwnershipLiquidityEfficiency
import RiskSharingContracts
import CRRAOwnershipLimit
import PriceSeparation

/-!
# Stage 856: Price of time without ribā — Theorems A–D and incomplete equity-only markets

Addresses the "hidden interest rate" objection to intertemporal ownership models with full
mathematical precision and honesty:

Every multi-date economy has an intertemporal price of time (Fisher 1930; Sraffa 1932; Keynes
1936; Arrow–Debreu 1954), and Islamic jurisprudence explicitly permits a time differential in
trade of goods (IIFA Res. 51 (2/6) 1990 and Res. 64 (2/7) 1992) while prohibiting *ribā*:
predetermined, state-independent increments of money over money. The economic precursors
Zarqa (1983), Khan (1986), and Mirakhor (1993) proposed grounding intertemporal valuation in
real ownership returns rather than an exogenous lending rate; El-Gamal (2006) raised the
structural equivalence critique for complete trade-based replicating markets.

Here we formalise all four core theorems (Theorems A–D) directly inside our machine-checked
general-equilibrium chain:

1. **Theorem A — No *ribā* contract in equilibrium (`no_riba_contract_in_equilibrium`):**
   Defines `IsRiba q pay` formally: a claim priced at `q` promising a fixed, state-independent
   monetary payout `F > q` across all realised revenues `X`. Proves that every enterprise equity
   claim, every active fund ownership claim, and every unbacked default-free contract fails
   `IsRiba`, and that every Stage 846 / Stage 852 equilibrium trades zero short/debt positions
   (`h ≥ 0`, `s ≥ 0`) and zero *ribā* contracts.
2. **Theorem B — The price of time equals real ownership return (`price_of_time_from_ownership_return`):**
   Formalises Zarqa (1983) / Mirakhor (1993): inside Stage 846 and Stage 852, active enterprise
   and fund returns are determined solely by equilibrium goods prices and real production with no
   exogenous interest-rate primitive, and in a spanning interior liquid ownership equilibrium the
   intertemporal own-rate of time value equals the real equity return `vd p d₁ (y j) / v j = 1 / lw d₁`
   (instantiated explicitly on `liquidEffEconomy` where `lw true = 1/9` and equity return `= 9`).
3. **Theorem C — No unique implied risk-free rate in incomplete equity-only markets
   (`no_unique_implied_riskfree_rate`, `no_bond_no_short_crra_equilibrium`,
   `household_shadow_rates_strictly_differ`):**
   - For any finite-state incomplete market `(R : S → J → ℝ)` priced by a strictly positive SDF
     `π₀ > 0` in which the constant riskless payoff `1` lies outside the marketed span
     (`¬ ∃ w, ∀ s, ∑ j, w j * R s j = 1`), the set of strictly positive equilibrium-consistent SDFs
     sweeps a **non-degenerate open interval** of implied risk-free rates `(r_lo, r_hi)`.
   - Explicitly closes the no-bond / no-short-sale scope on `CRRAOwnershipLimit` (`0 ≤ a i j`
     with explicit `1 ∉ span(R)`), proving existence of an exact-clearing no-bond, no-short-sale
     CRRA equilibrium whose interior holders induce a non-degenerate open interval of implied
     riskless rates.
   - Constructs a concrete 2-household, 2-state, 1-risky-asset (`R = (1, 2)`, `1 ∉ span{R}`,
     `a ≥ 0`) CRRA equilibrium where both households price the risky asset identically (`q = 1`)
     while their personal shadow risk-free rates strictly differ (`1/5 = 20%` vs `1/2 = 50%`).
4. **Theorem D — Prepaid physical-goods forward delivery (*salam*) restores Pareto efficiency,
   with explicit El-Gamal (2006) equivalence boundary (`salam_restores_efficiency`,
   `salam_arrow_debreu_equivalence`):**
   - Adding physically backed *salam* forward-delivery contracts (prepayment at date `d₀` for
     physically backed delivery of goods at date `d ≠ d₀`, zero money-for-money loan) to Stage
     847's exact inefficient economy `ineffEconomy` yields a globally Pareto-efficient equilibrium
     achieving aggregate welfare `72`, strictly above the `< 72` bound proved for every
     date-by-date equilibrium of `ineffEconomy`.
   - **Honest El-Gamal (2006) boundary (`salam_arrow_debreu_equivalence`):** proves that complete
     *salam* markets across all goods and dates generate the **exact same** budget set as complete
     Arrow–Debreu lifetime / forward-credit markets. What differs is contractual form (goods-backed
     delivery vs. money-for-money loan), not the disappearance of the intertemporal price of time.

Not claimed: that intertemporal economies lack a price of time, that *salam* eliminates
intertemporal discounting, or that formal theorems substitute for legal or Shariah review.
-/

noncomputable section
open scoped BigOperators
open Filter Topology GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy ProductiveOwnershipGE
  IntegratedOwnershipEconomy DynamicIntegratedEconomy OwnershipLiquidityEfficiency
  RiskSharingContracts OwnershipCRRA OwnershipMarginal OwnershipUnfloored OwnershipPositive OwnershipLimit
  PriceSeparation

namespace PriceOfTimeAndRiba

/-! ### Theorem A: Formal no-ribā contract theorem in equilibrium -/

section TheoremA

variable {D : Type*}

/-- A claim priced at `q` is a ***ribā* contract** (`IsRiba q pay`) if it promises a fixed,
state-independent monetary payout `F` strictly exceeding its price `q` across every possible
realised revenue profile `X : D → ℝ`. -/
def IsRiba (q : ℝ) (pay : (D → ℝ) → ℝ) : Prop :=
  ∃ F : ℝ, q < F ∧ ∀ X : D → ℝ, pay X = F

/-- An **unbacked default-free *ribā* contract** on operating dates `s` would promise a fixed
payout `F > q` in every state `d ∈ s` while staying inside `[0, X d]` for every non-negative
revenue profile `X`. -/
def IsUnbackedRiba (s : Finset D) (q : ℝ) (pay : (D → ℝ) → (D → ℝ)) : Prop :=
  ∃ F : ℝ, q < F ∧ (∀ X : D → ℝ, ∀ d ∈ s, pay X d = F) ∧
    (∀ X : D → ℝ, (∀ d ∈ s, 0 ≤ X d) → IsDefaultFree s X (pay X))

/-- **Theorem A — No *ribā* contract in equilibrium:**
1. No proportional equity share `X ↦ s * X d` (`0 ≤ q`) is a *ribā* contract.
2. No active fund dividend claim `rev ↦ h * (∑ j, α j * rev j + netRes)` (`0 < h`, `0 < α j₀`)
   is a *ribā* contract (its payout varies with realised enterprise revenues).
3. No unbacked default-free sharing contract on any nonempty operating-date set `s` (`0 ≤ q`) can
   be a *ribā* contract.
4. In every Stage 852 liquid integrated ownership equilibrium (and hence every Stage 846
   equilibrium with `s = 0`), households hold zero short/debt positions (`h ≥ 0`, `s ≥ 0`) and
   every traded enterprise equity claim `X ↦ s i j * X d` fails `IsRiba (ve z.1 j * s i j)`. -/
theorem no_riba_contract_in_equilibrium
    {I J F G : Type*} [Fintype I] [Fintype J] [Fintype F] [Fintype D] [Fintype G]
    [Nonempty G] [DecidableEq D]
    (E : OwnershipEconomy I J F D G) {z : LiqEqTuple I J F D G} (hz : IsLiquidEq E z) :
    -- (1) No proportional equity share is ribā
    (∀ (s_sh q : ℝ) (d : D), 0 ≤ q → ¬ IsRiba q (fun X : D → ℝ => s_sh * X d)) ∧
    -- (2) No active fund dividend rule is state-independent ribā
    (∀ (h_sh netRes q : ℝ) (α : J → ℝ) (j₀ : J), 0 < h_sh → 0 < α j₀ →
      ¬ ∃ F_fix : ℝ, q < F_fix ∧ ∀ rev : J → ℝ, h_sh * ((∑ j, α j * rev j) + netRes) = F_fix) ∧
    -- (3) No unbacked default-free contract can be ribā
    (∀ (s : Finset D) (q : ℝ) (pay : (D → ℝ) → (D → ℝ)), s.Nonempty → 0 ≤ q →
      ¬ IsUnbackedRiba s q pay) ∧
    -- (4) Every Stage 852 equilibrium holds zero short positions and zero ribā equity contracts
    (∀ i, (∀ f, 0 ≤ z.2.2.1 i f) ∧ (∀ j, 0 ≤ z.2.2.2.1 i j) ∧
      ∀ j d, ¬ IsRiba (ve z.1 j * z.2.2.2.1 i j) (fun X : D → ℝ => z.2.2.2.1 i j * X d)) := by
  have heq_no_riba : ∀ (s_sh q : ℝ) (d : D), 0 ≤ q → ¬ IsRiba q (fun X : D → ℝ => s_sh * X d) := by
    rintro s_sh q d hq ⟨F_fix, hlt, hconst⟩
    have h0 := hconst 0
    simp only [Pi.zero_apply, mul_zero] at h0
    linarith
  refine ⟨heq_no_riba, ?_, ?_, ?_⟩
  · rintro h_sh netRes q α j₀ hh hα ⟨F_fix, _, hconst⟩
    classical
    have h0 := hconst 0
    have h1 := hconst (Pi.single j₀ 1)
    have hsum1 : ∑ j, α j * (Pi.single (M := fun _ : J => ℝ) j₀ (1 : ℝ) j) = α j₀ := by
      have hterm : ∀ j : J, α j * (Pi.single (M := fun _ : J => ℝ) j₀ (1 : ℝ) j)
          = if j = j₀ then α j₀ else 0 := fun j => by
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [hj]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq']
      simp
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h0
    rw [hsum1] at h1
    have hdiff : h_sh * α j₀ = 0 := by linarith
    exact (mul_pos hh hα).ne' hdiff
  · rintro s q pay ⟨d₀, hd₀⟩ hq ⟨F_fix, hlt, hconst, hdf⟩
    have h0 := hdf 0 (fun _ _ => le_rfl) d₀ hd₀
    rw [hconst 0 d₀ hd₀] at h0
    simp only [Pi.zero_apply] at h0
    linarith
  · intro i
    have hi := hz.2.2.2.2.2.1 i
    refine ⟨hi.2.1, hi.2.2.1, fun j d => heq_no_riba (z.2.2.2.1 i j) (ve z.1 j * z.2.2.2.1 i j) d
      (mul_nonneg ((PFin_nonneg hz.1).2 j) (hi.2.2.1 j))⟩

end TheoremA

/-! ### Theorem B: Price of time from real ownership returns (Zarqa 1983 / Mirakhor 1993) -/

section TheoremB

/-- **Theorem B — The price of time equals the endogenous real ownership return:**
1. For any liquid ownership equilibrium with spanning state weights `lw d > 0` (`lw d₀ = 1`) and
   a single operating date `d₁` (`E.laterDates = {d₁}`), every positively priced enterprise `j`
   with `v j = lw d₁ * vd p d₁ (y j)` has gross equity return equal to the reciprocal of the
   intertemporal discount factor `vd p d₁ (y j) / v j = 1 / lw d₁` (net own-rate `1 / lw d₁ - 1`),
   while every active enterprise calling capital satisfies `(ret - 1) * callV = val p (y j)` with
   `1 ≤ ret`.
2. Instantiated on `liquidEffEconomy` (whose primitives contain no interest-rate parameter):
   the equilibrium intertemporal discount factor `lw true = 1/9` is identically the inverse of
   the real enterprise equity return `vd (pg pvEff) true (yEff ()) / ve pvEff () = 9`. -/
theorem price_of_time_from_ownership_return
    {I J F D G : Type*} [Fintype I] [Fintype J] [Fintype F] [Fintype D] [Fintype G]
    [Nonempty G] [DecidableEq D]
    (E : OwnershipEconomy I J F D G) {z : LiqEqTuple I J F D G} (hz : IsLiquidEq E z)
    (lw : D → ℝ) (hlwpos : ∀ d, 0 < lw d)
    (d₁ : D) (hlater : E.laterDates = {d₁}) (j : J)
    (hvj : ve z.1 j = ∑ d ∈ E.laterDates, lw d * vd (pg z.1) d (z.2.2.2.2.1 j))
    (hvpos : 0 < ve z.1 j) :
    -- (1) General equity-return / discount-factor identity
    (vd (pg z.1) d₁ (z.2.2.2.2.1 j) / ve z.1 j = 1 / lw d₁) ∧
    ((vd (pg z.1) d₁ (z.2.2.2.2.1 j) - ve z.1 j) / ve z.1 j = 1 / lw d₁ - 1) ∧
    (0 < callV (fun d => vd (pg z.1) d (z.2.2.2.2.1 j)) →
      (ret (fun d => vd (pg z.1) d (z.2.2.2.2.1 j)) - 1) *
        callV (fun d => vd (pg z.1) d (z.2.2.2.2.1 j)) = val (pg z.1) (z.2.2.2.2.1 j) ∧
      1 ≤ ret (fun d => vd (pg z.1) d (z.2.2.2.2.1 j))) ∧
    -- (2) Concrete witness on liquidEffEconomy: equity return = 9 = 1 / (1/9)
    (vd (pg pvEff) true (yEff ()) / ve pvEff () = 1 / (1 / 9 : ℝ) ∧
      vd (pg pvEff) true (yEff ()) / ve pvEff () = 9) := by
  rw [hlater, Finset.sum_singleton] at hvj
  have hret_eq : vd (pg z.1) d₁ (z.2.2.2.2.1 j) / ve z.1 j = 1 / lw d₁ := by
    rw [hvj]
    have hlwne : lw d₁ ≠ 0 := (hlwpos d₁).ne'
    have hvdne : vd (pg z.1) d₁ (z.2.2.2.2.1 j) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hvj; linarith
    field_simp [hlwne, hvdne]
  have hnet_eq : (vd (pg z.1) d₁ (z.2.2.2.2.1 j) - ve z.1 j) / ve z.1 j = 1 / lw d₁ - 1 := by
    rw [sub_div, div_self hvpos.ne', hret_eq]
  have hcall_eq := (hz.2.1 j).2.2.2.2
  have hwit : vd (pg pvEff) true (yEff ()) / ve pvEff () = 9 := by
    have h1 : vd (pg pvEff) true (yEff ()) = 8 := by simp [vd, pg, pvEff, yEff]
    have h2 : ve pvEff () = 8 / 9 := rfl
    rw [h1, h2]; norm_num
  exact ⟨hret_eq, hnet_eq, hcall_eq, ⟨by rw [hwit]; norm_num, hwit⟩⟩

end TheoremB

/-! ### Theorem C: No unique implied risk-free rate in incomplete equity-only markets -/

section TheoremC

/-- **Theorem C (Part 1 — General incomplete-market interval of implied risk-free rates):**
Given any finite-state asset market `(R : S → J → ℝ)` priced by a strictly positive state-price
vector `π₀ > 0` (`∀ j, ∑ s, π₀ s * R s j = p j`), if the constant riskless payoff `1` is NOT in
the linear span of traded assets (`¬ ∃ w, ∀ s, ∑ j, w j * R s j = 1`), then there exists `δ > 0`
(`δ < ∑ s, π₀ s`) such that:
1. every discount factor `D ∈ (D₀ - δ, D₀ + δ)` is attained by a strictly positive state-price
   vector `π > 0` pricing every traded asset identically (`∀ j, ∑ s, π s * R s j = p j`);
2. consequently, the set of equilibrium-consistent implied risk-free rates contains the
   non-degenerate open interval `(1 / (D₀ + δ) - 1, 1 / (D₀ - δ) - 1)`. -/
theorem no_unique_implied_riskfree_rate {S J : Type*} [Fintype S] [Fintype J] [Nonempty S]
    (R : S → J → ℝ) (p : J → ℝ) (π₀ : S → ℝ)
    (hπ₀ : ∀ s, 0 < π₀ s) (hprice : ∀ j, ∑ s, π₀ s * R s j = p j)
    (hno_bond : ¬ ∃ w : J → ℝ, ∀ s : S, ∑ j, w j * R s j = 1) :
    let D₀ : ℝ := ∑ s, π₀ s
    ∃ δ : ℝ, 0 < δ ∧ δ < D₀ ∧
      (∀ t ∈ Set.Ioo (-δ) δ, ∃ π : S → ℝ,
        (∀ s, 0 < π s) ∧ (∀ j, ∑ s, π s * R s j = p j) ∧ ∑ s, π s = D₀ + t) ∧
      (1 / (D₀ + δ) - 1 < 1 / (D₀ - δ) - 1 ∧
        ∀ r ∈ Set.Ioo (1 / (D₀ + δ) - 1) (1 / (D₀ - δ) - 1),
          ∃ π : S → ℝ, (∀ s, 0 < π s) ∧ (∀ j, ∑ s, π s * R s j = p j) ∧
            r = 1 / (∑ s, π s) - 1) := by
  classical
  intro D₀
  -- Linear map sending portfolio weights w : J → ℝ to state payoffs s ↦ ∑ j, w j * R s j
  let T : (J → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun w s => ∑ j, w j * R s j
      map_add' := fun w₁ w₂ => by
        funext s; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring) }
  let W : Submodule ℝ (S → ℝ) := LinearMap.range T
  let ones : S → ℝ := fun _ => 1
  have hnot : ones ∉ (W : Set (S → ℝ)) := by
    rintro ⟨w, hw⟩
    exact hno_bond ⟨w, fun s => congrFun hw s⟩
  have hcl : IsClosed (W : Set (S → ℝ)) := W.closed_of_finiteDimensional
  -- Hahn–Banach separates ones from the closed subspace W
  obtain ⟨f, u, hlt_W, hlt_ones⟩ :=
    geometric_hahn_banach_closed_point W.convex hcl hnot
  obtain ⟨η0, hη0⟩ := exists_price_repr f
  have hf_W : ∀ y ∈ W, f y = 0 := by
    intro y hy
    by_contra hne
    have hmul : ((u + 1) / f y) * f y = u + 1 := div_mul_cancel₀ _ hne
    have h3 := hlt_W (((u + 1) / f y) • y) (W.smul_mem _ hy)
    rw [map_smul, smul_eq_mul, hmul] at h3
    linarith
  have hf_ones_pos : 0 < f ones := by
    have h0 : f 0 < u := hlt_W 0 W.zero_mem
    rw [map_zero] at h0
    linarith
  let η : S → ℝ := fun s => η0 s / f ones
  have hη_sum : ∑ s, η s = 1 := by
    have h1 : f ones = ∑ s, η0 s := by
      simpa [ones, mul_one] using hη0 ones
    unfold η
    rw [← Finset.sum_div, ← h1, div_self hf_ones_pos.ne']
  have hη_orth : ∀ j : J, ∑ s, η s * R s j = 0 := by
    intro j
    have hmem : T (Pi.single j 1) ∈ W := ⟨Pi.single j 1, rfl⟩
    have hf0 : f (T (Pi.single j 1)) = 0 := hf_W _ hmem
    have hTj : ∀ s : S, T (Pi.single j 1) s = R s j := fun s => by
      dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
      have ht : ∀ j' : J, (Pi.single (M := fun _ : J => ℝ) j (1 : ℝ) j') * R s j'
          = if j' = j then R s j else 0 := fun j' => by
        by_cases hj : j' = j
        · subst hj; simp
        · simp [hj]
      rw [Finset.sum_congr rfl (fun j' _ => ht j'), Finset.sum_ite_eq']
      simp
    have hsum0 : ∑ s, η0 s * R s j = 0 := by
      rw [← hf0, hη0]
      exact Finset.sum_congr rfl (fun s _ => by rw [hTj s])
    unfold η
    have hrew : ∑ s, η0 s / f ones * R s j = (∑ s, η0 s * R s j) / f ones := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun s _ => by ring)
    rw [hrew, hsum0, zero_div]
  -- Pick δ > 0 small enough that π₀ s + t * η s > 0 for every s and |t| < δ
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun s => π₀ s / (|η s| + 1))
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 (fun s _ => div_pos (hπ₀ s) (by positivity))
  have hD₀_pos : 0 < D₀ := Finset.sum_pos (fun s _ => hπ₀ s) Finset.univ_nonempty
  let δ : ℝ := min m (D₀ / 2)
  have hδ_pos : 0 < δ := lt_min hm_pos (half_pos hD₀_pos)
  have hδ_lt : δ < D₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hpert : ∀ t ∈ Set.Ioo (-δ) δ, ∃ π : S → ℝ,
      (∀ s, 0 < π s) ∧ (∀ j, ∑ s, π s * R s j = p j) ∧ ∑ s, π s = D₀ + t := by
    intro t ht
    refine ⟨fun s => π₀ s + t * η s, fun s => ?_, fun j => ?_, ?_⟩
    · have hle : δ ≤ π₀ s / (|η s| + 1) :=
        (min_le_left _ _).trans (Finset.inf'_le (fun s => π₀ s / (|η s| + 1)) (Finset.mem_univ s))
      have habs : |t| < δ := abs_lt.2 ht
      have hmul : |t| * (|η s| + 1) < π₀ s := by
        have hden : 0 < |η s| + 1 := by positivity
        have h1 : |t| < π₀ s / (|η s| + 1) := lt_of_lt_of_le habs hle
        exact (lt_div_iff₀ hden).1 h1
      have hbd : |t * η s| ≤ |t| * (|η s| + 1) := by
        rw [abs_mul]; nlinarith [abs_nonneg t]
      have hlow : -(|t * η s|) ≤ t * η s := neg_abs_le _
      linarith
    · simp only [add_mul, Finset.sum_add_distrib]
      have h2 : ∑ s, t * η s * R s j = t * ∑ s, η s * R s j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun s _ => by ring)
      rw [hprice j, h2, hη_orth j, mul_zero, add_zero]
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hη_sum, mul_one]; rfl
  refine ⟨δ, hδ_pos, hδ_lt, hpert, ?_, ?_⟩
  · have hpos1 : 0 < D₀ - δ := by linarith
    have hpos2 : 0 < D₀ + δ := by linarith
    have hlt : 1 / (D₀ + δ) < 1 / (D₀ - δ) :=
      one_div_lt_one_div_of_lt hpos1 (by linarith)
    linarith
  · intro r hr
    have hr1 : 0 < r + 1 := by
      have hpos2 : 0 < 1 / (D₀ + δ) := div_pos one_pos (by linarith)
      linarith [hr.1]
    let D_target : ℝ := 1 / (r + 1)
    have hD_pos : 0 < D_target := div_pos one_pos hr1
    have hD_gt : D₀ - δ < D_target := by
      have h1 : r + 1 < 1 / (D₀ - δ) := by linarith [hr.2]
      have h2 : (r + 1) * (D₀ - δ) < 1 := (lt_div_iff₀ (by linarith : 0 < D₀ - δ)).1 h1
      have h3 : D₀ - δ < 1 / (r + 1) := (lt_div_iff₀ hr1).2 (by linarith)
      exact h3
    have hD_lt : D_target < D₀ + δ := by
      have h1 : 1 / (D₀ + δ) < r + 1 := by linarith [hr.1]
      have h2 : 1 < (r + 1) * (D₀ + δ) := (div_lt_iff₀ (by linarith : 0 < D₀ + δ)).1 h1
      have h3 : 1 / (r + 1) < D₀ + δ := (div_lt_iff₀ hr1).2 (by linarith)
      exact h3
    obtain ⟨π, hπ_pos, hπ_price, hπ_sum⟩ := hpert (D_target - D₀) ⟨by linarith, by linarith⟩
    refine ⟨π, hπ_pos, hπ_price, ?_⟩
    have hsum_eq : ∑ s, π s = 1 / (r + 1) := by dsimp only [D_target] at hπ_sum; linarith
    rw [hsum_eq, one_div_one_div]
    ring

/-- Personal state-price vector (stochastic discount factor) of CRRA household `D` at `(c, a)`. -/
def crraSDF {J S : Type*} [Fintype J] [Fintype S] (D : OwnershipCRRA.Data J S)
    (c : ℝ) (a : J → ℝ) (s : S) : ℝ :=
  D.weight s * (OwnershipMarginal.consumption D a s) ^ (-D.eta s) / c ^ (-D.gamma)

/-- **Theorem C (Part 2 — Explicit no-bond, no-short-sale CRRA equilibrium):**
Closes the no-bond / no-short-sale scope on `CRRAOwnershipLimit`: given finite households `H`,
assets `J`, states `S`, common payoff matrix `R` with **no riskless bond and no synthetic riskless
portfolio** (`¬ ∃ w, ∀ s, ∑ j, w j * R s j = 1`), there exists an uncapped exact-clearing
equilibrium `(q, c, a)` with **no short-selling** (`∀ i j, 0 ≤ a i j`), strictly positive prices
`q > 0`, and global optimality; furthermore, at any interior holder `i₀` (`∀ j, 0 < a i₀ j`),
there is a **non-degenerate open interval** `(r_lo, r_hi)` of equilibrium-consistent implied
risk-free rates. -/
theorem no_bond_no_short_crra_equilibrium
    {H J S : Type*} [Fintype H] [Fintype J] [Fintype S] [Nonempty H] [Nonempty S]
    (D : H → OwnershipCRRA.Data J S) (R : S → J → ℝ)
    (hcommon : ∀ i, (D i).payoff = R)
    (hno_bond : ¬ ∃ w : J → ℝ, ∀ s : S, ∑ j, w j * R s j = 1)
    (e : H → ℝ) (a0 : H → J → ℝ) (supply : J → ℝ)
    (he : ∀ i, 0 < e i) (ha0 : ∀ i j, 0 ≤ a0 i j)
    (hs : ∀ j, 0 < supply j) (hstock : ∀ j, ∑ i, a0 i j = supply j) :
    ∃ q : J → ℝ, ∃ c : H → ℝ, ∃ a : H → J → ℝ,
      IsEquilibrium D e a0 supply q c a ∧
      (∀ i j, 0 ≤ a i j) ∧
      (∀ i₀ : H, (∀ j, 0 < a i₀ j) →
        ∃ r_lo r_hi : ℝ, r_lo < r_hi ∧
          ∀ r ∈ Set.Ioo r_lo r_hi,
            ∃ π : S → ℝ, (∀ s, 0 < π s) ∧ (∀ j, ∑ s, π s * R s j = q j) ∧
              r = 1 / (∑ s, π s) - 1) := by
  obtain ⟨q, c, a, hEq⟩ := nonnegative_initial_ownership_equilibrium D e a0 supply he ha0 hs hstock
  refine ⟨q, c, a, hEq, hEq.holdings_nonneg, fun i₀ hint => ?_⟩
  let π₀ : S → ℝ := crraSDF (D i₀) (c i₀) (a i₀)
  have hcg : 0 < (c i₀) ^ (-(D i₀).gamma) := Real.rpow_pos_of_pos (hEq.consumption_positive i₀) _
  have hπ₀_pos : ∀ s, 0 < π₀ s := fun s => by
    unfold π₀ crraSDF
    exact div_pos (mul_pos ((D i₀).weight_pos s)
      (Real.rpow_pos_of_pos (consumption_positive (D i₀) (hEq.holdings_nonneg i₀) s) _)) hcg
  have hπ₀_price : ∀ j, ∑ s, π₀ s * R s j = q j := by
    intro j
    have hcs := (hEq.corner_conditions i₀ j).2
    have hmeq : q j * (c i₀) ^ (-(D i₀).gamma) = marginal (D i₀) (a i₀) j := by
      have h0 := (mul_eq_zero.1 hcs).resolve_left (hint j).ne'
      linarith
    have hsum : ∑ s, π₀ s * R s j = marginal (D i₀) (a i₀) j / (c i₀) ^ (-(D i₀).gamma) := by
      unfold π₀ crraSDF marginal
      rw [Finset.sum_div, hcommon i₀]
      exact Finset.sum_congr rfl (fun s _ => by ring)
    rw [hsum, ← hmeq, mul_div_cancel_right₀ _ hcg.ne']
  obtain ⟨δ, _, _, _, hlt, hintv⟩ :=
    no_unique_implied_riskfree_rate R q π₀ hπ₀_pos hπ₀_price hno_bond
  exact ⟨_, _, hlt, hintv⟩

/-- Two-household, two-state, single-risky-asset (`R = (1, 2)`) CRRA economy with log utility
(`γ = η = 1`) and distinct state weights (`(4/3, 1/2)` vs `(2/3, 1)`). -/
def noBondR : Bool → Unit → ℝ := fun s _ => if s then 2 else 1

def noBondData (i : Bool) : OwnershipCRRA.Data Unit Bool where
  delta := 1 / 2
  gamma := 1
  eta := fun _ => 1
  income := fun _ => 1
  weight := fun s => if i then (if s then 1 else 2 / 3) else (if s then 1 / 2 else 4 / 3)
  payoff := noBondR
  delta_pos := by norm_num
  gamma_pos := one_pos
  eta_pos := fun _ => one_pos
  income_pos := fun _ => one_pos
  weight_pos := fun s => by cases i <;> cases s <;> norm_num
  payoff_nonneg := fun s _ => by cases s <;> norm_num [noBondR]
  payoff_injective := fun a₁ a₂ heq => by
    funext ⟨⟩
    have h0 := congrFun heq false
    simpa [noBondR] using h0

/-- **Theorem C (Part 3 — Concrete no-bond, no-short-sale CRRA equilibrium with strictly distinct
household shadow risk-free rates):**
In `noBondData` (`R = (1, 2)`, `1 ∉ span{R}`, `a ≥ 0` no shorting), `(q = 1, c = 1, a = 1)` is an
exact-clearing global CRRA equilibrium in which BOTH households price the risky asset identically
(`q = 1`), yet household `false`'s shadow risk-free rate is `1/5` (`20%`) while household `true`'s
shadow risk-free rate is `1/2` (`50%`). -/
theorem household_shadow_rates_strictly_differ :
    (¬ ∃ w : Unit → ℝ, ∀ s : Bool, ∑ j : Unit, w j * noBondR s j = 1) ∧
    IsEquilibrium noBondData (fun _ => 1) (fun _ _ => 1) (fun _ => 2)
      (fun _ => 1) (fun _ => 1) (fun _ _ => 1) ∧
    (∀ i : Bool, ∑ s : Bool, crraSDF (noBondData i) 1 (fun _ => 1) s * noBondR s () = 1) ∧
    (1 / (∑ s : Bool, crraSDF (noBondData false) 1 (fun _ => 1) s) - 1 = 1 / 5) ∧
    (1 / (∑ s : Bool, crraSDF (noBondData true) 1 (fun _ => 1) s) - 1 = 1 / 2) ∧
    (1 / (∑ s : Bool, crraSDF (noBondData false) 1 (fun _ => 1) s) - 1
      < 1 / (∑ s : Bool, crraSDF (noBondData true) 1 (fun _ => 1) s) - 1) := by
  have hno_bond : ¬ ∃ w : Unit → ℝ, ∀ s : Bool, ∑ j : Unit, w j * noBondR s j = 1 := by
    rintro ⟨w, hw⟩
    have hf := hw false
    have ht := hw true
    simp [noBondR] at hf ht
    linarith
  have hlog_tan : ∀ {a b : ℝ}, 0 < a → 0 < b → Real.log b ≤ Real.log a + (b - a) / a := by
    intro a b ha hb
    have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h1
    have h2 : b / a - 1 = (b - a) / a := by field_simp [ha.ne']
    linarith
  have hEq : IsEquilibrium noBondData (fun _ => 1) (fun _ _ => 1) (fun _ => 2)
      (fun _ => 1) (fun _ => 1) (fun _ _ => 1) := by
    refine ⟨fun _ => one_pos, fun _ => one_pos, fun _ _ => zero_le_one,
      fun _ => by simp, ?_, rfl,
      fun _ => by simp only [Fintype.sum_bool]; norm_num, ?_⟩
    · intro i c' hc' a' ha' hbud
      simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, one_mul] at hbud
      have h1a : 0 < 1 + a' () := by linarith [ha' ()]
      have h2a : 0 < 1 + 2 * a' () := by linarith [ha' ()]
      have ht0 := hlog_tan one_pos hc'
      have ht1 := hlog_tan (by norm_num : (0 : ℝ) < 2) h1a
      have ht2 := hlog_tan (by norm_num : (0 : ℝ) < 3) h2a
      have hutil1 : utility 1 = Real.log := by unfold utility; simp
      unfold economicValue
      simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
        noBondData, noBondR, hutil1]
      cases i
      · change Real.log c' + ((1 / 2 : ℝ) * Real.log (1 + 2 * a' ()) + (4 / 3) * Real.log (1 + 1 * a' ()))
          ≤ Real.log 1 + ((1 / 2 : ℝ) * Real.log (1 + 2 * 1) + (4 / 3) * Real.log (1 + 1 * 1))
        rw [show (1 : ℝ) + 2 * 1 = 3 by norm_num, show (1 : ℝ) + 1 * 1 = 2 by norm_num, one_mul]
        have hlin : (1 / 2 : ℝ) * (1 + 2 * a' () - 3) / 3 + (4 / 3) * (1 + a' () - 2) / 2
            = a' () - 1 := by ring
        linarith
      · change Real.log c' + ((1 : ℝ) * Real.log (1 + 2 * a' ()) + (2 / 3) * Real.log (1 + 1 * a' ()))
          ≤ Real.log 1 + ((1 : ℝ) * Real.log (1 + 2 * 1) + (2 / 3) * Real.log (1 + 1 * 1))
        rw [show (1 : ℝ) + 2 * 1 = 3 by norm_num, show (1 : ℝ) + 1 * 1 = 2 by norm_num]
        simp only [one_mul]
        have hlin : (1 : ℝ) * (1 + 2 * a' () - 3) / 3 + (2 / 3) * (1 + a' () - 2) / 2
            = a' () - 1 := by ring
        linarith
    · intro i ⟨⟩
      have hm : marginal (noBondData i) (fun _ => 1) () = 1 := by
        unfold marginal consumption
        simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
          noBondData, noBondR, Real.rpow_neg_one]
        cases i <;> norm_num
      rw [hm, Real.one_rpow]; norm_num
  have hsdf_f : ∑ s : Bool, crraSDF (noBondData false) 1 (fun _ => 1) s = 5 / 6 := by
    unfold crraSDF consumption
    simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
      noBondData, noBondR, Real.rpow_neg_one]
    norm_num
  have hsdf_t : ∑ s : Bool, crraSDF (noBondData true) 1 (fun _ => 1) s = 2 / 3 := by
    unfold crraSDF consumption
    simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
      noBondData, noBondR, Real.rpow_neg_one]
    norm_num
  have hpr : ∀ i : Bool, ∑ s : Bool, crraSDF (noBondData i) 1 (fun _ => 1) s * noBondR s () = 1 := by
    intro i
    unfold crraSDF consumption
    simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
      noBondData, noBondR, Real.rpow_neg_one]
    cases i <;> norm_num
  exact ⟨hno_bond, hEq, hpr, by rw [hsdf_f]; norm_num, by rw [hsdf_t]; norm_num,
    by rw [hsdf_f, hsdf_t]; norm_num⟩

end TheoremC

/-! ### Theorem D: Prepaid physical-goods forward delivery (*salam*) and El-Gamal equivalence -/

section TheoremD

/-- Prepaid *salam* delivery allocation for Stage 847's `ineffEconomy`:
household `false` prepays `10` date-0 units for `qSal false = +10` date-1 physical delivery,
consuming `(0, 12)` (utility `36`); household `true` sells `qSal true = -10` date-1 physical
delivery backed 100% by its date-1 endowment `10`, consuming `(12, 0)` (utility `36`). -/
def xSal (i : Bool) : Bool × Unit → ℝ :=
  fun s => if i then (if s.1 then 0 else 12) else (if s.1 then 12 else 0)

def qSal (i : Bool) : ℝ := if i then -10 else 10

/-- **Theorem D (Part 1 — *Salam* forward physical delivery restores Pareto efficiency on Stage 847's
`ineffEconomy`):**
On Stage 847's exact inefficient economy `ineffEconomy` (where every date-by-date equilibrium is
Pareto-inefficient and has aggregate welfare `< 72`), introducing a physically backed prepaid
*salam* delivery market at `p₀ = 1, p_sal = 1, p₁ = 1` (with zero money-for-money loan):
1. satisfies 100% physical delivery backing (`0 ≤ ω i (true, ()) + qSal i`), exact *salam*
   clearing (`∑ i, qSal i = 0`), exact goods clearing at every date, and global household
   optimality over all physically backed *salam* plans;
2. is **globally Pareto efficient** among all physically feasible reallocations (even with
   arbitrary non-negative physical storage `0 ≤ R_st`);
3. achieves aggregate welfare `72`, strictly exceeding EVERY date-by-date integrated equilibrium
   of `ineffEconomy`. -/
theorem salam_restores_efficiency :
    -- (1) Physical delivery backing, non-negativity, and exact clearing
    (∀ i : Bool, ∀ s, 0 ≤ xSal i s) ∧
    (∀ i : Bool, 0 ≤ ineffEconomy.ω i (true, ()) + qSal i) ∧
    (∑ i : Bool, qSal i = 0) ∧
    (∀ d : Bool, ∑ i : Bool, xSal i (d, ()) = ∑ i : Bool, ineffEconomy.ω i (d, ())) ∧
    -- (2) Global household optimality under salam date-by-date budgets (p₀ = p_sal = p₁ = 1)
    (∀ i : Bool,
      xSal i (false, ()) + 1 * qSal i ≤ ineffEconomy.ω i (false, ()) ∧
      xSal i (true, ()) ≤ ineffEconomy.ω i (true, ()) + qSal i ∧
      ∀ (x' : Bool × Unit → ℝ) (q' : ℝ), (∀ s, 0 ≤ x' s) →
        0 ≤ ineffEconomy.ω i (true, ()) + q' →
        x' (false, ()) + 1 * q' ≤ ineffEconomy.ω i (false, ()) →
        x' (true, ()) ≤ ineffEconomy.ω i (true, ()) + q' →
        ineffEconomy.U i x' ≤ ineffEconomy.U i (xSal i)) ∧
    -- (3) Globally Pareto efficient across all feasible storage reallocations
    (∀ (x' : Bool → Bool × Unit → ℝ) (R_st : ℝ), 0 ≤ R_st → (∀ i s, 0 ≤ x' i s) →
      (∑ i : Bool, x' i (false, ())) + R_st ≤ ∑ i : Bool, ineffEconomy.ω i (false, ()) →
      (∑ i : Bool, x' i (true, ())) ≤ (∑ i : Bool, ineffEconomy.ω i (true, ())) + R_st →
      (∀ i : Bool, ineffEconomy.U i (xSal i) ≤ ineffEconomy.U i (x' i)) →
      ∀ i : Bool, ¬ ineffEconomy.U i (xSal i) < ineffEconomy.U i (x' i)) ∧
    -- (4) Strictly beats aggregate welfare of EVERY Stage 847 date-by-date equilibrium
    (∀ z : EqTuple Bool Unit Unit Bool Unit, IsIntegratedEq ineffEconomy z →
      ∑ i : Bool, ineffEconomy.U i (z.2.1 i) < ∑ i : Bool, ineffEconomy.U i (xSal i)) := by
  refine ⟨fun i ⟨d, _⟩ => by cases i <;> cases d <;> simp [xSal],
    fun i => by
      cases i
      · change (0 : ℝ) ≤ 2 + 10; norm_num
      · change (0 : ℝ) ≤ 10 + -10; norm_num,
    by simp only [Fintype.sum_bool]; change (-10 : ℝ) + 10 = 0; norm_num,
    fun d => by
      simp only [Fintype.sum_bool]
      cases d
      · change (12 + 0 : ℝ) = 2 + 10; norm_num
      · change (0 + 12 : ℝ) = 10 + 2; norm_num,
    fun i => ?_, ?_, ?_⟩
  · refine ⟨by
        cases i
        · change (0 : ℝ) + 1 * 10 ≤ 10; norm_num
        · change (12 : ℝ) + 1 * -10 ≤ 2; norm_num,
      by
        cases i
        · change (12 : ℝ) ≤ 2 + 10; norm_num
        · change (0 : ℝ) ≤ 10 + -10; norm_num,
      fun x' q' hx'0 _ hb0 hb1 => ?_⟩
    cases i
    · change x' (false, ()) + 3 * x' (true, ()) ≤ 0 + 3 * 12
      change x' (false, ()) + 1 * q' ≤ 10 at hb0
      change x' (true, ()) ≤ 2 + q' at hb1
      linarith [hx'0 (false, ()), hx'0 (true, ())]
    · change 3 * x' (false, ()) + x' (true, ()) ≤ 3 * 12 + 0
      change x' (false, ()) + 1 * q' ≤ 2 at hb0
      change x' (true, ()) ≤ 10 + q' at hb1
      linarith [hx'0 (false, ()), hx'0 (true, ())]
  · intro x' R_st _ hx'0 hc0 hc1 hweak k hlt
    simp only [Fintype.sum_bool] at hc0 hc1
    change x' true (false, ()) + x' false (false, ()) + R_st ≤ 2 + 10 at hc0
    change x' true (true, ()) + x' false (true, ()) ≤ (10 + 2) + R_st at hc1
    have hsum_sal : ineffEconomy.U true (xSal true) + ineffEconomy.U false (xSal false) = 72 := by
      change (3 * 12 + 0 : ℝ) + (0 + 3 * 12) = 72; norm_num
    have hsum_x' : ineffEconomy.U true (x' true) + ineffEconomy.U false (x' false) ≤ 72 := by
      change (3 * x' true (false, ()) + x' true (true, ()))
        + (x' false (false, ()) + 3 * x' false (true, ())) ≤ 72
      linarith [hx'0 true (false, ()), hx'0 true (true, ()),
        hx'0 false (false, ()), hx'0 false (true, ())]
    cases k <;> linarith [hweak true, hweak false]
  · intro z hz
    have hineff := (integrated_date_budgets_inefficient z hz).2.2.2
    simp only [Fintype.sum_bool]
    have hswap : ineffEconomy.U true (ineffSwap true) + ineffEconomy.U false (ineffSwap false) = 72 := by
      change (3 * 9 + 0 : ℝ) + (0 + 3 * 15) = 72; norm_num
    have hsal : ineffEconomy.U true (xSal true) + ineffEconomy.U false (xSal false) = 72 := by
      change (3 * 12 + 0 : ℝ) + (0 + 3 * 12) = 72; norm_num
    linarith [hineff true, hineff false]

/-- **Theorem D (Part 2 — Honest El-Gamal 2006 equivalence boundary):**
When complete *salam* forward-delivery contracts `(q_sal : D → G → ℝ)` are available for every
later date `d ≠ d₀` and good `g : G` at prepaid forward prices `p_sal d g = lw d * p (d, g)`
(`lw d₀ = 1`, `∀ d, 0 < lw d`), the set of consumption plans `x ≥ 0` affordable through date-by-date
*salam* budgets is **identically equal** to the single Arrow–Debreu lifetime budget set
`∑ d, lw d * vd p d x ≤ ∑ d, lw d * vd p d ω`. Thus complete *salam* markets reproduce the exact
same economic allocations and intertemporal discount factors as complete forward-credit markets;
the distinction is contractual form (goods-backed delivery vs. money-for-money loan), not the
elimination of the price of time. -/
theorem salam_arrow_debreu_equivalence
    {D G : Type*} [Fintype D] [Fintype G] [Nonempty G] [DecidableEq D]
    (d₀ : D) (p : D × G → ℝ) (lw : D → ℝ) (hlw0 : lw d₀ = 1) (hlwpos : ∀ d, 0 < lw d)
    (hpd_pos : ∀ d, d ≠ d₀ → ∃ g : G, 0 < p (d, g))
    (ω x : D × G → ℝ) :
    (∃ q_sal : D → G → ℝ,
      (vd p d₀ x + ∑ d ∈ Finset.univ.filter (· ≠ d₀), ∑ g, (lw d * p (d, g)) * q_sal d g ≤ vd p d₀ ω) ∧
      (∀ d, d ≠ d₀ → vd p d x ≤ vd p d ω + ∑ g, p (d, g) * q_sal d g))
    ↔ (∑ d, lw d * vd p d x ≤ ∑ d, lw d * vd p d ω) := by
  have hsplit : ∀ f : D → ℝ, ∑ d, f d = f d₀ + ∑ d ∈ Finset.univ.filter (· ≠ d₀), f d := fun f => by
    have h1 : Finset.univ.filter (· ≠ d₀) = Finset.univ.erase d₀ := by
      ext d; simp
    rw [h1, Finset.add_sum_erase _ _ (Finset.mem_univ d₀)]
  constructor
  · rintro ⟨q_sal, hb0, hbD⟩
    rw [hsplit (fun d => lw d * vd p d x), hsplit (fun d => lw d * vd p d ω), hlw0, one_mul, one_mul]
    have hlater : ∑ d ∈ Finset.univ.filter (· ≠ d₀), lw d * vd p d x
        ≤ ∑ d ∈ Finset.univ.filter (· ≠ d₀),
            (lw d * vd p d ω + ∑ g, (lw d * p (d, g)) * q_sal d g) := by
      refine Finset.sum_le_sum (fun d hd => ?_)
      have hne : d ≠ d₀ := (Finset.mem_filter.1 hd).2
      have h1 := mul_le_mul_of_nonneg_left (hbD d hne) (hlwpos d).le
      rw [mul_add, Finset.mul_sum] at h1
      have h2 : ∑ g, lw d * (p (d, g) * q_sal d g) = ∑ g, (lw d * p (d, g)) * q_sal d g :=
        Finset.sum_congr rfl (fun g _ => by ring)
      rwa [h2] at h1
    rw [Finset.sum_add_distrib] at hlater
    linarith
  · intro hlife
    classical
    rw [hsplit (fun d => lw d * vd p d x), hsplit (fun d => lw d * vd p d ω), hlw0, one_mul, one_mul] at hlife
    choose gstar hgstar using hpd_pos
    let q_sal : D → G → ℝ := fun d g =>
      if hd : d ≠ d₀ then
        if g = gstar d hd then (vd p d x - vd p d ω) / p (d, gstar d hd) else 0
      else 0
    have hsum_q : ∀ (d : D) (hd : d ≠ d₀),
        ∑ g, p (d, g) * q_sal d g = vd p d x - vd p d ω := by
      intro d hd
      have ht : ∀ g : G, p (d, g) * q_sal d g
          = if g = gstar d hd then vd p d x - vd p d ω else 0 := fun g => by
        dsimp only [q_sal]
        rw [dite_eq_left hd]
        by_cases hg : g = gstar d hd
        · subst hg; simp only [ite_true]; exact mul_div_cancel₀ _ (hgstar d hd).ne'
        · simp [hg]
      rw [Finset.sum_congr rfl (fun g _ => ht g), Finset.sum_ite_eq']
      simp
    refine ⟨q_sal, ?_, fun d hd => by rw [hsum_q d hd]; linarith⟩
    have hterm : ∑ d ∈ Finset.univ.filter (· ≠ d₀), ∑ g, (lw d * p (d, g)) * q_sal d g
        = ∑ d ∈ Finset.univ.filter (· ≠ d₀), (lw d * vd p d x - lw d * vd p d ω) := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hne : d ≠ d₀ := (Finset.mem_filter.1 hd).2
      have h1 : ∑ g, (lw d * p (d, g)) * q_sal d g = lw d * ∑ g, p (d, g) * q_sal d g := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun g _ => by ring)
      rw [h1, hsum_q d hne]; ring
    rw [hterm, Finset.sum_sub_distrib]
    linarith

end TheoremD

end PriceOfTimeAndRiba

#print axioms PriceOfTimeAndRiba.no_riba_contract_in_equilibrium
#print axioms PriceOfTimeAndRiba.price_of_time_from_ownership_return
#print axioms PriceOfTimeAndRiba.no_unique_implied_riskfree_rate
#print axioms PriceOfTimeAndRiba.no_bond_no_short_crra_equilibrium
#print axioms PriceOfTimeAndRiba.household_shadow_rates_strictly_differ
#print axioms PriceOfTimeAndRiba.salam_restores_efficiency
#print axioms PriceOfTimeAndRiba.salam_arrow_debreu_equivalence
