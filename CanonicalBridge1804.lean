/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConstructiveDatedEconomy1803

/-!
# Canonical bridge (Stage 1804)

Status: PARTIAL. The constructive dated economy of Stage 1803
(primitives are rules, state is `K, Kc, x`, every outcome a
defined function) is migrated into the canonical joint tuple:
canonical primitives at date `t`, and a canonical `JointState`
over general goods `G` with the uniform price `1 / card G`.
No outcome is supplied: every canonical coordinate is a Stage
1803 derived function.

Exact result: under sign and nondegeneracy hypotheses the
bridged state is a canonical `DateEquilibrium` if and only if
three named conditions hold, none of which is derived here:
the `s_eq` saving condition, the contestability cap, and
entry cover implying positive capacity (the constructive
active rule also requires capacity, the canonical one does
not). Separately exact: `escAssets = K + Kc` equals the
Option-1 successor base `legacy + retained` iff depreciation
equals retained earnings; sector/active complementary
slackness iff every positive-capacity sector covers entry;
and the canonical successor leg iff, for every holder, the
successor-base gap times the saving-allocation gap vanishes.
The witness satisfies contestability, entry and the successor
leg but fails `s_eq` and the esc/legacy identification, so
the obstructions are real, not vacuous. Counts unchanged
0 / 2 / 10.
-/

namespace CanonicalBridge1804

open CanonicalJointTuple ConstructiveDatedEconomy1803

variable {I G J : Type*} [Fintype I] [Fintype G] [Fintype J]
  [Nonempty I] [Nonempty G]

/-- Canonical primitives at date `t`: the constructive dated
endowment process evaluated at `t`; capacity, alpha and the
investment share are constructive-only rules and drop out. -/
def canonPar (par : DatedPrimitives I J) (t : ℕ) :
    Primitives I J where
  beta := par.beta
  endowment := par.endowment t
  techA := par.techA
  techAc := par.techAc
  delta := par.delta
  deltaC := par.deltaC
  lam := par.lam
  retainedShare := par.retainedShare
  floorRule := par.floorRule
  shock := par.shock
  entryCost := par.entryCost
  sectorTech := par.sectorTech

/-- Canonical joint state built entirely from Stage 1803
derived functions. Hours are one per household (the
constructive labour aggregate is `card I`), goods prices are
uniform, `s` is the aggregate saving share of output, and
`escAssets` is the canonical book stock `K + Kc`, which is
not the Option-1 successor base `legacy + retained`. -/
noncomputable def bridgeState (G : Type*) [Fintype G]
    [Nonempty G] (par : DatedPrimitives I J)
    (t : ℕ) (z : DatedState I) : JointState I G J where
  K := z.K
  Kc := z.Kc
  x := z.x
  s := aggregateSaving par t z / output par t z
  kappaS := saveRate par
  m := nonLabourIncome par t z
  p := fun _ => 1 / (Fintype.card G : ℝ)
  w := wage par t z
  ph := claimPrice par t z
  retained := retained par t z
  floor := par.floorRule
  ballot := z.x
  escAssets := z.K + z.Kc
  escLiabilities := z.K + z.Kc
  sector := sector par z
  active := active par t z
  c := consumption par t z
  hours := fun _ => 1
  Y := output par t z
  invK := invK par t z
  invC := invC par t z
  div := dividend par t z

variable (par : DatedPrimitives I J) (t : ℕ) (z : DatedState I)

/-- The `s_eq` obstruction, in constructive quantities:
surviving capital plus aggregate saving against
patience-weighted shares times surviving capital plus the
profit pool. Not derived from the constructive definitions. -/
def SEqCondition : Prop :=
  (1 - par.delta) * z.K + aggregateSaving par t z
    = (∑ i, par.beta i * z.x i)
      * ((1 - par.delta) * z.K + dividend par t z
        + retained par t z)

/-- Contestability obstruction: shares under the floor cap. -/
def ContestCondition : Prop :=
  ∀ i, z.x i ≤ 1 - par.floorRule

/-- Active-set obstruction: canonical entry cover must imply
the positive capacity the constructive active rule requires. -/
def ActiveCapacityCondition : Prop :=
  ∀ j, par.entryCost j
      ≤ claimPrice par t z * par.sectorTech j →
    0 < par.capacity j

/-- Sector complementary-slackness obstruction: every
positive-capacity sector covers its entry cost. -/
def EntryCoverCondition : Prop :=
  ∀ j, 0 < par.capacity j →
    par.entryCost j ≤ claimPrice par t z * par.sectorTech j

/-- Esc/legacy obstruction: depreciation of the book stock
equals retained earnings. -/
def EscLegacyCondition : Prop :=
  par.delta * z.K + par.deltaC * z.Kc = retained par t z

omit [Fintype J] in
theorem wage_bill :
    wage par t z * Fintype.card I
      = (1 - par.alpha) * output par t z := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [wage, labour, div_mul_cancel₀ _ hcard]

omit [Nonempty I] in
theorem income_eq (i : I) :
    (bridgeState G par t z).m i
        + (bridgeState G par t z).w
          * (bridgeState G par t z).hours i
      = income par t z i := by
  simp [bridgeState, income]

omit [Nonempty I] in
theorem saving_eq (i : I) :
    (bridgeState G par t z).kappaS i
        * ((bridgeState G par t z).m i
          + (bridgeState G par t z).w
            * (bridgeState G par t z).hours i)
      = savingAmount par t z i := by
  rw [income_eq]
  rfl

omit [Nonempty I] in
theorem c_eq (i : I) :
    (bridgeState G par t z).c i
      = (1 - (bridgeState G par t z).kappaS i)
        * ((bridgeState G par t z).m i
          + (bridgeState G par t z).w
            * (bridgeState G par t z).hours i) := by
  rw [income_eq]
  simp [bridgeState, consumption, savingAmount]
  ring

theorem goods_leg (hx : ∑ i, z.x i = 1) :
    (∑ i, (bridgeState G par t z).c i)
        + (bridgeState G par t z).invK
        + (bridgeState G par t z).invC
      = (bridgeState G par t z).Y
        + ∑ i, (canonPar par t).endowment i := by
  have h := goods_accounting par t z hx
  have hsplit := investment_split par t z
  show (∑ i, consumption par t z i) + invK par t z
      + invC par t z
    = output par t z + ∑ i, par.endowment t i
  linarith

omit [Nonempty I] in
theorem issuance_leg (hI : investment par t z ≠ 0) :
    (bridgeState G par t z).ph
        * ((bridgeState G par t z).invK
          + (bridgeState G par t z).invC)
      = ∑ i, (bridgeState G par t z).kappaS i
          * ((bridgeState G par t z).m i
            + (bridgeState G par t z).w
              * (bridgeState G par t z).hours i) := by
  have h := claimPrice_clearing par t z hI
  have hsplit := investment_split par t z
  have hsum : (∑ i, (bridgeState G par t z).kappaS i
        * ((bridgeState G par t z).m i
          + (bridgeState G par t z).w
            * (bridgeState G par t z).hours i))
      = aggregateSaving par t z := by
    simp [aggregateSaving, saving_eq]
  rw [hsum]
  show claimPrice par t z * (invK par t z + invC par t z)
    = aggregateSaving par t z
  rw [hsplit]
  exact h

theorem profit_leg :
    (bridgeState G par t z).div + (bridgeState G par t z).retained
      = (bridgeState G par t z).Y
        - (bridgeState G par t z).w
          * ∑ i, (bridgeState G par t z).hours i := by
  have hw := wage_bill par t z
  have hsum : ∑ i, (bridgeState G par t z).hours i
      = Fintype.card I := by simp [bridgeState]
  rw [hsum]
  show dividend par t z + retained par t z
    = output par t z - wage par t z * Fintype.card I
  rw [hw]
  simp only [dividend, profit]
  ring

theorem retained_leg :
    (bridgeState G par t z).retained
      = (canonPar par t).retainedShare
        * ((bridgeState G par t z).Y
          - (bridgeState G par t z).w
            * ∑ i, (bridgeState G par t z).hours i) := by
  have hw := wage_bill par t z
  have hsum : ∑ i, (bridgeState G par t z).hours i
      = Fintype.card I := by simp [bridgeState]
  rw [hsum]
  show retained par t z
    = par.retainedShare
      * (output par t z - wage par t z * Fintype.card I)
  rw [hw]
  simp only [retained, profit]
  ring

omit [Nonempty I] in
/-- Canonical `s_eq` leg is exactly the named condition. -/
theorem s_eq_iff (hY : output par t z ≠ 0) :
    ((1 - (canonPar par t).delta) * (bridgeState G par t z).K
        + (bridgeState G par t z).s * (bridgeState G par t z).Y
      = (∑ i, (canonPar par t).beta i
          * (bridgeState G par t z).x i)
        * ((1 - (canonPar par t).delta)
            * (bridgeState G par t z).K
          + (bridgeState G par t z).div
          + (bridgeState G par t z).retained))
    ↔ SEqCondition par t z := by
  show ((1 - par.delta) * z.K
        + aggregateSaving par t z / output par t z
          * output par t z
      = (∑ i, par.beta i * z.x i)
        * ((1 - par.delta) * z.K + dividend par t z
          + retained par t z))
    ↔ SEqCondition par t z
  rw [div_mul_cancel₀ _ hY]
  exact Iff.rfl

omit [Nonempty I] in
/-- Canonical esc book stock equals the Option-1 successor
base iff depreciation equals retained earnings. -/
theorem esc_iff :
    (bridgeState G par t z).escAssets
        = legacyValue par z + retained par t z
      ↔ EscLegacyCondition par t z := by
  show z.K + z.Kc
      = ((1 - par.delta) * z.K + (1 - par.deltaC) * z.Kc)
        + retained par t z
    ↔ par.delta * z.K + par.deltaC * z.Kc
        = retained par t z
  constructor <;> intro h <;> linear_combination h

omit [Nonempty I] in
theorem contestability_iff :
    (∀ i, (bridgeState G par t z).x i
        ≤ 1 - (bridgeState G par t z).floor)
      ↔ ContestCondition par z :=
  Iff.rfl

omit [Nonempty I] in
theorem active_eq (j : J) :
    (bridgeState G par t z).active j = true
      ↔ 0 < par.capacity j
        ∧ par.entryCost j
          ≤ claimPrice par t z * par.sectorTech j := by
  simp [bridgeState, active]

omit [Nonempty I] in
/-- Canonical active leg is exactly the capacity condition. -/
theorem active_iff_iff :
    (∀ j, (bridgeState G par t z).active j = true
        ↔ par.entryCost j
          ≤ (bridgeState G par t z).ph * par.sectorTech j)
      ↔ ActiveCapacityCondition par t z := by
  constructor
  · intro h j hE
    exact ((active_eq par t z j).mp ((h j).mpr hE)).1
  · intro h j
    rw [active_eq]
    exact ⟨fun hh => hh.2, fun hE => ⟨h j hE, hE⟩⟩

omit [Nonempty I] in
theorem sector_pos_iff (hK : 0 < z.K)
    (hcapSum : 0 < ∑ j, par.capacity j) (j : J) :
    0 < (bridgeState G par t z).sector j
      ↔ 0 < par.capacity j := by
  show 0 < sector par z j ↔ 0 < par.capacity j
  unfold sector
  split_ifs with hsum0
  · exact absurd hsum0 hcapSum.ne'
  · rw [div_pos_iff_of_pos_right hcapSum,
      mul_pos_iff_of_pos_left hK]

omit [Nonempty I] in
/-- Sector/active complementary slackness is exactly entry
cover on positive-capacity sectors. -/
theorem sector_cs_iff (hK : 0 < z.K)
    (hcapSum : 0 < ∑ j, par.capacity j) :
    (∀ j, 0 < (bridgeState G par t z).sector j
        ↔ (bridgeState G par t z).active j = true)
      ↔ EntryCoverCondition par t z := by
  constructor
  · intro h j hcap
    exact ((active_eq par t z j).mp
      ((h j).mp ((sector_pos_iff par t z hK hcapSum j).mpr
        hcap))).2
  · intro h j
    rw [sector_pos_iff par t z hK hcapSum j, active_eq]
    exact ⟨fun hcap => ⟨hcap, h j hcap⟩, fun hh => hh.1⟩

omit [Nonempty I] in
/-- Stage 1802 aggregate saving of the bridged state is
Stage 1803 aggregate saving. -/
theorem aggregate_eq :
    RestatedCanonicalSemantics1802.aggregateSaving
        (bridgeState G par t z)
      = aggregateSaving par t z := by
  show (∑ i, RestatedCanonicalSemantics1802.savingAmount
        (bridgeState G par t z) i)
      = ∑ i, savingAmount par t z i
  exact Finset.sum_congr rfl fun i _ => saving_eq par t z i

omit [Nonempty I] in
/-- Stage 1802 omega of the bridged state is Stage 1803
omega: composition, not a new definition. -/
theorem omega_eq (i : I) :
    RestatedCanonicalSemantics1802.omega
        (bridgeState G par t z) i
      = ConstructiveDatedEconomy1803.omega par t z i := by
  have hnum : RestatedCanonicalSemantics1802.savingAmount
        (bridgeState G par t z) i
      = savingAmount par t z i := saving_eq par t z i
  have hden := aggregate_eq (G := G) par t z
  show RestatedCanonicalSemantics1802.savingAmount
        (bridgeState G par t z) i
      / RestatedCanonicalSemantics1802.aggregateSaving
        (bridgeState G par t z)
    = ConstructiveDatedEconomy1803.savingAmount par t z i
      / ConstructiveDatedEconomy1803.aggregateSaving par t z
  rw [hnum, hden]

omit [Nonempty I] in
/-- Omega domain explicit: the allocation weights sum to
one only off the zero-saving regime. At zero aggregate
saving omega is the formal ratio `0 / 0` and carries no
allocation meaning; that regime is separate, as is the
zero-saving claim price excluded by `ph_pos` in the
headline. Composition with Stage 1802 `omega_sum`. -/
theorem omega_sum_bridge
    (hS : aggregateSaving par t z ≠ 0) :
    ∑ i, RestatedCanonicalSemantics1802.omega
        (bridgeState G par t z) i = 1 := by
  exact RestatedCanonicalSemantics1802.omega_sum
    (z := bridgeState G par t z)
    (by rw [aggregate_eq]; exact hS)

omit [Fintype J] [Nonempty I] in
/-- Constructive successor shares are the Stage 1802
successor shares on the legacy-plus-retained base. -/
theorem successor_shares_eq :
    (successor par t z).x
      = RestatedCanonicalSemantics1802.successorShares
          (legacyValue par z) (retained par t z) par.lam
          (savingAmount par t z) z.x :=
  rfl

omit [Nonempty I] in
/-- Exact post-issuance identification: two successor bases
give the same shares iff for every holder the base gap times
the saving-allocation gap vanishes. Equality of bases is
sufficient, not necessary (one holder, or shares already at
the allocation weights). -/
theorem postIssuance_eq_iff {V₁ V₂ lam : ℝ} {a x : I → ℝ}
    (h₁ : V₁ + ∑ j, a j ≠ 0) (h₂ : V₂ + ∑ j, a j ≠ 0) :
    postIssuanceShares V₁ lam a x
        = postIssuanceShares V₂ lam a x
      ↔ ∀ i, (V₁ - V₂)
          * ((∑ j, a j) * x i
            - (lam * a i
              + (1 - lam) * (∑ j, a j)
                / (Fintype.card I : ℝ))) = 0 := by
  rw [funext_iff]
  constructor
  · intro h i
    have hi := h i
    simp only [postIssuanceShares] at hi
    rw [div_eq_div_iff h₁ h₂] at hi
    linear_combination hi
  · intro h i
    have hi := h i
    simp only [postIssuanceShares]
    rw [div_eq_div_iff h₁ h₂]
    linear_combination hi

omit [Nonempty I] in
/-- Canonical successor leg between bridged states is exactly
the base-gap/allocation-gap condition, with bases
`legacy + retained` (constructive) and `K + Kc` (canonical
esc book stock). Capital legs hold by construction. -/
theorem successor_iff
    (h₁ : legacyValue par z + retained par t z
        + aggregateSaving par t z ≠ 0)
    (h₂ : z.K + z.Kc + aggregateSaving par t z ≠ 0) :
    SuccessorEquilibrium (canonPar par t)
        (bridgeState G par t z)
        (bridgeState G par (t + 1) (successor par t z))
      ↔ ∀ i, (legacyValue par z + retained par t z
            - (z.K + z.Kc))
          * (aggregateSaving par t z * z.x i
            - (par.lam * savingAmount par t z i
              + (1 - par.lam) * aggregateSaving par t z
                / (Fintype.card I : ℝ))) = 0 := by
  have hsum : ∑ j, savingAmount par t z j
      = aggregateSaving par t z := rfl
  have hx : (bridgeState G par (t + 1) (successor par t z)).x
      = postIssuanceShares
          (legacyValue par z + retained par t z) par.lam
          (savingAmount par t z) z.x := rfl
  have hcanon : postIssuanceShares (bridgeState G par t z).escAssets
        (canonPar par t).lam
        (fun i => (bridgeState G par t z).kappaS i
          * ((bridgeState G par t z).m i
            + (bridgeState G par t z).w
              * (bridgeState G par t z).hours i))
        (bridgeState G par t z).x
      = postIssuanceShares (z.K + z.Kc) par.lam
          (savingAmount par t z) z.x := by
    congr 1
    funext i
    exact saving_eq par t z i
  constructor
  · intro h
    have hxx := h.x_succ
    rw [hx, hcanon] at hxx
    exact (postIssuance_eq_iff (I := I)
      (by rwa [hsum]) (by rwa [hsum])).mp hxx
  · intro h
    refine ⟨rfl, rfl, ?_⟩
    rw [hx, hcanon]
    exact (postIssuance_eq_iff (I := I)
      (by rwa [hsum]) (by rwa [hsum])).mpr h

/-- Headline PARTIAL bridge. Every canonical date leg holds
by construction or by composition with Stage 1803 except
`s_eq`, contestability and the active leg, which are exactly
the three named conditions; esc, sector slackness and the
successor leg have their own exact characterisations. -/
theorem canonical_bridge_PARTIAL
    (hK : 0 < z.K) (hKc : 0 ≤ z.Kc)
    (hx_nonneg : ∀ i, 0 ≤ z.x i) (hx_sum : ∑ i, z.x i = 1)
    (hbeta : ∀ i, 0 ≤ par.beta i)
    (hwage : 0 ≤ wage par t z)
    (hph : 0 < claimPrice par t z)
    (hI : investment par t z ≠ 0)
    (hY : output par t z ≠ 0)
    (hcap_nonneg : ∀ j, 0 ≤ par.capacity j)
    (hcapSum : 0 < ∑ j, par.capacity j)
    (h₁ : legacyValue par z + retained par t z
        + aggregateSaving par t z ≠ 0)
    (h₂ : z.K + z.Kc + aggregateSaving par t z ≠ 0) :
    (DateEquilibrium (canonPar par t) t (bridgeState G par t z)
        ↔ SEqCondition par t z ∧ ContestCondition par z
          ∧ ActiveCapacityCondition par t z)
      ∧ ((bridgeState G par t z).escAssets
            = legacyValue par z + retained par t z
          ↔ EscLegacyCondition par t z)
      ∧ ((∀ j, 0 < (bridgeState G par t z).sector j
            ↔ (bridgeState G par t z).active j = true)
          ↔ EntryCoverCondition par t z)
      ∧ (SuccessorEquilibrium (canonPar par t)
            (bridgeState G par t z)
            (bridgeState G par (t + 1) (successor par t z))
          ↔ ∀ i, (legacyValue par z + retained par t z
                - (z.K + z.Kc))
              * (aggregateSaving par t z * z.x i
                - (par.lam * savingAmount par t z i
                  + (1 - par.lam) * aggregateSaving par t z
                    / (Fintype.card I : ℝ))) = 0)
      ∧ ∀ i, RestatedCanonicalSemantics1802.omega
            (bridgeState G par t z) i
          = ConstructiveDatedEconomy1803.omega par t z i := by
  refine ⟨⟨fun h => ⟨(s_eq_iff par t z hY).mp h.s_eq,
      h.contestability,
      (active_iff_iff par t z).mp h.active_iff⟩,
    fun h => ?_⟩, esc_iff par t z,
    sector_cs_iff par t z hK hcapSum,
    successor_iff par t z h₁ h₂, omega_eq par t z⟩
  obtain ⟨hS, hContest, hActive⟩ := h
  refine
    { K_nonneg := hK.le
      Kc_nonneg := hKc
      x_nonneg := hx_nonneg
      x_sum := hx_sum
      kappa_nonneg := fun i =>
        div_nonneg (hbeta i) (by linarith [hbeta i])
      kappa_foc := fun _ => rfl
      kappa_sum := rfl
      s_eq := (s_eq_iff par t z hY).mpr hS
      m_eq := fun _ => rfl
      c_eq := c_eq par t z
      hours_mem := fun _ => ⟨by show (0 : ℝ) ≤ 1; norm_num,
        by show (1 : ℝ) ≤ 1; exact le_refl 1⟩
      production := rfl
      profit_split := profit_leg par t z
      retained_eq := retained_leg par t z
      goods_clearing := goods_leg par t z hx_sum
      issuance_clearing := issuance_leg par t z hI
      price_pos := fun _ => by
        show (0 : ℝ) < 1 / (Fintype.card G : ℝ)
        positivity
      price_sum := by
        show (∑ _g : G, (1 : ℝ) / (Fintype.card G : ℝ)) = 1
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_one_div_cancel
          (by exact_mod_cast Fintype.card_ne_zero)
      wage_nonneg := hwage
      ph_pos := hph
      ballot_eq := rfl
      floor_eq := rfl
      contestability := hContest
      esc_assets_eq := rfl
      esc_balanced := rfl
      sector_nonneg := fun j => by
        show 0 ≤ sector par z j
        unfold sector
        split_ifs
        · exact le_refl 0
        · exact div_nonneg (mul_nonneg hK.le (hcap_nonneg j))
            hcapSum.le
      sector_sum := sector_sum par z hcapSum.ne'
      active_iff := (active_iff_iff par t z).mpr hActive }

/-- Concrete witness applying the headline: Stage 1803
witness primitives and state, one good. Contestability,
entry cover and the successor leg hold; `s_eq` and the
esc/legacy identification fail, so the bridged witness is
not a canonical date equilibrium, with `s_eq` the sole
date-leg obstruction. -/
theorem witness_concrete :
    (bridgeState (Fin 1) witnessPar 0 ConstructiveDatedEconomy1803.witnessState).s
        = 1 / 4
      ∧ ContestCondition witnessPar ConstructiveDatedEconomy1803.witnessState
      ∧ ActiveCapacityCondition witnessPar 0 ConstructiveDatedEconomy1803.witnessState
      ∧ EntryCoverCondition witnessPar 0 ConstructiveDatedEconomy1803.witnessState
      ∧ ¬ SEqCondition witnessPar 0 ConstructiveDatedEconomy1803.witnessState
      ∧ ¬ EscLegacyCondition witnessPar 0 ConstructiveDatedEconomy1803.witnessState
      ∧ (bridgeState (Fin 1) witnessPar 0
            ConstructiveDatedEconomy1803.witnessState).escAssets = 2
      ∧ legacyValue witnessPar ConstructiveDatedEconomy1803.witnessState
          + retained witnessPar 0 ConstructiveDatedEconomy1803.witnessState = 7 / 4
      ∧ ¬ DateEquilibrium (canonPar witnessPar 0) 0
          (bridgeState (Fin 1) witnessPar 0 ConstructiveDatedEconomy1803.witnessState)
      ∧ SuccessorEquilibrium (canonPar witnessPar 0)
          (bridgeState (Fin 1) witnessPar 0 ConstructiveDatedEconomy1803.witnessState)
          (bridgeState (Fin 1) witnessPar 1
            (successor witnessPar 0 ConstructiveDatedEconomy1803.witnessState)) := by
  have hbridge := canonical_bridge_PARTIAL (G := Fin 1)
    witnessPar 0 ConstructiveDatedEconomy1803.witnessState
    (by norm_num [ConstructiveDatedEconomy1803.witnessState]) (by norm_num [ConstructiveDatedEconomy1803.witnessState])
    (by intro i; fin_cases i; norm_num [ConstructiveDatedEconomy1803.witnessState])
    (by simp [ConstructiveDatedEconomy1803.witnessState])
    (by intro i; fin_cases i; norm_num [witnessPar])
    (by norm_num [wage, labour, output, witnessPar,
      ConstructiveDatedEconomy1803.witnessState])
    (by
      have h := ConstructiveDatedEconomy1803.witness_concrete
      rw [h.2.2.2]; norm_num)
    (by norm_num [investment, aggregateSaving, savingAmount,
      income, nonLabourIncome, wage, labour, dividend,
      retained, profit, output, saveRate, witnessPar,
      ConstructiveDatedEconomy1803.witnessState])
    (by
      have h := ConstructiveDatedEconomy1803.witness_concrete
      rw [h.1]; norm_num)
    (by intro j; fin_cases j; norm_num [witnessPar])
    (by simp [witnessPar])
    (by norm_num [legacyValue, retained, profit, output,
      aggregateSaving, savingAmount, income, nonLabourIncome,
      wage, labour, dividend, saveRate, witnessPar,
      ConstructiveDatedEconomy1803.witnessState])
    (by norm_num [aggregateSaving, savingAmount, income,
      nonLabourIncome, wage, labour, dividend, retained,
      profit, output, saveRate, witnessPar, ConstructiveDatedEconomy1803.witnessState])
  have hContest : ContestCondition witnessPar ConstructiveDatedEconomy1803.witnessState := by
    intro i; fin_cases i; norm_num [witnessPar, ConstructiveDatedEconomy1803.witnessState]
  have hActive : ActiveCapacityCondition witnessPar 0
      ConstructiveDatedEconomy1803.witnessState := by
    intro j _
    fin_cases j
    norm_num [witnessPar]
  have hEntry : EntryCoverCondition witnessPar 0
      ConstructiveDatedEconomy1803.witnessState := by
    intro j _
    fin_cases j
    have h := ConstructiveDatedEconomy1803.witness_concrete
    show (0 : ℝ) ≤ claimPrice witnessPar 0
      ConstructiveDatedEconomy1803.witnessState * 1
    rw [h.2.2.2]
    norm_num
  have hSEq : ¬ SEqCondition witnessPar 0 ConstructiveDatedEconomy1803.witnessState := by
    norm_num [SEqCondition, aggregateSaving, savingAmount,
      income, nonLabourIncome, wage, labour, dividend,
      retained, profit, output, saveRate, witnessPar,
      ConstructiveDatedEconomy1803.witnessState, Fin.sum_univ_one]
  have hEsc : ¬ EscLegacyCondition witnessPar 0
      ConstructiveDatedEconomy1803.witnessState := by
    norm_num [EscLegacyCondition, retained, profit, output,
      witnessPar, ConstructiveDatedEconomy1803.witnessState]
  refine ⟨?_, hContest, hActive, hEntry, hSEq, hEsc, ?_, ?_,
    ?_, ?_⟩
  · show aggregateSaving witnessPar 0 ConstructiveDatedEconomy1803.witnessState
        / output witnessPar 0 ConstructiveDatedEconomy1803.witnessState = 1 / 4
    have h := ConstructiveDatedEconomy1803.witness_concrete
    rw [h.2.2.1, h.1]
    norm_num
  · show ConstructiveDatedEconomy1803.witnessState.K
        + ConstructiveDatedEconomy1803.witnessState.Kc = 2
    norm_num [ConstructiveDatedEconomy1803.witnessState]
  · norm_num [legacyValue, retained, profit, output,
      witnessPar, ConstructiveDatedEconomy1803.witnessState]
  · intro hdate
    exact hSEq ((hbridge.1.mp hdate).1)
  · rw [hbridge.2.2.2.1]
    intro i
    fin_cases i
    norm_num [legacyValue, retained, profit, output,
      aggregateSaving, savingAmount, income, nonLabourIncome,
      wage, labour, dividend, saveRate, witnessPar,
      ConstructiveDatedEconomy1803.witnessState, Fin.sum_univ_one]

/-- Two-holder variant of the witness model, for the
successor obstruction: shares concentrated on holder zero. -/
noncomputable def witnessPar2 : DatedPrimitives (Fin 2) (Fin 1) where
  beta := fun _ => 1 / 2
  endowment := fun _ _ => 0
  techA := 2
  techAc := 1
  delta := 1 / 2
  deltaC := 1 / 2
  lam := 1 / 2
  retainedShare := 1 / 3
  floorRule := 0
  shock := fun _ => 1
  entryCost := fun _ => 0
  sectorTech := fun _ => 1
  capacity := fun _ => 1
  alpha := 3 / 4
  invShareK := 1 / 2

def witnessState2 : DatedState (Fin 2) where
  K := 1
  Kc := 1
  x := fun i => if i = 0 then 1 else 0

/-- NEGATIVE, same constructive model: every obstruction is
real. The witness fails `s_eq`; a positive floor breaks
contestability; zero capacity with covered entry breaks the
canonical active leg; uncovered entry with positive capacity
breaks sector slackness; and with two holders the esc book
stock and the legacy-plus-retained base give different
successor shares. -/
theorem obstructions_NEGATIVE :
    ¬ SEqCondition witnessPar 0 ConstructiveDatedEconomy1803.witnessState
      ∧ ¬ ContestCondition
          { witnessPar with floorRule := 1 / 8 } ConstructiveDatedEconomy1803.witnessState
      ∧ ¬ (∀ j, (bridgeState (Fin 1)
            { witnessPar with capacity := fun _ => 0 }
            0 ConstructiveDatedEconomy1803.witnessState).active j = true
          ↔ ({ witnessPar with capacity := fun _ => 0 }
              ).entryCost j
            ≤ (bridgeState (Fin 1)
                { witnessPar with capacity := fun _ => 0 }
                0 ConstructiveDatedEconomy1803.witnessState).ph
              * ({ witnessPar with capacity := fun _ => 0 }
                  ).sectorTech j)
      ∧ ¬ (∀ j, 0 < (bridgeState (Fin 1)
            { witnessPar with entryCost := fun _ => 1 }
            0 ConstructiveDatedEconomy1803.witnessState).sector j
          ↔ (bridgeState (Fin 1)
              { witnessPar with entryCost := fun _ => 1 }
              0 ConstructiveDatedEconomy1803.witnessState).active j = true)
      ∧ ¬ SuccessorEquilibrium (canonPar witnessPar2 0)
          (bridgeState (Fin 1) witnessPar2 0
            witnessState2)
          (bridgeState (Fin 1) witnessPar2 1
            (successor witnessPar2 0 witnessState2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [SEqCondition, aggregateSaving, savingAmount,
      income, nonLabourIncome, wage, labour, dividend,
      retained, profit, output, saveRate, witnessPar,
      ConstructiveDatedEconomy1803.witnessState, Fin.sum_univ_one]
  · intro h
    have h0 := h 0
    norm_num [ConstructiveDatedEconomy1803.witnessState] at h0
  · intro h
    have h0 := h 0
    have hph : claimPrice
        { witnessPar with capacity := fun _ => 0 } 0
        ConstructiveDatedEconomy1803.witnessState = 1 / 2 := by
      norm_num [claimPrice, investment, aggregateSaving,
        savingAmount, income, nonLabourIncome, wage, labour,
        dividend, retained, profit, output, saveRate,
        witnessPar, ConstructiveDatedEconomy1803.witnessState, Fin.sum_univ_one]
    simp only [bridgeState, active, hph] at h0
    norm_num [witnessPar] at h0
  · intro h
    have h0 := h 0
    have hph : claimPrice
        { witnessPar with entryCost := fun _ => 1 } 0
        ConstructiveDatedEconomy1803.witnessState = 1 / 2 := by
      norm_num [claimPrice, investment, aggregateSaving,
        savingAmount, income, nonLabourIncome, wage, labour,
        dividend, retained, profit, output, saveRate,
        witnessPar, ConstructiveDatedEconomy1803.witnessState, Fin.sum_univ_one]
    simp only [bridgeState, sector, active, hph] at h0
    norm_num [witnessPar, ConstructiveDatedEconomy1803.witnessState] at h0
  · rw [successor_iff (G := Fin 1) witnessPar2 0
      witnessState2
      (by norm_num [legacyValue, retained, profit, output,
        aggregateSaving, savingAmount, income,
        nonLabourIncome, wage, labour, dividend, saveRate,
        witnessPar2, witnessState2, Fin.sum_univ_two])
      (by norm_num [aggregateSaving, savingAmount, income,
        nonLabourIncome, wage, labour, dividend, retained,
        profit, output, saveRate, witnessPar2, witnessState2,
        Fin.sum_univ_two])]
    intro h
    have h0 := h 0
    norm_num [legacyValue, retained, profit, output,
      aggregateSaving, savingAmount, income, nonLabourIncome,
      wage, labour, dividend, saveRate, witnessPar2,
      witnessState2, Fin.sum_univ_two] at h0

end CanonicalBridge1804

#print axioms CanonicalBridge1804.canonical_bridge_PARTIAL
#print axioms CanonicalBridge1804.witness_concrete
#print axioms CanonicalBridge1804.obstructions_NEGATIVE
#print axioms CanonicalBridge1804.postIssuance_eq_iff
