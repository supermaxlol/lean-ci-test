/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import VoluntaryComputeRiskPool
import ComputeParticipationAccessGovernance
import ZeroCapitalExit
import LeviesAndInheritance
import AccessFinance

/-!
# Access, participation and protection (Stage 1355)

Milestone 8 asks who is inside the protective arrangements, on
what terms, and who pays. Stage 1198 made pool membership
voluntary (participation is a premium bound; the floor is
funded exactly when premiums plus reserve cover every state's
shortfall; at a pooled premium the low-risk type exits). Stage
1233 made the boundary a governance object (a decisive
coalition can exclude a holder even at egalitarian weights).
Stage 1260 showed zero is absorbing without a grant and one
grant date floors every share. Stage 1261 showed a levy floors
shares, its revenue is the grant pool, and levy and grant are
one affine family.

The closure-map gap is that minimum participation was supplied
as a floor rather than derived. Here it is derived: with a
protection cost, a uniform premium, and external funding
(levy revenue, reserve, or grant pool), funding holds exactly
when the participant count reaches `(cost - external) /
premium`. Two-type adverse selection then gives the exact
minimum external funding `b - a` for expected payouts `a < b`
and the exact minimum levy rate `(b - a) / V` on claims value
`V`. Below those thresholds the NEGATIVEs are sharp.

**Results.**

* `funded_iff_threshold`, `below_threshold_not_funded_NEGATIVE`,
  `threshold_antitone_external`, `threshold_mono_cost`,
  `external_cover_zero_participation`,
  `integer_participation_threshold`: at positive premium,
  funding holds if and only if the participant count reaches
  `(cost - external) / premium`; below it protection is not
  funded; external funding lowers the threshold, cost raises
  it, zero participation suffices exactly when external funding
  covers the cost, and the integer minimum is pinned between
  the threshold and the next integer above it.
* `voluntary_antitone_premium`,
  `funded_mono_external_and_participants`,
  `premium_above_all_values_NEGATIVE`: lowering the premium
  never loses a voluntary participant; more participants or
  external funding never loses funding; a premium above every
  value empties the pool.
* `two_type_feasible_iff_min_external`,
  `no_uniform_premium_below_gap_NEGATIVE`,
  `minimum_external_attained`: for expected payouts `a < b`, a
  uniform premium both types accept and that funds `a + b`
  exists if and only if external funding is at least the
  derived minimum `b - a`, attained at premium `a` with
  funding equality.
* `levy_rate_funds_gap_iff`, `levy_exists_iff_gap_le_value`,
  `levy_cap_insufficient_NEGATIVE`: a levy on claims value `V`
  closes the gap exactly at rates reaching the derived minimum
  `(b - a) / V`; some rate in `[0, 1]` closes it if and only
  if `b - a ≤ V`; above that, every capped rate falls short.
* `adverse_selection_unravels_NEGATIVE`: Stage 1198 cited —
  at the pooled premium the low-risk type exits, the high-risk
  type stays, risk-rated premiums restore both — and sharpened:
  after exit, premiums the low type would accept leave the
  remaining member unfunded when external funding is below
  `(b - a) / 2`.
* `participation_premium_bound_cited`,
  `pool_floor_statewise_cited`,
  `protection_without_funding_NEGATIVE`: Stage 1198 cited.
  Full-insurance participation is exactly the premium bound,
  fair-premium participation holds for concave utility, the
  floor is funded statewise exactly when premiums plus reserve
  cover every state's shortfall, and an underfunded
  positive-mass state carries positive insolvent mass.
* `grant_floor_access`, `zero_without_grant_NEGATIVE`,
  `levy_floor_and_revenue`, `levy_vs_grant_equivalence_cited`:
  Stages 1260/1261 cited. A grant date floors every share and
  its holdings; without it zero stays zero; the levy floors
  shares at `τ / card I` with revenue exactly the grant pool
  and signed incidence; levy and grant coincide exactly at
  `τ = (1 - lam) * γi / (1 + γi)`, so external funding must
  not be double counted.
* `fractional_and_pooled_access`,
  `access_boundary_control_cited`: Stages 1085/1233 cited.
  Wealth below a whole-unit price buys zero whole units but a
  positive fractional holding; pooled shares sum to one; and
  a decisive coalition can exclude a holder from attester and
  subscriber sets at egalitarian weights. Thresholds operate
  inside a boundary governance can move.
* `access_participation_protection_package` (headline): on
  `Fin 2`, premium `a`, external funding `τ * V` at or above
  `b - a`, levy rate `τ`, and a grant regime give full
  voluntary participation, funding, count at the derived
  threshold, rate at the derived minimum, levy and grant
  share floors, and risk-rated participation (Stage 1198).
  No participation floor is supplied.
* `witness_access_participation_protection`: non-vacuity at
  `a = 1`, `b = 3`, `V = 8`, `τ = 1 / 4`, `γi = 1 / 4`,
  `lam = 0`, every headline hypothesis discharged numerically.

Draft Stage 1306 (buffer starvation) is context in prose only:
a holder whose liquid buffer is below a participation or exit
cost cannot take up an arrangement whose value exceeds its
premium, so the willingness values below should be read as
values net of liquidity where that channel binds. It is not
imported and nothing below depends on it.

**Supplied:** the protection cost, the uniform premium rule,
each member's willingness value (expected payout in the
two-type case, certainty-equivalent value in the cited
full-insurance leg), the external funding instrument and its
rate (`τ`, `γi`, `lam`, reserve), aggregate claims value `V`,
income and shortfall processes, the law `μ`, identity
assignment and the access regime with its quota. **Derived:**
the minimum participation threshold and its comparative
statics, the minimum external funding `b - a`, the minimum
levy rate `(b - a) / V`, the sharp NEGATIVEs below those
thresholds, and the joined package. The floor levels
themselves (`τ / card I`, the grant equal-part floor) are
derived in Stages 1260 and 1261 and cited here.

**Built on.** Stage 1198 (`VoluntaryComputeRiskPool`:
`Participates`, `Pool`, `participation_iff_premium_bound`,
`pool_funds_floor_iff`, `voluntary_pool_excludes_worst_risks`),
Stage 1233 (`ComputeParticipationAccessGovernance`:
`AccessRegime`, `applyAccess`, `access_control_is_control`),
Stage 1260 (`ZeroCapitalExit`: `holdings`,
`grant_exit_shares`, `zero_absorbing_no_grant`,
`zero_exit_witness`), Stage 1261 (`LeviesAndInheritance`:
`levyStep`, `levyRevenue`, `grantPerCapita`,
`levyStep_simplex_floor`, `levy_funds_grant`,
`levy_vs_grant_equivalence`), Stage 1085 (`AccessFinance`:
`whole_unit_excludes`, `fractional_access`, `pooled_access`).
Transitive names in cited statements:
`ConstrainedShares.stepK`/`pathK`, `VotedOwnership.Simplex`/
`issue`, `StochasticComputeSolvency.insolventMass`,
`VotingPower.Decisive`. Cited statements are used as proved.

**Status: PARTIAL.** The threshold accounting is exact for a
uniform premium, a stated protection cost, and external
funding treated as a single aggregate; the two-type case is
risk-neutral with expected payouts as values. Not included:
heterogeneous premiums or screening menus beyond the
risk-rated comparison, concave-utility participation beyond
the cited Stage 1198 legs, dynamics of entry and exit as
values and costs move, liquidity constraints on paying the
premium (draft Stage 1306), endogenous formation of the cost,
the premium rule, or the levy rate, and any join to a
canonical economy state. The access boundary remains governed
from outside the threshold theorems.

**Not claimed.** That any particular premium, levy rate, grant
rule, quota, or floor is right; that voluntary pooling forms
in equilibrium; that adverse selection is solved rather than
priced; that a positive floor share is a whole-unit holding;
that protection can be promised statewise on expected funding;
or any number about a real economy.
-/

namespace AccessParticipationAndProtection

open scoped BigOperators

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype S]

/-- A protection scheme over a finite member set: a uniform
premium, external funding (levy revenue, reserve, or grant
pool, treated as one aggregate), the total protection cost to
be funded, each member's willingness value for the protection,
and the participant set. The premium rule, the cost, the values
and the external instrument are supplied primitives; whether
the participant set is large enough is derived below. Each
field on its own line with its own type. -/
structure Scheme (ι : Type*) where
  premium : ℝ
  external : ℝ
  cost : ℝ
  value : ι → ℝ
  participants : Finset ι

#print axioms AccessParticipationAndProtection.Scheme

/-- Voluntary participation: every participant's willingness
value is at least the uniform premium. Membership is a
constraint to be satisfied, not an assumption; in the two-type
case the value is the expected payout, in the cited
full-insurance leg it is the certainty-equivalent value of the
floor. -/
def Voluntary (sch : Scheme ι) : Prop :=
  ∀ i ∈ sch.participants, sch.premium ≤ sch.value i

#print axioms AccessParticipationAndProtection.Voluntary

/-- Funding: participant premiums plus external funding cover
the protection cost. This is the aggregate accounting identity
behind every threshold below; the statewise form, where the
cost is a shortfall in each state, is Stage 1198's
`pool_funds_floor_iff`, cited in `pool_floor_statewise_cited`. -/
def Funded (sch : Scheme ι) : Prop :=
  sch.cost ≤ (sch.participants.card : ℝ) * sch.premium
    + sch.external

#print axioms AccessParticipationAndProtection.Funded

/-- The derived minimum participation threshold: the
participant count at which uniform premiums plus external
funding exactly cover the cost. It is a function of the three
primitives `cost`, `external`, `premium` only; no floor is
supplied. `funded_iff_threshold` is the statement that this
number is the exact minimum. -/
noncomputable def participationThreshold (cost external
    premium : ℝ) : ℝ :=
  (cost - external) / premium

#print axioms AccessParticipationAndProtection.participationThreshold

/-- The derived minimum external funding for full voluntary
participation of two types with expected payouts `a < b` at a
uniform premium: the gap `b - a`. Derived in
`two_type_feasible_iff_min_external`; the definition only names
the number. -/
def minExternal (a b : ℝ) : ℝ :=
  b - a

#print axioms AccessParticipationAndProtection.minExternal

/-- The derived minimum levy rate raising the minimum external
funding on aggregate claims value `V`: `(b - a) / V`. The rate
actually charged remains supplied (Stage 1261); this is the
least rate at which a stated protection promise is funded. -/
noncomputable def minLevyRate (a b V : ℝ) : ℝ :=
  (b - a) / V

#print axioms AccessParticipationAndProtection.minLevyRate

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
/-- **Minimum participation, derived.** At positive premium, a
scheme is funded if and only if its participant count reaches
the threshold `(cost - external) / premium`. The threshold is
therefore the exact minimum participation count (as a real
number; `integer_participation_threshold` is the integer form),
computed from cost, external funding and premium. Nothing
about participation is supplied beyond those primitives. -/
theorem funded_iff_threshold (sch : Scheme ι)
    (hp : 0 < sch.premium) :
    (Funded sch ↔ participationThreshold sch.cost sch.external
      sch.premium ≤ (sch.participants.card : ℝ)) := by
  constructor
  · intro hfund
    unfold participationThreshold
    rw [div_le_iff₀ hp]
    unfold Funded at hfund
    linarith
  · intro hthresh
    unfold Funded
    unfold participationThreshold at hthresh
    rw [div_le_iff₀ hp] at hthresh
    linarith

#print axioms AccessParticipationAndProtection.funded_iff_threshold

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
/-- **NEGATIVE: below the derived threshold, protection is not
funded.** A participant count strictly below
`(cost - external) / premium` cannot fund the cost at that
premium and external funding, however the participants are
chosen. With no participants at all, funding requires external
funding alone to cover the cost: protection without
participation is exactly external funding of the whole cost. -/
theorem below_threshold_not_funded_NEGATIVE (sch : Scheme ι)
    (hp : 0 < sch.premium) :
    ((sch.participants.card : ℝ)
        < participationThreshold sch.cost sch.external
          sch.premium → ¬ Funded sch) ∧
    (sch.participants = ∅ → sch.external < sch.cost →
      ¬ Funded sch) := by
  refine ⟨fun hlt hfund => ?_, fun hempty hext hfund => ?_⟩
  · have hle := (funded_iff_threshold sch hp).mp hfund
    linarith
  · unfold Funded at hfund
    rw [hempty] at hfund
    simp at hfund
    linarith

#print axioms AccessParticipationAndProtection.below_threshold_not_funded_NEGATIVE

/-- **External funding lowers the participation threshold.**
Raising external funding from `E1` to `E2` weakly lowers the
minimum participant count at any positive premium: levy
revenue, reserve or grant pool substitutes for participants
one-for-one in the accounting, at rate `1 / premium` per unit.
Which instrument supplies the external funding, and at what
incidence, is the Stage 1260/1261 question cited below; the
substitution rate is derived here. -/
theorem threshold_antitone_external (cost premium E1 E2 : ℝ)
    (hp : 0 < premium) (hE : E1 ≤ E2) :
    participationThreshold cost E2 premium
      ≤ participationThreshold cost E1 premium := by
  unfold participationThreshold
  rw [div_le_iff₀ hp, div_mul_cancel₀ _ hp.ne']
  linarith

#print axioms AccessParticipationAndProtection.threshold_antitone_external

/-- **A larger protection promise needs more participants.**
Raising the cost from `C1` to `C2` weakly raises the minimum
participant count at fixed external funding and positive
premium. A higher floor `F` in the cited statewise leg raises
the shortfall cost in exactly this way; the participation
consequence is derived here. -/
theorem threshold_mono_cost (C1 C2 external premium : ℝ)
    (hp : 0 < premium) (hC : C1 ≤ C2) :
    participationThreshold C1 external premium
      ≤ participationThreshold C2 external premium := by
  unfold participationThreshold
  rw [div_le_iff₀ hp, div_mul_cancel₀ _ hp.ne']
  linarith

#print axioms AccessParticipationAndProtection.threshold_mono_cost

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
/-- **Zero participation suffices exactly when external funding
covers the cost.** The derived threshold is nonpositive if and
only if `cost ≤ external`, and in that case the empty
participant set is funded. This is the boundary of the
participation problem: below it participants are necessary
(`below_threshold_not_funded_NEGATIVE`), at or above it the
promise is a pure transfer funded from outside the pool. -/
theorem external_cover_zero_participation (cost external
    premium : ℝ) (value : ι → ℝ) (hp : 0 < premium) :
    ((cost ≤ external) ↔
      participationThreshold cost external premium ≤ 0) ∧
    (cost ≤ external →
      Funded ⟨premium, external, cost, value, ∅⟩) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · unfold participationThreshold
    rw [div_le_iff₀ hp]
    simp
    linarith
  · unfold participationThreshold at h
    rw [div_le_iff₀ hp] at h
    simp at h
    linarith
  · unfold Funded
    simp
    linarith

#print axioms AccessParticipationAndProtection.external_cover_zero_participation

/-- **The integer minimum participation count.** Some integer
count strictly above the derived threshold funds the cost, and
every integer count that funds the cost reaches the threshold.
Together with `funded_iff_threshold` this pins the minimum
number of participants between the threshold and the next
integer above it, with no rounding convention supplied. -/
theorem integer_participation_threshold (cost external
    premium : ℝ) (hp : 0 < premium) :
    (∃ n : ℕ, participationThreshold cost external premium
        < (n : ℝ) ∧ cost ≤ (n : ℝ) * premium + external) ∧
    (∀ m : ℕ, cost ≤ (m : ℝ) * premium + external →
      participationThreshold cost external premium ≤ (m : ℝ)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    (participationThreshold cost external premium)
  refine ⟨⟨n, hn, ?_⟩, fun m hm => ?_⟩
  · unfold participationThreshold at hn
    rw [div_lt_iff₀ hp] at hn
    linarith
  · unfold participationThreshold
    rw [div_le_iff₀ hp]
    linarith

#print axioms AccessParticipationAndProtection.integer_participation_threshold

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
/-- **Lowering the premium never loses a voluntary
participant.** If every participant's value covers the current
premium, it covers any lower premium. The tension of the
stage is the converse direction: a premium low enough for the
low-value type may be too low to fund, which is the
two-type NEGATIVE below. -/
theorem voluntary_antitone_premium (sch : Scheme ι) (p' : ℝ)
    (hp' : p' ≤ sch.premium) (hvol : Voluntary sch) :
    ∀ i ∈ sch.participants, p' ≤ sch.value i := by
  intro i hi
  unfold Voluntary at hvol
  exact le_trans hp' (hvol i hi)

#print axioms AccessParticipationAndProtection.voluntary_antitone_premium

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
/-- **More participants or more external funding never loses
funding.** If a participant set `A` funds the cost at premium
`p` with external funding `E`, any superset `B` funds it at the
same premium with any external funding `E' ≥ E`, at
nonnegative premium. Funding is monotone in both margins;
voluntariness is not, since new participants must also value
the protection at the premium. -/
theorem funded_mono_external_and_participants (A B : Finset ι)
    (cost premium E E' : ℝ) (hsub : A ⊆ B) (hp : 0 ≤ premium)
    (hE : E ≤ E')
    (hfund : cost ≤ (A.card : ℝ) * premium + E) :
    cost ≤ (B.card : ℝ) * premium + E' := by
  have hcard : (A.card : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hmul := mul_le_mul_of_nonneg_right hcard hp
  linarith

#print axioms AccessParticipationAndProtection.funded_mono_external_and_participants

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
/-- **NEGATIVE: a premium above every value empties the
pool.** If the uniform premium strictly exceeds every member's
willingness value, the voluntary participant set is empty, and
protection is then funded only if external funding covers the
whole cost. Pricing protection above what anyone values it at
is not a participation scheme; it is an unfunded promise or a
pure transfer. -/
theorem premium_above_all_values_NEGATIVE (sch : Scheme ι)
    (habove : ∀ i : ι, sch.value i < sch.premium)
    (hvol : Voluntary sch) (hext : sch.external < sch.cost) :
    sch.participants = ∅ ∧ ¬ Funded sch := by
  unfold Voluntary at hvol
  have hempty : sch.participants = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have hle := hvol i hi
    have hlt := habove i
    linarith
  refine ⟨hempty, fun hfund => ?_⟩
  unfold Funded at hfund
  rw [hempty] at hfund
  simp at hfund
  linarith

#print axioms AccessParticipationAndProtection.premium_above_all_values_NEGATIVE

/-- **Minimum external funding for full participation,
derived.** Two types with expected payouts `a < b` and total
expected cost `a + b`: a nonnegative uniform premium that both
types voluntarily accept (`p ≤ a` and `p ≤ b`) and that funds
the cost with external funding `E` exists if and only if
`E ≥ b - a`. The gap `b - a` is the exact price of pooling
the two types voluntarily at one premium; it is computed from
the two values, not supplied as a floor. -/
theorem two_type_feasible_iff_min_external (a b E : ℝ)
    (ha : 0 ≤ a) (hab : a < b) :
    ((∃ p : ℝ, 0 ≤ p ∧ p ≤ a ∧ p ≤ b ∧ a + b ≤ 2 * p + E) ↔
      minExternal a b ≤ E) := by
  constructor
  · rintro ⟨p, -, hpa, -, hfund⟩
    unfold minExternal
    linarith
  · intro hE
    unfold minExternal at hE
    exact ⟨a, ha, le_refl a, hab.le, by linarith⟩

#print axioms AccessParticipationAndProtection.two_type_feasible_iff_min_external

/-- **NEGATIVE: below the derived gap, no uniform premium
works.** If external funding is strictly below `b - a`, every
uniform premium either exceeds the low type's value, so the
low type does not voluntarily participate, or fails to fund
total expected cost `a + b` — in fact the two failures cover
all premiums, since a voluntary premium `p ≤ a` gives
`2 * p + E < a + b`. Full-participation pooling at one premium
is impossible below the gap, not merely unchosen. -/
theorem no_uniform_premium_below_gap_NEGATIVE (a b E : ℝ)
    (_hab : a < b) (hE : E < minExternal a b) :
    ∀ p : ℝ, ¬ (p ≤ a ∧ a + b ≤ 2 * p + E) := by
  intro p h
  unfold minExternal at hE
  linarith [h.1, h.2]

#print axioms AccessParticipationAndProtection.no_uniform_premium_below_gap_NEGATIVE

/-- **The minimum external funding is attained, with
equality.** At premium `a` and external funding exactly
`b - a`, both types voluntarily accept, funding holds with
equality `a + b = 2 * a + (b - a)`, and no smaller external
funding admits any feasible uniform premium. The derived
minimum is a boundary that can be sat on, not an infimum
approached from above. -/
theorem minimum_external_attained (a b : ℝ) (ha : 0 ≤ a)
    (hab : a < b) :
    0 ≤ a ∧ a ≤ a ∧ a ≤ b ∧ a + b = 2 * a + minExternal a b ∧
    (∀ E : ℝ,
      (∃ p : ℝ, 0 ≤ p ∧ p ≤ a ∧ p ≤ b ∧ a + b ≤ 2 * p + E) →
      minExternal a b ≤ E) := by
  refine ⟨ha, le_refl a, hab.le, (by unfold minExternal; ring),
    fun E hE => ?_⟩
  exact (two_type_feasible_iff_min_external a b E ha hab).mp hE

#print axioms AccessParticipationAndProtection.minimum_external_attained

/-- **The minimum levy rate, derived.** A levy at rate `τ` on
aggregate claims value `V > 0` raises external funding
`τ * V` (Stage 1261 `levyRevenue`). It covers the minimum
external funding `b - a` if and only if `τ` reaches the
derived minimum rate `(b - a) / V`. The charged rate remains
supplied; the least rate funding a stated promise is a
theorem. -/
theorem levy_rate_funds_gap_iff (a b V τ : ℝ) (hV : 0 < V) :
    (minLevyRate a b V ≤ τ ↔ minExternal a b ≤ τ * V) := by
  unfold minLevyRate minExternal
  rw [div_le_iff₀ hV]

#print axioms AccessParticipationAndProtection.levy_rate_funds_gap_iff

/-- **A levy can close the gap exactly when the gap fits in
the claims value.** Some rate `τ` in `[0, 1]` raises at least
the minimum external funding on claims value `V` if and only
if `b - a ≤ V`, and the minimum rate `(b - a) / V` is then
such a rate. Protection promises whose pooling gap exceeds
the entire claims value cannot be levy-funded at any admissible
rate; they need reserve, grant issuance, risk-rated premiums,
or a smaller promise. -/
theorem levy_exists_iff_gap_le_value (a b V : ℝ) (hab : a < b)
    (hV : 0 < V) :
    ((∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ minExternal a b ≤ τ * V) ↔
      minExternal a b ≤ V) := by
  constructor
  · rintro ⟨τ, -, hτ1, hgap⟩
    have hτV : τ * V ≤ V := by
      have h := mul_le_mul_of_nonneg_right hτ1 hV.le
      simpa using h
    linarith
  · intro hgap
    unfold minExternal at hgap
    refine ⟨minLevyRate a b V, ?_, ?_, ?_⟩
    · unfold minLevyRate
      exact div_nonneg (by linarith) hV.le
    · unfold minLevyRate
      rw [div_le_iff₀ hV]
      linarith
    · unfold minLevyRate minExternal
      exact le_of_eq (div_mul_cancel₀ _ hV.ne').symm

#print axioms AccessParticipationAndProtection.levy_exists_iff_gap_le_value

/-- **NEGATIVE: a capped levy cannot close an oversized
gap.** If the pooling gap `b - a` exceeds aggregate claims
value `V`, every levy rate `τ ≤ 1` raises strictly less than
the minimum external funding. Full levy of the entire claims
value still leaves full voluntary participation underfunded;
the shortfall is structural, not a matter of rate choice. -/
theorem levy_cap_insufficient_NEGATIVE (a b V τ : ℝ)
    (_hab : a < b) (hV : 0 < V) (hgap : V < minExternal a b)
    (hτ : τ ≤ 1) :
    τ * V < minExternal a b ∧ ¬ minExternal a b ≤ τ * V := by
  have hτV : τ * V ≤ V := by
    have h := mul_le_mul_of_nonneg_right hτ hV.le
    simpa using h
  refine ⟨by linarith, fun h => by linarith⟩

#print axioms AccessParticipationAndProtection.levy_cap_insufficient_NEGATIVE

/-- **NEGATIVE: adverse selection unravels the pool, and the
remainder is unfunded below a derived bound.** Stage 1198
`voluntary_pool_excludes_worst_risks` cited: at the pooled
break-even premium `(a + b) / 2` the low-risk type does not
participate, the high-risk type does, and risk-rated premiums
`a` and `b` restore both. Derived here: after the low-risk
exit, any premium the low-risk type would have accepted leaves
the remaining high-risk member's expected cost `b` unfunded
whenever external funding is below `(b - a) / 2`, and any
premium the low type accepts fails to fund both types whenever
external funding is below the full gap `b - a`. Unravelling is
not a stable smaller pool at the old terms; it is a funding
shortfall with an exact size. -/
theorem adverse_selection_unravels_NEGATIVE (μ : S → ℝ)
    (hμnn : ∀ s : S, 0 ≤ μ s) (hμ1 : ∑ s, μ s = 1) (a b E : ℝ)
    (hab : a < b) (hE : E < (b - a) / 2) :
    ¬ VoluntaryComputeRiskPool.Participates id μ (fun _ => 0)
        ((a + b) / 2) (fun _ => a) ∧
    VoluntaryComputeRiskPool.Participates id μ (fun _ => 0)
        ((a + b) / 2) (fun _ => b) ∧
    VoluntaryComputeRiskPool.Participates id μ (fun _ => 0) a
        (fun _ => a) ∧
    VoluntaryComputeRiskPool.Participates id μ (fun _ => 0) b
        (fun _ => b) ∧
    (∀ prem : ℝ, prem ≤ (a + b) / 2 → prem + E < b) ∧
    (∀ prem : ℝ, prem ≤ a → ¬ a + b ≤ 2 * prem + E) := by
  obtain ⟨h1, h2, h3, h4, -⟩ :=
    VoluntaryComputeRiskPool.voluntary_pool_excludes_worst_risks
      (S := S) μ hμnn hμ1 hab
  refine ⟨h1, h2, h3, h4, fun prem hprem => by linarith,
    fun prem hprem hfund => by linarith⟩

#print axioms AccessParticipationAndProtection.adverse_selection_unravels_NEGATIVE

/-- **Cited: participation is a premium bound (Stage 1198).**
For a full-insurance payout lifting income to floor `F` in
every state, participation is exactly
`E u(y) ≤ u(F - prem)`: the premium is bounded by the
certainty-equivalent value of the floor, which is the
willingness value of the scheme accounting above. At the
actuarially fair premium, the expected payout, every
concave-utility member participates. Voluntary protection at
a fair price is bought; it is not free, and above the bound it
is not bought. -/
theorem participation_premium_bound_cited (u : ℝ → ℝ)
    (μ y pay : S → ℝ) (F prem : ℝ)
    (hfull : ∀ s : S, y s + pay s = F)
    (hμnn : ∀ s : S, 0 ≤ μ s) (hμ1 : ∑ s, μ s = 1) :
    ((VoluntaryComputeRiskPool.Participates u μ y prem pay ↔
      ∑ s, μ s * u (y s) ≤ u (F - prem)) ∧
    (prem = ∑ s, μ s * pay s → ConcaveOn ℝ Set.univ u →
      VoluntaryComputeRiskPool.Participates u μ y prem pay)) := by
  obtain ⟨h1, h2, -⟩ :=
    VoluntaryComputeRiskPool.participation_iff_premium_bound
      (S := S) u μ y pay F prem hfull hμnn hμ1
  exact ⟨h1, h2⟩

#print axioms AccessParticipationAndProtection.participation_premium_bound_cited

omit [DecidableEq ι] [Nonempty ι] in
/-- **Cited: the pool funds the floor statewise or not at all
(Stage 1198).** With payouts equal to member shortfalls below
floor `F`, every member is lifted to at least `F` in every
state if the payouts are made, and statewise funding holds
exactly when premiums plus reserve cover the aggregate
shortfall in every state. If one positive-mass state is
underfunded, insolvent mass is at least that state's mass.
This is the statewise form of the funding accounting above:
the cost is the worst-state shortfall, not its expectation. -/
theorem pool_floor_statewise_cited (prem : ι → ℝ)
    (payout : ι → S → ℝ) (reserve F : ℝ) (y : ι → S → ℝ)
    (hpay : ∀ i s, payout i s = max (F - y i s) 0)
    (μ : S → ℝ) (hμnn : ∀ s : S, 0 ≤ μ s) (s0 : S)
    (hμ0 : 0 < μ s0)
    (hshort : ∑ i, prem i + reserve
      < ∑ i, max (F - y i s0) 0) :
    ((∀ s : S, ∑ i, payout i s ≤ ∑ i, prem i + reserve) ↔
      ∀ s : S, ∑ i, max (F - y i s) 0
        ≤ ∑ i, prem i + reserve) ∧
    (∀ i s, F ≤ y i s + payout i s) ∧
    μ s0 ≤ StochasticComputeSolvency.insolventMass μ
      (fun s => (∑ i, prem i + reserve)
        - ∑ i, max (F - y i s) 0) ∧
    (∀ P : VoluntaryComputeRiskPool.Pool S ι,
      (∀ i s, P.payout i s = max (F - y i s) 0) →
      ∀ s : S, ∑ i, max (F - y i s) 0
        ≤ ∑ i, P.prem i + P.reserve) := by
  exact VoluntaryComputeRiskPool.pool_funds_floor_iff
    (S := S) (ι := ι) prem payout reserve F y hpay μ hμnn s0 hμ0
    hshort

#print axioms AccessParticipationAndProtection.pool_floor_statewise_cited

omit [DecidableEq ι] [Nonempty ι] in
/-- **NEGATIVE: protection promised without participation
funding fails with positive insolvent mass.** If premiums plus
reserve fall short of the aggregate shortfall below floor `F`
in one positive-mass state, then although the shortfall
payouts would lift every member to `F`, they cannot all be
paid: statewise funding fails and insolvent mass is strictly
positive. A floor announced without the participation count,
premium, or external funding to cover its worst state is a
promise the accounting refutes. -/
theorem protection_without_funding_NEGATIVE (prem : ι → ℝ)
    (reserve F : ℝ) (y : ι → S → ℝ) (μ : S → ℝ)
    (hμnn : ∀ s : S, 0 ≤ μ s) (s0 : S) (hμ0 : 0 < μ s0)
    (hshort : ∑ i, prem i + reserve
      < ∑ i, max (F - y i s0) 0) :
    (∀ i s, F ≤ y i s + max (F - y i s) 0) ∧
    μ s0 ≤ StochasticComputeSolvency.insolventMass μ
      (fun s => (∑ i, prem i + reserve)
        - ∑ i, max (F - y i s) 0) ∧
    0 < StochasticComputeSolvency.insolventMass μ
      (fun s => (∑ i, prem i + reserve)
        - ∑ i, max (F - y i s) 0) ∧
    ¬ ∀ s : S, ∑ i, max (F - y i s) 0
        ≤ ∑ i, prem i + reserve := by
  obtain ⟨-, hlift, hmass, -⟩ :=
    VoluntaryComputeRiskPool.pool_funds_floor_iff
      (S := S) (ι := ι) prem
      (fun (i : ι) (s : S) => max (F - y i s) 0) reserve F y
      (fun (i : ι) (s : S) => rfl) μ hμnn s0 hμ0 hshort
  refine ⟨hlift, hmass, lt_of_lt_of_le hμ0 hmass,
    fun hfund => ?_⟩
  have hle := hfund s0
  linarith

#print axioms AccessParticipationAndProtection.protection_without_funding_NEGATIVE

omit [DecidableEq ι] in
/-- **Cited: the grant floor gives access (Stage 1260).** One
grant date with issuance `γi > 0` and rule `lam < 1` lifts
every share to at least the equal-part floor
`(1 - lam) * γi / card I / (1 + γi)`, strictly positive, and
holdings at positive aggregate capital inherit the floor:
holdings are at least floor times capital and strictly
positive. This is one concrete external-funding instrument
for the accounting above, with incidence by dilution of
incumbents (Stage 1260), not a free floor. -/
theorem grant_floor_access (γi lam : ℝ) (hγi : 0 < γi)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (κ x : ι → ℝ)
    (hκ : ∀ j : ι, 0 < κ j) (hx : ∀ j : ι, 0 ≤ x j) (i : ι)
    (K : ℝ) (hK : 0 < K) :
    (1 - lam) * γi / (Fintype.card ι : ℝ) / (1 + γi)
        ≤ ConstrainedShares.stepK γi lam κ x i ∧
    0 < ConstrainedShares.stepK γi lam κ x i ∧
    (1 - lam) * γi / (Fintype.card ι : ℝ) / (1 + γi) * K
        ≤ ZeroCapitalExit.holdings
          (ConstrainedShares.stepK γi lam κ x) K i ∧
    0 < ZeroCapitalExit.holdings
          (ConstrainedShares.stepK γi lam κ x) K i := by
  obtain ⟨hfloor, hpos, -⟩ :=
    ZeroCapitalExit.grant_exit_shares (I := ι) γi lam hγi hl0
      hl1 κ x hκ hx i
  refine ⟨hfloor, hpos, ?_, ?_⟩
  · unfold ZeroCapitalExit.holdings
    exact mul_le_mul_of_nonneg_right hfloor hK.le
  · unfold ZeroCapitalExit.holdings
    exact mul_pos hpos hK

#print axioms AccessParticipationAndProtection.grant_floor_access

omit [DecidableEq ι] [Nonempty ι] in
/-- **NEGATIVE: without the grant, zero stays zero (Stage
1260).** At full pro rata (`lam = 1`) a zero share stays zero
at every date, and its holdings at any aggregate capital stay
zero at every date. Saving alone does not create ownership or
access in that regime; the grant floor above, a levy floor, or
fractional access below is doing real work wherever access
appears. -/
theorem zero_without_grant_NEGATIVE (γi : ℝ) (hγi : 0 ≤ γi)
    (κ x0 : ι → ℝ) (i : ι) (hi : x0 i = 0) (K : ℝ) :
    (∀ t : ℕ, ConstrainedShares.pathK γi 1 (fun _ => κ) x0 t i
      = 0) ∧
    (∀ t : ℕ, ZeroCapitalExit.holdings
      (ConstrainedShares.pathK γi 1 (fun _ => κ) x0 t) K i
      = 0) := by
  have hzero := (ZeroCapitalExit.zero_absorbing_no_grant.{_, 0}
    (I := ι) γi hγi κ x0 i hi).1
  refine ⟨hzero, fun t => ?_⟩
  unfold ZeroCapitalExit.holdings
  rw [hzero t]
  simp

#print axioms AccessParticipationAndProtection.zero_without_grant_NEGATIVE

omit [DecidableEq ι] in
/-- **Cited: the levy floors shares and its revenue is the
grant pool (Stage 1261).** The levy step preserves the simplex
and floors every share at `τ / card I`; gross levy revenue
`τ * V` equals the aggregate equal-part grant pool; a
zero-share holder receives exactly the per-capita grant value;
net incidence is signed, `τ * (1 / card I - x i)`, so
above-equal holders pay and below-equal holders receive. This
is the funding side of the minimum levy rate derived above:
the revenue that closes the pooling gap is taken from shares,
with named incidence. -/
theorem levy_floor_and_revenue (τ V γi lam : ℝ) (x : ι → ℝ)
    (j : ι) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hV : 0 < V)
    (hx : VotedOwnership.Simplex x) (hγi : 0 < γi)
    (hl1 : lam < 1) :
    VotedOwnership.Simplex (LeviesAndInheritance.levyStep τ x) ∧
    (∀ i : ι, τ / (Fintype.card ι : ℝ)
      ≤ LeviesAndInheritance.levyStep τ x i) ∧
    (∑ _i : ι, LeviesAndInheritance.grantPerCapita (I := ι) τ V)
      = LeviesAndInheritance.levyRevenue τ V ∧
    (x j = 0 → LeviesAndInheritance.levyStep τ x j * V
      = LeviesAndInheritance.grantPerCapita (I := ι) τ V) ∧
    (∀ i : ι, LeviesAndInheritance.levyStep τ x i - x i
      = τ * (1 / (Fintype.card ι : ℝ) - x i)) := by
  have hstep : VotedOwnership.Simplex
        (LeviesAndInheritance.levyStep τ x)
      ∧ ∀ i : ι, τ / (Fintype.card ι : ℝ)
          ≤ LeviesAndInheritance.levyStep τ x i :=
    LeviesAndInheritance.levyStep_simplex_floor (I := ι) hτ0 hτ1
      hx
  have hfunds := LeviesAndInheritance.levy_funds_grant (I := ι)
    (τ := τ) (V := V) (γi := γi) (lam := lam) (x := x) (j := j)
    hτ0 hτ1 hV hx hγi hl1
  exact ⟨hstep.1, hstep.2, hfunds.1, hfunds.2.2.2.1,
    hfunds.2.2.1⟩

#print axioms AccessParticipationAndProtection.levy_floor_and_revenue

/-- **Cited: levy and grant are one affine family (Stage
1261).** On `Fin 2`, the levy step at rate `τ` equals the
issuance grant at issuance `γi` and rule `lam` at every
simplex share vector if and only if
`τ = (1 - lam) * γi / (1 + γi)`. Same one-step map, different
incidence: the levy taxes existing shares and its revenue is
the grant pool; the grant dilutes through new units and has no
revenue leg. External funding in the threshold accounting must
be counted once, under whichever instrument supplies it. -/
theorem levy_vs_grant_equivalence_cited (τ γi lam : ℝ)
    (hγi : 0 ≤ γi) :
    ((∀ x : Fin 2 → ℝ, VotedOwnership.Simplex x →
      LeviesAndInheritance.levyStep τ x
        = VotedOwnership.issue γi lam x) ↔
      τ = (1 - lam) * γi / (1 + γi)) := by
  exact LeviesAndInheritance.levy_vs_grant_equivalence
    (I := Fin 2) (τ := τ) (γi := γi) (lam := lam) hγi 0 1
    (by norm_num)

#print axioms AccessParticipationAndProtection.levy_vs_grant_equivalence_cited

omit [DecidableEq ι] [Nonempty ι] in
/-- **Cited: fractional and pooled access, whole-unit
exclusion (Stage 1085).** Wealth `m` below a whole-unit price
`P` buys zero whole units; positive wealth buys a positive
fractional holding `m / P` spending exactly `m`; pooled
savings shares sum to one. A grant or levy floor holding that
is positive but below a whole-unit minimum is therefore
access only where fractional or pooled arrangements exist —
the margin Stage 1233 shows compounding with pool exclusion. -/
theorem fractional_and_pooled_access (m P : ℝ) (s : ι → ℝ)
    (hm0 : 0 ≤ m) (hmpos : 0 < m) (hmP : m < P) (hP : 0 < P)
    (hs : 0 < ∑ i, s i) :
    (∀ k : ℕ, (k : ℝ) * P ≤ m → k = 0) ∧
    0 < m / P ∧ m / P * P = m ∧
    (∑ i, s i / ∑ j, s j) = 1 := by
  obtain ⟨hfrac_pos, hfrac_spend⟩ :=
    AccessFinance.fractional_access (P := P) (m := m) hP hmpos
  refine ⟨fun k hk => AccessFinance.whole_unit_excludes
      (P := P) (m := m) hmP (k := k) hk hm0,
    hfrac_pos, hfrac_spend,
    AccessFinance.pooled_access (ι := ι) (m := s) hs⟩

#print axioms AccessParticipationAndProtection.fractional_and_pooled_access

/-- **Cited: access control is control (Stage 1233).** Three
holders at equal weights `1 / 3` and quota `1 / 2`: no
singleton is decisive, the coalition `{0, 1}` is decisive at
the regime quota, and its versioned regime change increments
the version to `1` and excludes holder `2` from both the
attester set and the subscriber set. The participation
thresholds derived in this stage are accounting inside a
boundary; who is inside the boundary at all is a governance
decision the thresholds do not make. -/
theorem access_boundary_control_cited :
    VotingPower.Decisive (fun _ : Fin 3 => (1 : ℝ) / 3) (1 / 2)
        {0, 1} ∧
    (ComputeParticipationAccessGovernance.applyAccess
      (⟨Finset.univ, Finset.univ, 1 / 2, 0⟩ :
        ComputeParticipationAccessGovernance.AccessRegime
          (Fin 3)) {0, 1} {0, 1}).version = 1 ∧
    (2 : Fin 3) ∉ (ComputeParticipationAccessGovernance.applyAccess
      (⟨Finset.univ, Finset.univ, 1 / 2, 0⟩ :
        ComputeParticipationAccessGovernance.AccessRegime
          (Fin 3)) {0, 1} {0, 1}).auth ∧
    (2 : Fin 3) ∉ (ComputeParticipationAccessGovernance.applyAccess
      (⟨Finset.univ, Finset.univ, 1 / 2, 0⟩ :
        ComputeParticipationAccessGovernance.AccessRegime
          (Fin 3)) {0, 1} {0, 1}).subscribers ∧
    (∀ i : Fin 3, ¬ VotingPower.Decisive
      (fun _ => (1 : ℝ) / 3) (1 / 2) {i}) := by
  obtain ⟨hsingle, -, hpair, hversion, hauth, hsubs, -, -⟩ :=
    ComputeParticipationAccessGovernance.access_control_is_control.{0, 0}
  exact ⟨hpair, hversion, hauth, hsubs, hsingle⟩

#print axioms AccessParticipationAndProtection.access_boundary_control_cited

/-- **Headline: access, participation and protection joined,
with derived thresholds.** Two types with values `a < b`,
uniform premium `a`, external funding `τ * V` at or above the
derived minimum `b - a`, a levy at rate `τ ∈ [0, 1]` on
claims value `V > 0`, simplex shares `x`, and a grant regime
`γi > 0`, `lam ∈ [0, 1)`. Then, in one package: participation
of both types is voluntary at the uniform premium; the scheme
is funded; the participant count `2` reaches the derived
minimum participation threshold; the levy rate reaches the
derived minimum rate; the levy step keeps shares on the
simplex and floors holder `i` at `τ / 2`; the grant step
floors holder `i` at the equal-part floor, strictly positive;
and both types participate risk-neutrally at risk-rated
premiums (Stage 1198). No participation floor, external
funding level, or levy rate is supplied: each appears as a
derived threshold inequality on primitives. What remains
supplied is named in the module header: the values, the cost
form `a + b`, the instruments and their rates, and the access
boundary inside which the two types sit. -/
theorem access_participation_protection_package (a b V τ γi
    lam : ℝ) (κ x : Fin 2 → ℝ) (i : Fin 2) (ha : 0 < a)
    (hab : a < b) (hV : 0 < V) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hgap : minExternal a b ≤ τ * V) (hγi : 0 < γi)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ j : Fin 2, 0 < κ j) (hxnn : ∀ j : Fin 2, 0 ≤ x j)
    (hx : VotedOwnership.Simplex x) :
    Voluntary ⟨a, τ * V, a + b, ![a, b], Finset.univ⟩ ∧
    Funded ⟨a, τ * V, a + b, ![a, b], Finset.univ⟩ ∧
    participationThreshold (a + b) (τ * V) a ≤ 2 ∧
    minLevyRate a b V ≤ τ ∧
    VotedOwnership.Simplex (LeviesAndInheritance.levyStep τ x) ∧
    τ / (Fintype.card (Fin 2) : ℝ)
      ≤ LeviesAndInheritance.levyStep τ x i ∧
    (1 - lam) * γi / (Fintype.card (Fin 2) : ℝ) / (1 + γi)
      ≤ ConstrainedShares.stepK γi lam κ x i ∧
    0 < ConstrainedShares.stepK γi lam κ x i ∧
    VoluntaryComputeRiskPool.Participates id (fun _ : Fin 1 => 1)
        (fun _ => 0) a (fun _ => a) ∧
    VoluntaryComputeRiskPool.Participates id (fun _ : Fin 1 => 1)
        (fun _ => 0) b (fun _ => b) := by
  unfold minExternal at hgap
  have hvol : Voluntary ⟨a, τ * V, a + b, ![a, b],
      Finset.univ⟩ := by
    intro j _
    fin_cases j
    · show a ≤ a
      exact le_refl a
    · simpa using hab.le
  have hfund : Funded ⟨a, τ * V, a + b, ![a, b],
      Finset.univ⟩ := by
    unfold Funded
    simp only [Finset.card_univ, Fintype.card_fin]
    norm_num
    linarith
  have hthresh : participationThreshold (a + b) (τ * V) a
      ≤ 2 := by
    unfold participationThreshold
    rw [div_le_iff₀ ha]
    linarith
  have hrate : minLevyRate a b V ≤ τ :=
    (levy_rate_funds_gap_iff a b V τ hV).mpr (by
      unfold minExternal
      linarith)
  obtain ⟨hsimplex, hlevyfloor⟩ :=
    LeviesAndInheritance.levyStep_simplex_floor (I := Fin 2) hτ0
      hτ1 hx
  obtain ⟨hgrantfloor, hgrantpos, -, -⟩ :=
    grant_floor_access (ι := Fin 2) γi lam hγi hl0 hl1 κ x hκ
      hxnn i 1 one_pos
  obtain ⟨-, -, hparta, hpartb, -⟩ :=
    VoluntaryComputeRiskPool.voluntary_pool_excludes_worst_risks
      (S := Fin 1) (fun _ => 1) (fun s => by norm_num) (by simp)
      hab
  exact ⟨hvol, hfund, hthresh, hrate, hsimplex, hlevyfloor i,
    hgrantfloor, hgrantpos, hparta, hpartb⟩

#print axioms AccessParticipationAndProtection.access_participation_protection_package

/-- **Non-vacuity witness, every headline hypothesis
discharged numerically.** Types `a = 1`, `b = 3`: derived
minimum external funding `2`, derived minimum levy rate on
claims value `V = 8` equal to `1 / 4`, derived participation
threshold at cost `4`, external funding `2`, premium `1` equal
to `2`, exactly the two participants. The scheme at premium
`1`, external funding `2`, cost `4`, values `![1, 3]` is
voluntary and funded. Levy rate `τ = 1 / 4` on shares `![0, 1]`
gives `![1 / 8, 7 / 8]`, the zero holder lifted to the levy
floor `1 / 8`. Grant regime `γi = 1 / 4`, `lam = 0`, weights
`![1 / 2, 5 / 6]` lifts the zero holder to share exactly
`1 / 10` (Stage 1260 witness), holdings `1` at capital `10`:
positive, below a whole-unit price `2`, so zero whole units
but fractional holding `1 / 2` spending exactly `1`. At the
pooled premium `2` the low type does not participate and the
high type does (Stage 1198), which is why the external
funding `2` in the scheme is necessary, not decorative. The
headline package is applied at these numbers, so its
hypotheses — `0 < 1`, `1 < 3`, `0 < 8`, `0 ≤ 1 / 4 ≤ 1`,
minimum external funding `2 ≤ (1 / 4) * 8`, `0 < 1 / 4`,
`0 ≤ 0 < 1`, positive weights, nonnegative simplex shares —
are all discharged. -/
theorem witness_access_participation_protection :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 3 ∧
    minExternal 1 3 = 2 ∧
    minLevyRate 1 3 8 = 1 / 4 ∧
    participationThreshold 4 2 1 = 2 ∧
    Voluntary ⟨1, 2, 4, ![1, 3], Finset.univ⟩ ∧
    Funded ⟨1, 2, 4, ![1, 3], Finset.univ⟩ ∧
    participationThreshold (1 + 3) ((1 / 4) * 8) 1 ≤ 2 ∧
    minLevyRate 1 3 8 ≤ 1 / 4 ∧
    LeviesAndInheritance.levyStep (1 / 4) ![0, 1]
      = ![1 / 8, 7 / 8] ∧
    ConstrainedShares.stepK (1 / 4) 0 ![1 / 2, 5 / 6] ![0, 1] 0
      = 1 / 10 ∧
    ZeroCapitalExit.holdings
        (ConstrainedShares.stepK (1 / 4) 0 ![1 / 2, 5 / 6]
          ![0, 1]) 10 0 = 1 ∧
    (∀ k : ℕ, (k : ℝ) * 2 ≤ 1 → k = 0) ∧
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) * 2 = 1 ∧
    ¬ VoluntaryComputeRiskPool.Participates id (fun _ : Fin 1 => 1)
        (fun _ => 0) ((1 + 3) / 2) (fun _ => 1) ∧
    VoluntaryComputeRiskPool.Participates id (fun _ : Fin 1 => 1)
        (fun _ => 0) ((1 + 3) / 2) (fun _ => 3) := by
  have hx : VotedOwnership.Simplex (![0, 1] : Fin 2 → ℝ) := by
    refine ⟨fun j => by fin_cases j <;> norm_num, ?_⟩
    rw [Fin.sum_univ_two]
    norm_num
  obtain ⟨-, -, hthresh, hrate, -, -, -, -, -, -⟩ :=
    access_participation_protection_package 1 3 8 (1 / 4)
      (1 / 4) 0 ![1 / 2, 5 / 6] ![0, 1] 0 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold minExternal; norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun j => by fin_cases j <;> norm_num)
      (fun j => by fin_cases j <;> norm_num) hx
  obtain ⟨hstep, hholdings, -, -⟩ :=
    ZeroCapitalExit.zero_exit_witness
  obtain ⟨hlow, hhigh, -, -, -⟩ :=
    VoluntaryComputeRiskPool.voluntary_pool_excludes_worst_risks
      (S := Fin 1) (fun _ => 1) (fun s => by norm_num) (by simp)
      (show (1 : ℝ) < 3 by norm_num)
  refine ⟨by norm_num, by norm_num,
    (by unfold minExternal; norm_num),
    (by unfold minLevyRate; norm_num),
    (by unfold participationThreshold; norm_num), ?_, ?_,
    hthresh, hrate, ?_, hstep, hholdings,
    fun k hk => AccessFinance.whole_unit_excludes (P := 2)
      (m := 1) (by norm_num) (k := k) hk (by norm_num),
    by norm_num, by norm_num, hlow, hhigh⟩
  · intro j _
    fin_cases j <;> norm_num
  · unfold Funded
    simp only [Finset.card_univ, Fintype.card_fin]
    norm_num
  · funext j
    fin_cases j <;>
      simp [LeviesAndInheritance.levyStep] <;> norm_num

#print axioms AccessParticipationAndProtection.witness_access_participation_protection

end AccessParticipationAndProtection
