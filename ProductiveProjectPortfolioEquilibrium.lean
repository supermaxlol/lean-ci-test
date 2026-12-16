/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeEquityIssueClearing
import ComputeInvestmentFundingClearing
import EndogenousComputeSubscriptions
import MultiProjectComputePortfolioGE

/-!
# Productive project portfolio equilibrium (Stage 1351)

Stages 1207 to 1209 clear one project at a time: subscriptions
clear against the amount sought (Stage 1207), the new issue is
priced and its proceeds fit inside subscriber cash (Stage 1208),
and investment funding clears against saving plus retained cash
(Stage 1209). Stage 1216 assembles several projects, but at a
clearing where every project is fully subscribed: competition
for a savings pool too small for the projects seeking it is
exactly the case that assembly excludes. This stage formalises
that competition. Projects `J` each seek gross funds `sought j`,
hold retained cash `retained j` of their own, and therefore seek
net funds `sought j - retained j` from a common savings pool
`savings`. An equilibrium allocation of the pool is nonnegative,
never exceeds any project's net amount sought, and exhausts
whichever binds first: the pool, or aggregate net demand.

**Results.**

* `equilibrium_exhaustion`: if aggregate net demand fits the
  pool, every project is funded in full, funding equals the
  gross amount sought and every shortfall is zero. If the pool
  binds, it is exhausted exactly and total shortfall is
  aggregate net demand minus savings. In both regimes total
  shortfall is the positive part of excess net demand, and no
  shortfall is negative.
* `crowding_out`: at a fixed pool, one project's larger
  allocation is paid for one-for-one by the other projects in
  aggregate, and some other project is strictly worse funded.
  Crowding out is an identity of the pool, not a behavioural
  assumption.
* `prorata_equilibrium`: pro-rata rationing always clears the
  pool. Under oversubscription allocations preserve relative
  net demands project by project; under undersubscription every
  project receives its full net amount sought.
* `priority_equilibrium`: priority rationing to a class `A`
  also clears the pool, by Stage 1207
  `rationing_rule_incidence`, provided priority demand itself
  covers the pool. Projects outside `A` receive nothing even
  when their net demand is positive, while pro-rata would fund
  them positively from the same pool. The rule is supplied; the
  incidence is derived.
* `payoff_bounds`: with risk-adjusted returns between two
  bounds, total payoff on funded capital (allocation plus
  retained cash) lies between those bounds times total funded
  capital, and total funded capital is the exhausted pool (or
  aggregate net demand, whichever binds) plus retained cash.
  The risk premium is a supplied per-project deduction, not a
  covariance derived here.
* `issue_proceeds_compete`: when each project's subscriber
  cash is its pool allocation, Stage 1208 proceeds fit inside
  that allocation project by project, so aggregate proceeds
  fit inside the exhausted pool; in the cash-limited regime of
  Stage 1208 `cash_limited_discount`, proceeds equal the
  allocation and aggregate proceeds exhaust the pool exactly.
  Issue pricing does not create funds beyond the pool.
* `subscription_competition`: households whose allocation
  shares across projects sum to at most one cannot subscribe
  more in aggregate than aggregate saving plus aggregate
  retained cash, however the shares are split; per project this
  is Stage 1207 `subscriptions_cannot_exceed_saving`. If gross
  amounts sought exceed saving plus retained cash, some
  project's subscription market does not clear. Competition is
  a adding-up constraint on shares before it is a price.
* `multi_project_clearing_full_funding`: a Stage 1216 clearing
  is the full-funding boundary of this model: household
  allocations form an equilibrium allocation of aggregate
  saving against net amounts sought, gross amounts sought sum
  to saving plus retained cash, aggregate investment obeys the
  Stage 1216 aggregate funding identity, secondary trades
  contribute nothing, and no positive top-up to aggregate
  compute investment is funded. Rationing begins exactly where
  that clearing fails.
* `cited_base_legs`: Stage 1208 issue price not being
  funding and Stage 1209 replacement funded at clearing,
  cited whole at their landed forms.
* `individual_feasibility_not_joint_NEGATIVE` (NEGATIVE):
  every project individually fitting inside the pool does not
  imply joint fundability. When aggregate net demand exceeds
  the pool, every allocation of the pool leaves some project
  short, and every equilibrium has positive total shortfall
  equal to the excess demand.
* `priority_starves_higher_return_NEGATIVE` (NEGATIVE):
  priority rationing is not return-maximising. Two projects
  each seeking the whole pool, the priority project with the
  lower risk-adjusted return: priority funding and funding the
  other project are both equilibria exhausting the pool, the
  priority project leaves the higher-return project with
  nothing, and payoff is strictly lower. Which project the
  pool funds is an institutional choice, not an equilibrium
  implication.
* `witness_two_projects`: non-vacuity. Pool `2`; gross sought
  `3, 2`; retained `1, 0`, so net sought `2, 2` against a pool
  of `2`; risk-adjusted returns `1, 2`. Pro-rata allocates
  `1, 1`, total shortfall `2`, payoff `4`; priority to the
  first project allocates `2, 0`, payoff `3`, starving the
  higher-return project. Issue proceeds fit inside the pool,
  and one household splitting saving `2` equally subscribes
  `3` in total with retained cash, exactly the bound. Every
  headline hypothesis holds at these numbers.

**Supplied:** the pool, gross amounts sought, retained cash,
gross returns and risk premia, the rationing rule and priority
class, issue terms, household saving and allocation shares, and
in the Stage 1216 leg a clearing multi-project economy.
**Derived:** exhaustion and exact total shortfall in both
regimes, one-for-one crowding out, existence of pro-rata and
priority equilibria with their incidence, payoff bounds,
proceeds and subscription adding-up bounds, the full-funding
boundary form of Stage 1216 clearing, and both NEGATIVEs.

**Built on.** Stage 1207 (`EndogenousComputeSubscriptions`:
`SubscriptionMarket`, `subscribed`, `Clears`,
`rationing_rule_incidence`,
`subscriptions_cannot_exceed_saving`), Stage 1208
(`ComputeEquityIssueClearing`: `EquityIssue`, `proceeds`,
`proceeds_le_cash`, `cash_limited_discount`,
`issue_price_not_funding`), Stage 1209
(`ComputeInvestmentFundingClearing`: `FundingClearing`,
`replacement_funded_at_clearing`), Stage 1216
(`MultiProjectComputePortfolioGE`: `MultiProjectGE`, `Clears`,
`aggregate_funding_identity`). Every cited statement is used
as proved there, not re-derived. The aggregate subscription
bound across projects is proved directly from the share
adding-up hypothesis, since Stage 1207 states the bound for
one project at a time.

**Status: PARTIAL.** Projects competing for a fixed savings
pool are formalised with exhaustion, crowding out, pro-rata
and priority rationing, return bounds, and the subscription,
issue-proceeds and multi-project clearing legs joined at the
pool. The gap named in the map remains: this pool is supplied,
not derived from the canonical productive economy, so the join
to canonical-economy saving, goods and labour clearing, and
endogenous formation of the project set, is not proved here.
Risk premia are supplied deductions; the covariance pricing of
Stage 1216 is not merged into the payoff leg. No equilibrium
price of pool funds is derived: rationing rules clear quantity
at stated terms, as in Stage 1207.

**Not claimed.** No canonical-economy join, no derived savings
pool, no project entry or exit, no return-maximising or
welfare ranking of rationing rules, no fairness floor for
non-priority projects, and no claim that priority order,
amounts sought, retained cash or returns are themselves
equilibrium outcomes. No number about a real project portfolio
or a real savings pool.
-/

namespace ProductiveProjectPortfolioEquilibrium

open scoped BigOperators

/-- A set of productive projects competing for one savings
pool: project `j` seeks gross funds `sought j`, holds retained
cash `retained j`, and earns gross return `returnRate j` per
unit of funded capital less a supplied risk premium
`riskPremium j`. The pool `savings` is supplied here; deriving
it from the canonical economy is the open join. Each field on
its own line with its own type. -/
structure ProjectPortfolio (J : Type*) [Fintype J] where
  savings : ℝ
  sought : J → ℝ
  retained : J → ℝ
  returnRate : J → ℝ
  riskPremium : J → ℝ

#print axioms ProductiveProjectPortfolioEquilibrium.ProjectPortfolio

/-- Net funds project `j` seeks from the pool: gross amount
sought less its own retained cash, the two primary channels of
Stages 1207 and 1216 kept separate. -/
noncomputable def netSought {J : Type*} [Fintype J]
    (P : ProjectPortfolio J) (j : J) : ℝ :=
  P.sought j - P.retained j

#print axioms ProductiveProjectPortfolioEquilibrium.netSought

/-- Aggregate net demand on the pool. -/
noncomputable def totalNetSought {J : Type*} [Fintype J]
    (P : ProjectPortfolio J) : ℝ :=
  ∑ j : J, netSought P j

#print axioms ProductiveProjectPortfolioEquilibrium.totalNetSought

/-- Shortfall of project `j` under a pool allocation: gross
amount sought less funded capital, allocation plus retained
cash. -/
noncomputable def shortfall {J : Type*} [Fintype J]
    (P : ProjectPortfolio J) (alloc : J → ℝ) (j : J) : ℝ :=
  P.sought j - (alloc j + P.retained j)

#print axioms ProductiveProjectPortfolioEquilibrium.shortfall

/-- Risk-adjusted return of project `j`: gross return less the
supplied risk premium. -/
noncomputable def riskAdjustedReturn {J : Type*} [Fintype J]
    (P : ProjectPortfolio J) (j : J) : ℝ :=
  P.returnRate j - P.riskPremium j

#print axioms ProductiveProjectPortfolioEquilibrium.riskAdjustedReturn

/-- Total payoff on funded capital: risk-adjusted return times
allocation plus retained cash, summed over projects. -/
noncomputable def payoff {J : Type*} [Fintype J]
    (P : ProjectPortfolio J) (alloc : J → ℝ) : ℝ :=
  ∑ j : J, riskAdjustedReturn P j * (alloc j + P.retained j)

#print axioms ProductiveProjectPortfolioEquilibrium.payoff

/-- Equilibrium allocation of the pool: nonnegative, no project
receives more than its net amount sought, and the total
exhausts whichever binds first, the pool or aggregate net
demand. Each field on its own line with its own type. -/
structure PortfolioEquilibrium {J : Type*} [Fintype J]
    (P : ProjectPortfolio J) where
  alloc : J → ℝ
  alloc_nonneg : ∀ j : J, 0 ≤ alloc j
  alloc_le_net : ∀ j : J, alloc j ≤ netSought P j
  total_eq_min : ∑ j : J, alloc j
    = min P.savings (totalNetSought P)

#print axioms ProductiveProjectPortfolioEquilibrium.PortfolioEquilibrium

/-- **Exhaustion in both regimes.** If aggregate net demand
fits the pool, every project is allocated its full net amount
sought, funded capital equals the gross amount sought and
every shortfall vanishes. If the pool binds, it is exhausted
exactly and total shortfall is excess net demand. Total
shortfall is always the positive part of excess net demand,
and no project shortfall is negative. -/
theorem equilibrium_exhaustion {J : Type*} [Fintype J]
    {P : ProjectPortfolio J} {E : PortfolioEquilibrium P}
    (_hnet : ∀ j : J, 0 ≤ netSought P j) :
    (totalNetSought P ≤ P.savings →
      ∀ j : J, E.alloc j = netSought P j ∧
        E.alloc j + P.retained j = P.sought j ∧
        shortfall P E.alloc j = 0) ∧
    (P.savings ≤ totalNetSought P →
      ∑ j : J, E.alloc j = P.savings ∧
      ∑ j : J, shortfall P E.alloc j
        = totalNetSought P - P.savings) ∧
    ∑ j : J, shortfall P E.alloc j
      = max (totalNetSought P - P.savings) 0 ∧
    ∀ j : J, 0 ≤ shortfall P E.alloc j := by
  have hshort_eq : ∀ j : J,
      shortfall P E.alloc j = netSought P j - E.alloc j := by
    intro j
    unfold shortfall netSought
    ring
  have hshort_nonneg : ∀ j : J, 0 ≤ shortfall P E.alloc j := by
    intro j
    rw [hshort_eq j]
    exact sub_nonneg.mpr (E.alloc_le_net j)
  have hshort_sum : ∑ j : J, shortfall P E.alloc j
      = totalNetSought P - ∑ j : J, E.alloc j := by
    rw [Finset.sum_congr rfl
      (fun j _ => hshort_eq j), Finset.sum_sub_distrib]
    rfl
  refine ⟨fun hfit j => ?_, fun hbind => ?_, ?_,
    hshort_nonneg⟩
  · have htotal : ∑ j : J, E.alloc j = totalNetSought P := by
      rw [E.total_eq_min, min_eq_right hfit]
    have hsum0 : ∑ j : J, shortfall P E.alloc j = 0 := by
      rw [hshort_sum, htotal, sub_self]
    have hle : shortfall P E.alloc j
        ≤ ∑ k : J, shortfall P E.alloc k :=
      Finset.single_le_sum
        (f := fun k : J => shortfall P E.alloc k)
        (fun k _ => hshort_nonneg k) (Finset.mem_univ j)
    have h0 : shortfall P E.alloc j = 0 :=
      le_antisymm (by rw [hsum0] at hle; exact hle)
        (hshort_nonneg j)
    have halloc : E.alloc j = netSought P j := by
      have h := hshort_eq j
      rw [h0] at h
      linarith
    refine ⟨halloc, ?_, h0⟩
    have hnet_eq : netSought P j
        = P.sought j - P.retained j := rfl
    rw [halloc, hnet_eq]
    ring
  · have htotal : ∑ j : J, E.alloc j = P.savings := by
      rw [E.total_eq_min, min_eq_left hbind]
    exact ⟨htotal, by rw [hshort_sum, htotal]⟩
  · rcases le_total (totalNetSought P) P.savings with h | h
    · rw [hshort_sum, E.total_eq_min, min_eq_right h,
        max_eq_right (by linarith : totalNetSought P
          - P.savings ≤ 0), sub_self]
    · rw [hshort_sum, E.total_eq_min, min_eq_left h,
        max_eq_left (by linarith : (0 : ℝ)
          ≤ totalNetSought P - P.savings)]

#print axioms ProductiveProjectPortfolioEquilibrium.equilibrium_exhaustion

/-- **Crowding out is one-for-one.** Two equilibria of the
same pool: if project `k` receives strictly more in the
second, the other projects receive exactly that increase less
in aggregate, and some other project is strictly worse funded.
The pool total is pinned, so one project's funding gain is
arithmetically another's loss. -/
theorem crowding_out {J : Type*} [Fintype J]
    {P : ProjectPortfolio J}
    {E : PortfolioEquilibrium P} {F : PortfolioEquilibrium P}
    {k : J} (hk : E.alloc k < F.alloc k) :
    ((∑ j : J, E.alloc j) - E.alloc k)
        - ((∑ j : J, F.alloc j) - F.alloc k)
      = F.alloc k - E.alloc k ∧
    ∃ j : J, j ≠ k ∧ F.alloc j < E.alloc j := by
  have htotal : ∑ j : J, E.alloc j = ∑ j : J, F.alloc j := by
    rw [E.total_eq_min, F.total_eq_min]
  refine ⟨by linarith, ?_⟩
  by_contra hnot
  push Not at hnot
  have hle : ∀ j : J, E.alloc j ≤ F.alloc j := by
    intro j
    by_cases hjk : j = k
    · rw [hjk]
      exact hk.le
    · exact hnot j hjk
  have hlt : ∑ j : J, E.alloc j < ∑ j : J, F.alloc j :=
    Finset.sum_lt_sum (fun j _ => hle j)
      ⟨k, Finset.mem_univ k, hk⟩
  linarith

#print axioms ProductiveProjectPortfolioEquilibrium.crowding_out

/-- Pro-rata rationing of the pool: full net demand when the
pool covers aggregate net demand, otherwise the pool split in
proportion to net demand. -/
noncomputable def prorataAlloc {J : Type*} [Fintype J]
    (P : ProjectPortfolio J) (j : J) : ℝ :=
  if totalNetSought P ≤ P.savings then netSought P j
  else P.savings * netSought P j / totalNetSought P

#print axioms ProductiveProjectPortfolioEquilibrium.prorataAlloc

/-- **Pro-rata rationing clears the pool.** The pro-rata
allocation is an equilibrium: under oversubscription relative
net demands are preserved project by project, and under
undersubscription every project is funded in full. -/
theorem prorata_equilibrium {J : Type*} [Fintype J]
    {P : ProjectPortfolio J}
    (hsav : 0 ≤ P.savings)
    (hnet : ∀ j : J, 0 ≤ netSought P j) :
    ∃ E : PortfolioEquilibrium P,
      E.alloc = prorataAlloc P ∧
      (P.savings < totalNetSought P →
        ∀ j : J, ∀ k : J,
          E.alloc j * netSought P k
            = E.alloc k * netSought P j) ∧
      (totalNetSought P ≤ P.savings →
        ∀ j : J, E.alloc j = netSought P j) := by
  have htotal_nonneg : 0 ≤ totalNetSought P :=
    Finset.sum_nonneg fun j _ => hnet j
  refine ⟨⟨prorataAlloc P, fun j => ?_, fun j => ?_, ?_⟩,
    rfl, fun hlt j k => ?_, fun hfit j => ?_⟩
  · unfold prorataAlloc
    split_ifs with h
    · exact hnet j
    · exact div_nonneg (mul_nonneg hsav (hnet j))
        htotal_nonneg
  · unfold prorataAlloc
    split_ifs with h
    · exact le_rfl
    · have hlt : P.savings < totalNetSought P :=
        lt_of_not_ge h
      have hpos : 0 < totalNetSought P :=
        lt_of_le_of_lt hsav hlt
      rw [div_le_iff₀ hpos, mul_comm (netSought P j)
        (totalNetSought P)]
      exact mul_le_mul_of_nonneg_right hlt.le (hnet j)
  · by_cases h : totalNetSought P ≤ P.savings
    · have hsum : ∑ j : J, prorataAlloc P j
          = totalNetSought P := by
        apply Finset.sum_congr rfl
        intro j _
        unfold prorataAlloc
        rw [ite_eq_left h]
      rw [hsum, min_eq_right h]
    · have hlt : P.savings < totalNetSought P :=
        lt_of_not_ge h
      have hpos : 0 < totalNetSought P :=
        lt_of_le_of_lt hsav hlt
      have hsum : ∑ j : J, prorataAlloc P j = P.savings := by
        have hterm : ∀ j : J, prorataAlloc P j
            = P.savings * netSought P j
              / totalNetSought P := by
          intro j
          unfold prorataAlloc
          rw [ite_eq_right h]
        rw [Finset.sum_congr rfl (fun j _ => hterm j),
          ← Finset.sum_div, ← Finset.mul_sum,
          show (∑ j : J, netSought P j) = totalNetSought P
            from rfl,
          mul_div_assoc, div_self hpos.ne', mul_one]
      rw [hsum, min_eq_left hlt.le]
  · show prorataAlloc P j * netSought P k
      = prorataAlloc P k * netSought P j
    unfold prorataAlloc
    rw [ite_eq_right (not_le.mpr hlt), ite_eq_right (not_le.mpr hlt)]
    ring
  · show prorataAlloc P j = netSought P j
    unfold prorataAlloc
    rw [ite_eq_left hfit]

#print axioms ProductiveProjectPortfolioEquilibrium.prorata_equilibrium

/-- Priority rationing of the pool to a class `A`: the pool
split pro-rata inside `A`, nothing outside. This is the
priority rule of Stage 1207 `rationing_rule_incidence` with
projects in place of subscribers. -/
noncomputable def priorityAlloc {J : Type*} [Fintype J]
    [DecidableEq J] (P : ProjectPortfolio J) (A : Finset J)
    (j : J) : ℝ :=
  if j ∈ A then P.savings * netSought P j
      / ∑ i ∈ A, netSought P i
  else 0

#print axioms ProductiveProjectPortfolioEquilibrium.priorityAlloc

/-- **Priority rationing clears the pool, with incidence.**
When priority demand covers the pool, the priority allocation
is an equilibrium exhausting the pool (Stage 1207
`rationing_rule_incidence`): a non-priority project with
positive net demand receives nothing, while pro-rata rationing
of the same pool funds it positively and also exhausts the
pool. Same pool, same total, different incidence: the rule,
not clearing, decides who is funded. -/
theorem priority_equilibrium {J : Type*} [Fintype J]
    [DecidableEq J] {P : ProjectPortfolio J} {A : Finset J}
    {j0 : J} (hsav : 0 < P.savings)
    (hnet : ∀ j : J, 0 ≤ netSought P j)
    (hj0pos : 0 < netSought P j0) (hj0 : j0 ∉ A)
    (hA : P.savings ≤ ∑ i ∈ A, netSought P i) :
    ∃ E : PortfolioEquilibrium P,
      E.alloc = priorityAlloc P A ∧
      E.alloc j0 = 0 ∧
      0 < prorataAlloc P j0 ∧
      ∑ j : J, prorataAlloc P j = P.savings ∧
      ∀ j : J, j ∉ A → E.alloc j = 0 := by
  have hApos : 0 < ∑ i ∈ A, netSought P i :=
    lt_of_lt_of_le hsav hA
  have htotal_ge : P.savings ≤ totalNetSought P := by
    refine le_trans hA ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ A)
      (fun j _ _ => hnet j)
  have htotal_pos : 0 < ∑ i : J, netSought P i :=
    lt_of_lt_of_le hsav htotal_ge
  have hcited := EndogenousComputeSubscriptions.rationing_rule_incidence
    (ι := J) (cap := P.savings) (d := netSought P) (A := A)
    hsav htotal_pos hApos j0 hj0 hj0pos
  have hprorata_pos : 0 < prorataAlloc P j0 := by
    unfold prorataAlloc
    by_cases h : totalNetSought P ≤ P.savings
    · rw [ite_eq_left h]
      exact hj0pos
    · rw [ite_eq_right h]
      exact hcited.2.2.2.1
  have hprorata_total : ∑ j : J, prorataAlloc P j
      = P.savings := by
    by_cases h : totalNetSought P ≤ P.savings
    · have heq : totalNetSought P = P.savings :=
        le_antisymm h htotal_ge
      have hsum : ∑ j : J, prorataAlloc P j
          = totalNetSought P := by
        apply Finset.sum_congr rfl
        intro j _
        unfold prorataAlloc
        rw [ite_eq_left h]
      rw [hsum, heq]
    · have hterm : ∀ j : J, prorataAlloc P j
          = P.savings * netSought P j
            / ∑ k : J, netSought P k := by
        intro j
        unfold prorataAlloc
        rw [ite_eq_right h]
        rfl
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      exact hcited.1
  refine ⟨⟨priorityAlloc P A, fun j => ?_, fun j => ?_, ?_⟩,
    rfl, ?_, hprorata_pos, hprorata_total, fun j hj => ?_⟩
  · unfold priorityAlloc
    split_ifs with hjA
    · exact div_nonneg (mul_nonneg hsav.le (hnet j))
        hApos.le
    · exact le_rfl
  · unfold priorityAlloc
    split_ifs with hjA
    · rw [div_le_iff₀ hApos, mul_comm (netSought P j)
        (∑ i ∈ A, netSought P i)]
      exact mul_le_mul_of_nonneg_right hA (hnet j)
    · exact hnet j
  · rw [min_eq_left htotal_ge]
    show (∑ j : J, if j ∈ A then P.savings * netSought P j
        / ∑ i ∈ A, netSought P i else 0) = P.savings
    convert hcited.2.1 using 2 with j
    by_cases hj : j ∈ A <;> simp [hj]
  · show priorityAlloc P A j0 = 0
    unfold priorityAlloc
    rw [ite_eq_right hj0]
  · show priorityAlloc P A j = 0
    unfold priorityAlloc
    rw [ite_eq_right hj]

#print axioms ProductiveProjectPortfolioEquilibrium.priority_equilibrium

/-- **Payoff is bounded by funded capital.** Risk-adjusted
returns between `rmin` and `rmax` bound total payoff between
those multiples of total funded capital, which is the
exhausted pool or aggregate net demand, whichever binds, plus
aggregate retained cash. Rationing moves payoff only inside
these bounds; it cannot create funded capital. -/
theorem payoff_bounds {J : Type*} [Fintype J]
    {P : ProjectPortfolio J} {E : PortfolioEquilibrium P}
    {rmin : ℝ} {rmax : ℝ}
    (hret : ∀ j : J, 0 ≤ P.retained j)
    (hlo : ∀ j : J, rmin ≤ riskAdjustedReturn P j)
    (hhi : ∀ j : J, riskAdjustedReturn P j ≤ rmax) :
    rmin * (min P.savings (totalNetSought P)
        + ∑ j : J, P.retained j)
      ≤ payoff P E.alloc ∧
    payoff P E.alloc
      ≤ rmax * (min P.savings (totalNetSought P)
        + ∑ j : J, P.retained j) := by
  have hfunded : ∀ j : J, 0 ≤ E.alloc j + P.retained j :=
    fun j => add_nonneg (E.alloc_nonneg j) (hret j)
  have htotal : ∑ j : J, (E.alloc j + P.retained j)
      = min P.savings (totalNetSought P)
        + ∑ j : J, P.retained j := by
    rw [Finset.sum_add_distrib, E.total_eq_min]
  constructor
  · have hsum : ∑ j : J, rmin * (E.alloc j + P.retained j)
        ≤ payoff P E.alloc := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (hlo j) (hfunded j)
    rw [← Finset.mul_sum, htotal] at hsum
    exact hsum
  · have hsum : payoff P E.alloc
        ≤ ∑ j : J, rmax * (E.alloc j + P.retained j) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (hhi j) (hfunded j)
    rw [← Finset.mul_sum, htotal] at hsum
    exact hsum

#print axioms ProductiveProjectPortfolioEquilibrium.payoff_bounds

/-- **Issue proceeds compete for the same pool.** Each
project's subscriber cash is its pool allocation. Stage 1208
`proceeds_le_cash` bounds proceeds by that allocation project
by project, so aggregate proceeds fit inside the exhausted
pool. In the cash-limited regime at every project, Stage 1208
`cash_limited_discount` gives proceeds equal to the allocation
and aggregate proceeds exhaust the pool exactly: pricing the
issues higher raises nothing beyond the pool. -/
theorem issue_proceeds_compete {J : Type*} [Fintype J]
    {P : ProjectPortfolio J} {E : PortfolioEquilibrium P}
    (issue : J → ComputeEquityIssueClearing.EquityIssue)
    (hcash : ∀ j : J, (issue j).cash = E.alloc j)
    (hgi : ∀ j : J, 0 < (issue j).gi)
    (hlam : ∀ j : J, 0 < (issue j).lam) :
    (∀ j : J, ComputeEquityIssueClearing.proceeds (issue j)
        ≤ E.alloc j) ∧
    ∑ j : J, ComputeEquityIssueClearing.proceeds (issue j)
      ≤ min P.savings (totalNetSought P) ∧
    ((∀ j : J, (issue j).lam ≤ 1) →
      (∀ j : J, (issue j).cash
        < (issue j).lam * (issue j).gi
          * NoArbitrageIssue.pstar (issue j).V0
              (issue j).gi (issue j).lam) →
      (∀ j : J, ComputeEquityIssueClearing.proceeds (issue j)
          = E.alloc j) ∧
      ∑ j : J, ComputeEquityIssueClearing.proceeds (issue j)
        = min P.savings (totalNetSought P)) := by
  have hle : ∀ j : J,
      ComputeEquityIssueClearing.proceeds (issue j)
        ≤ E.alloc j := by
    intro j
    have h := ComputeEquityIssueClearing.proceeds_le_cash
      (issue j) (hgi j) (hlam j)
    rw [hcash j] at h
    exact h
  refine ⟨hle, ?_, fun hlam1 hshort => ⟨fun j => ?_, ?_⟩⟩
  · have hsum := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => hle j)
    rw [E.total_eq_min] at hsum
    exact hsum
  · have h := (ComputeEquityIssueClearing.cash_limited_discount
      (issue j) (hgi j) (hlam j) (hlam1 j)
      (hshort j)).2.2.2.2
    rw [hcash j] at h
    exact h
  · have heq : ∀ j : J,
        ComputeEquityIssueClearing.proceeds (issue j)
          = E.alloc j := by
      intro j
      have h := (ComputeEquityIssueClearing.cash_limited_discount
        (issue j) (hgi j) (hlam j) (hlam1 j)
        (hshort j)).2.2.2.2
      rw [hcash j] at h
      exact h
    rw [Finset.sum_congr rfl (fun j _ => heq j),
      E.total_eq_min]

#print axioms ProductiveProjectPortfolioEquilibrium.issue_proceeds_compete

/-- **Subscriptions compete through household shares.** Each
project has a Stage 1207 subscription market over the same
households with common saving; each household's allocation
shares across projects sum to at most one. Then subscribed
funds per project obey the Stage 1207 bound, aggregate
subscribed funds fit inside aggregate saving plus aggregate
retained cash however shares are split, clearing at every
project forces gross amounts sought inside the same bound, and
amounts sought beyond it leave some market uncleared. The
aggregate bound is proved directly from share adding-up, as
Stage 1207 states its bound one project at a time. -/
theorem subscription_competition {ι : Type*} {J : Type*}
    [Fintype ι] [Fintype J]
    (m : J → EndogenousComputeSubscriptions.SubscriptionMarket ι)
    (saving : ι → ℝ) (alpha : ι → ℝ)
    (halpha : ∑ i : ι, alpha i = 1)
    (hcommon : ∀ j : J, (m j).saving = saving)
    (hsav : ∀ i : ι, 0 ≤ saving i)
    (halloc_nonneg : ∀ j : J, ∀ i : ι, 0 ≤ (m j).alloc i)
    (hshare : ∀ i : ι, ∑ j : J, (m j).alloc i ≤ 1) :
    (∀ j : J,
      EndogenousComputeSubscriptions.subscribed (m j)
        ≤ (∑ i : ι, saving i) + (m j).retained) ∧
    ∑ j : J, EndogenousComputeSubscriptions.subscribed (m j)
      ≤ (∑ i : ι, saving i) + ∑ j : J, (m j).retained ∧
    ((∀ j : J,
        EndogenousComputeSubscriptions.Clears (m j)) →
      ∑ j : J, (m j).sought
        ≤ (∑ i : ι, saving i) + ∑ j : J, (m j).retained) ∧
    ((∑ i : ι, saving i) + ∑ j : J, (m j).retained
        < ∑ j : J, (m j).sought →
      ∃ j : J,
        ¬ EndogenousComputeSubscriptions.Clears (m j)) := by
  have halloc_le_one : ∀ j : J, ∀ i : ι,
      (m j).alloc i ≤ 1 := by
    intro j i
    refine le_trans ?_ (hshare i)
    exact Finset.single_le_sum
      (f := fun k : J => (m k).alloc i)
      (fun k _ => halloc_nonneg k i) (Finset.mem_univ j)
  have hper : ∀ j : J,
      EndogenousComputeSubscriptions.subscribed (m j)
        ≤ (∑ i : ι, saving i) + (m j).retained := by
    intro j
    have h := (EndogenousComputeSubscriptions.subscriptions_cannot_exceed_saving
      (ι := ι) (m j)
      (fun i : ι => by rw [hcommon j]; exact hsav i)
      (fun i : ι => halloc_le_one j i) alpha halpha).1
    rw [hcommon j] at h
    exact h
  have hsub_eq : ∀ j : J,
      EndogenousComputeSubscriptions.subscribed (m j)
        = (∑ i : ι, (m j).alloc i * saving i)
          + (m j).retained := by
    intro j
    unfold EndogenousComputeSubscriptions.subscribed
    rw [hcommon j]
  have hagg_eq : ∑ j : J,
        EndogenousComputeSubscriptions.subscribed (m j)
      = (∑ i : ι, (∑ j : J, (m j).alloc i) * saving i)
        + ∑ j : J, (m j).retained := by
    rw [Finset.sum_congr rfl (fun j _ => hsub_eq j),
      Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
  have hagg : ∑ j : J,
        EndogenousComputeSubscriptions.subscribed (m j)
      ≤ (∑ i : ι, saving i) + ∑ j : J, (m j).retained := by
    rw [hagg_eq]
    refine add_le_add ?_ le_rfl
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_right (hshare i) (hsav i)
    simpa using h
  have hclear_imp : (∀ j : J,
        EndogenousComputeSubscriptions.Clears (m j)) →
      ∑ j : J, (m j).sought
        ≤ (∑ i : ι, saving i) + ∑ j : J, (m j).retained := by
    intro hclear
    have heq : ∑ j : J, (m j).sought
        = ∑ j : J,
          EndogenousComputeSubscriptions.subscribed (m j) := by
      apply Finset.sum_congr rfl
      intro j _
      have h : EndogenousComputeSubscriptions.subscribed (m j)
          = (m j).sought := hclear j
      exact h.symm
    rw [heq]
    exact hagg
  refine ⟨hper, hagg, hclear_imp, fun hgt => ?_⟩
  by_contra hnot
  push Not at hnot
  have hle := hclear_imp hnot
  linarith

#print axioms ProductiveProjectPortfolioEquilibrium.subscription_competition

/-- **Stage 1216 clearing is the full-funding boundary.** A
clearing multi-project economy, with nonnegative household
allocations, gives an equilibrium allocation of aggregate
saving against net amounts sought in which every project is
funded in full; gross amounts sought sum to saving plus
retained cash; aggregate investment obeys the Stage 1216
aggregate funding identity; secondary trades add nothing; and
no positive top-up to aggregate compute investment is funded.
Competition and rationing begin where this clearing fails. -/
theorem multi_project_clearing_full_funding
    {ι : Type*} {J : Type*} [Fintype ι] [Fintype J]
    (e : MultiProjectComputePortfolioGE.MultiProjectGE ι J)
    (hclear : MultiProjectComputePortfolioGE.Clears e)
    (hsav : ∀ i : ι, 0 ≤ e.saving i)
    (hret : ∀ j : J, 0 ≤ e.retained j)
    (halloc_nonneg : ∀ i : ι, ∀ j : J, 0 ≤ e.alloc i j)
    (sec : ComputeSecondaryOwnershipMarket.SecondaryMarket ι)
    (htrade : ∑ i : ι, sec.trade i = 0)
    (r : J → ℝ) (risk : J → ℝ) :
    ∃ E : PortfolioEquilibrium
        ⟨∑ i : ι, e.saving i, e.sought, e.retained, r, risk⟩,
      E.alloc = (fun j : J => ∑ i : ι, e.alloc i j) ∧
      ∑ j : J, e.sought j
        = (∑ i : ι, e.saving i) + ∑ j : J, e.retained j ∧
      ∑ j : J, (e.invGoods j + e.invComputeCash j)
        = (∑ i : ι, e.saving i) + ∑ j : J, e.retained j ∧
      (∑ i : ι, sec.price * sec.trade i) = 0 ∧
      ∀ d : ℝ, 0 < d →
        ¬ FirmComputeInvestmentFunding.Funding
          (∑ i : ι, e.saving i) (∑ j : J, e.retained j)
          (∑ j : J, e.invGoods j)
          ((∑ j : J, e.invComputeCash j) + d) := by
  have hclear' := hclear
  obtain ⟨hsub, hhouse, hchan, -⟩ := hclear
  have halloc_total : ∑ j : J, (∑ i : ι, e.alloc i j)
      = ∑ i : ι, e.saving i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => hhouse i
  have hsought_total : ∑ j : J, e.sought j
      = (∑ i : ι, e.saving i) + ∑ j : J, e.retained j := by
    have h1 : ∑ j : J, e.sought j
        = ∑ j : J, e.subscribed j :=
      Finset.sum_congr rfl fun j _ => (hsub j).symm
    have h2 : ∑ j : J, e.subscribed j
        = ∑ j : J, ((∑ i : ι, e.alloc i j) + e.retained j) :=
      Finset.sum_congr rfl fun j _ => hchan j
    rw [h1, h2, Finset.sum_add_distrib, halloc_total]
  have hnet_total : totalNetSought
        (⟨∑ i : ι, e.saving i, e.sought, e.retained, r, risk⟩
          : ProjectPortfolio J)
      = ∑ i : ι, e.saving i := by
    show (∑ j : J, (e.sought j - e.retained j))
      = ∑ i : ι, e.saving i
    rw [Finset.sum_sub_distrib, hsought_total]
    ring
  have hagg := MultiProjectComputePortfolioGE.aggregate_funding_identity
    (ι := ι) (J := J) e hclear' hsav hret sec htrade
  refine ⟨⟨fun j : J => ∑ i : ι, e.alloc i j,
    fun j => Finset.sum_nonneg
      fun i _ => halloc_nonneg i j,
    fun j => ?_, ?_⟩, rfl, hsought_total, hagg.1,
    hagg.2.2.1, hagg.2.2.2⟩
  · show (∑ i : ι, e.alloc i j)
      ≤ e.sought j - e.retained j
    have h1 : e.subscribed j = e.sought j := hsub j
    have h2 : e.subscribed j
        = (∑ i : ι, e.alloc i j) + e.retained j := hchan j
    linarith
  · show (∑ j : J, ∑ i : ι, e.alloc i j)
      = min (∑ i : ι, e.saving i)
          (totalNetSought
            ⟨∑ i : ι, e.saving i, e.sought, e.retained,
              r, risk⟩)
    rw [halloc_total, hnet_total, min_self]

#print axioms ProductiveProjectPortfolioEquilibrium.multi_project_clearing_full_funding

/-- **The cited legs not used above, whole.** Stage 1208:
in the cash-short regime a higher valuation mark leaves
proceeds unchanged at subscriber cash; valuation marks do not
fund projects competing for the pool. Stage 1209: replacement
is funded at clearing exactly when its bill fits the funds
left after goods investment, with the shortfall priced and
the stock declining exactly when the shortfall is positive.
Cited as proved in their stages. -/
theorem cited_base_legs :
    (∀ (e : ComputeEquityIssueClearing.EquityIssue)
        (e' : ComputeEquityIssueClearing.EquityIssue),
      0 < e.gi → 0 < e.lam → e.lam ≤ 1 →
      e'.gi = e.gi → e'.lam = e.lam → e'.cash = e.cash →
      e.V0 < e'.V0 →
      e.cash < e.lam * e.gi
          * NoArbitrageIssue.pstar e.V0 e.gi e.lam →
      e'.cash < e'.lam * e'.gi
          * NoArbitrageIssue.pstar e'.V0 e'.gi e'.lam →
      ComputeEquityIssueClearing.proceeds e = e.cash ∧
      ComputeEquityIssueClearing.proceeds e' = e.cash ∧
      ComputeEquityIssueClearing.proceeds e'
        = ComputeEquityIssueClearing.proceeds e ∧
      ComputeEquityIssueClearing.proceeds e ≤ e.cash) ∧
    (∀ (f : ComputeInvestmentFundingClearing.FundingClearing)
        (Kc : ℕ → ℝ) (I : ℕ → ℝ) (dW : ℕ → ℝ) (dR : ℕ → ℝ)
        (dO : ℕ → ℝ) (q : ℝ) (t : ℕ),
      f.invComputeCash = q * I t →
      (∀ s : ℕ, Kc (s + 1)
        = (1 - (dW s + dR s + dO s)) * Kc s + I s) →
      (FirmComputeInvestmentFunding.Fundable f.savings
          f.retained f.invGoods
          (q * ComputeReplacementPolicy.required Kc dW dR dO t)
        ↔ q * ComputeReplacementPolicy.required Kc dW dR dO t
          ≤ f.savings + f.retained - f.invGoods) ∧
      q * ComputeReplacementPolicy.required Kc dW dR dO t
          - (f.savings + f.retained - f.invGoods)
        = q * ComputeReplacementPolicy.shortfall Kc I dW dR dO t ∧
      (Kc (t + 1) = Kc t
        ↔ I t = ComputeReplacementPolicy.required Kc dW dR dO t) ∧
      (Kc (t + 1) < Kc t
        ↔ 0 < ComputeReplacementPolicy.shortfall
            Kc I dW dR dO t)) := by
  refine ⟨?_, ?_⟩
  · intro e e' hgi hlam hlam1 hgi' hlam' hcash' hV hshort
      hshort'
    exact ComputeEquityIssueClearing.issue_price_not_funding
      e e' hgi hlam hlam1 hgi' hlam' hcash' hV hshort hshort'
  · intro f Kc I dW dR dO q t hcompute hpath
    exact ComputeInvestmentFundingClearing.replacement_funded_at_clearing
      f Kc I dW dR dO q t hcompute hpath

#print axioms ProductiveProjectPortfolioEquilibrium.cited_base_legs

/-- **NEGATIVE: individual feasibility is not joint
feasibility.** Every project's net demand fits inside the pool
on its own, yet aggregate net demand exceeds the pool. Then
every allocation bounded by the pool leaves some project
strictly short of its net demand, and every equilibrium has
positive total shortfall exactly equal to excess net demand.
Checking projects one at a time against the pool overstates
what the pool can fund. -/
theorem individual_feasibility_not_joint_NEGATIVE
    {J : Type*} [Fintype J] {P : ProjectPortfolio J}
    (hnet : ∀ j : J, 0 ≤ netSought P j)
    (_hindividual : ∀ j : J, netSought P j ≤ P.savings)
    (hexcess : P.savings < totalNetSought P) :
    (∀ alloc : J → ℝ,
      ∑ j : J, alloc j ≤ P.savings →
      ∃ j : J, alloc j < netSought P j) ∧
    ∀ E : PortfolioEquilibrium P,
      0 < ∑ j : J, shortfall P E.alloc j ∧
      ∑ j : J, shortfall P E.alloc j
        = totalNetSought P - P.savings ∧
      ∃ j : J, 0 < shortfall P E.alloc j := by
  refine ⟨fun alloc htotal => ?_, fun E => ?_⟩
  · by_contra hnot
    push Not at hnot
    have hsum : totalNetSought P ≤ ∑ j : J, alloc j :=
      Finset.sum_le_sum fun j _ => hnot j
    linarith
  · have hexh := equilibrium_exhaustion (P := P) (E := E) hnet
    have hshort := (hexh.2.1 hexcess.le).2
    refine ⟨by rw [hshort]; linarith, hshort, ?_⟩
    by_contra hnot
    push Not at hnot
    have hsum_nonpos : ∑ j : J, shortfall P E.alloc j ≤ 0 :=
      Finset.sum_nonpos fun j _ => hnot j
    rw [hshort] at hsum_nonpos
    linarith

#print axioms ProductiveProjectPortfolioEquilibrium.individual_feasibility_not_joint_NEGATIVE

/-- Two symmetric projects each seeking a pool of size `S`,
with risk-adjusted returns `rk` and `rl` and no retained cash
or risk premium. -/
noncomputable def symmetricPortfolio (S : ℝ) (rk : ℝ)
    (rl : ℝ) : ProjectPortfolio (Fin 2) where
  savings := S
  sought := fun _ : Fin 2 => S
  retained := fun _ : Fin 2 => 0
  returnRate := ![rk, rl]
  riskPremium := fun _ : Fin 2 => 0

#print axioms ProductiveProjectPortfolioEquilibrium.symmetricPortfolio

/-- **NEGATIVE: priority can starve the higher-return
project.** Two projects each seek the whole pool; the first,
priority project has the lower risk-adjusted return. Funding
the priority project in full and funding the other project in
full are both equilibria exhausting the pool, priority leaves
the higher-return project with nothing against positive net
demand, and priority payoff is strictly lower. Clearing pins
the total funded, not which project deserves it; the priority
rule is an institutional choice with a return cost. -/
theorem priority_starves_higher_return_NEGATIVE
    (S : ℝ) (rk : ℝ) (rl : ℝ)
    (hS : 0 < S) (hr : rk < rl) :
    ∃ (E : PortfolioEquilibrium (symmetricPortfolio S rk rl))
      (F : PortfolioEquilibrium (symmetricPortfolio S rk rl)),
      E.alloc = ![S, 0] ∧ F.alloc = ![0, S] ∧
      E.alloc 1 = 0 ∧
      netSought (symmetricPortfolio S rk rl) 1 = S ∧
      payoff (symmetricPortfolio S rk rl) E.alloc = rk * S ∧
      payoff (symmetricPortfolio S rk rl) F.alloc = rl * S ∧
      payoff (symmetricPortfolio S rk rl) E.alloc
        < payoff (symmetricPortfolio S rk rl) F.alloc := by
  have hnet : ∀ j : Fin 2,
      netSought (symmetricPortfolio S rk rl) j = S := by
    intro j
    unfold netSought symmetricPortfolio
    simp
  have htotal : totalNetSought (symmetricPortfolio S rk rl)
      = S + S := by
    unfold totalNetSought
    rw [Fin.sum_univ_two, hnet 0, hnet 1]
  have hmin : min S (S + S) = S :=
    min_eq_left (by linarith)
  refine ⟨⟨![S, 0], ?_, ?_, ?_⟩, ⟨![0, S], ?_, ?_, ?_⟩,
    rfl, rfl, by simp, hnet 1, ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    constructor <;> simp [hS.le]
  · rw [Fin.forall_fin_two]
    constructor
    · rw [hnet 0]; simp
    · rw [hnet 1]; simp [hS.le]
  · rw [Fin.sum_univ_two, htotal]
    simp [symmetricPortfolio, hmin]
  · rw [Fin.forall_fin_two]
    constructor <;> simp [hS.le]
  · rw [Fin.forall_fin_two]
    constructor
    · rw [hnet 0]; simp [hS.le]
    · rw [hnet 1]; simp
  · rw [Fin.sum_univ_two, htotal]
    simp [symmetricPortfolio, hmin]
  · unfold payoff riskAdjustedReturn symmetricPortfolio
    rw [Fin.sum_univ_two]
    simp
  · unfold payoff riskAdjustedReturn symmetricPortfolio
    rw [Fin.sum_univ_two]
    simp
  · have hE : payoff (symmetricPortfolio S rk rl) ![S, 0]
        = rk * S := by
      unfold payoff riskAdjustedReturn symmetricPortfolio
      rw [Fin.sum_univ_two]
      simp
    have hF : payoff (symmetricPortfolio S rk rl) ![0, S]
        = rl * S := by
      unfold payoff riskAdjustedReturn symmetricPortfolio
      rw [Fin.sum_univ_two]
      simp
    rw [hE, hF]
    exact mul_lt_mul_of_pos_right hr hS

#print axioms ProductiveProjectPortfolioEquilibrium.priority_starves_higher_return_NEGATIVE

/-- The witness portfolio: pool `2`; gross sought `3, 2`;
retained `1, 0`, so net sought `2, 2`; gross returns `2, 3`
less risk premia `1, 1`, so risk-adjusted returns `1, 2`. -/
noncomputable def witnessPortfolio : ProjectPortfolio (Fin 2)
    where
  savings := 2
  sought := ![3, 2]
  retained := ![1, 0]
  returnRate := ![2, 3]
  riskPremium := ![1, 1]

#print axioms ProductiveProjectPortfolioEquilibrium.witnessPortfolio

/-- The witness subscription markets: one household with
saving `2` splitting allocation shares equally across the two
projects, retained cash as in the witness portfolio, and
amounts sought equal to pro-rata funded capital `2, 1`. -/
noncomputable def witnessMarket (j : Fin 2) :
    EndogenousComputeSubscriptions.SubscriptionMarket (Fin 1)
    where
  saving := fun _ : Fin 1 => 2
  alloc := fun _ : Fin 1 => 1 / 2
  retained := witnessPortfolio.retained j
  sought := ![2, 1] j

#print axioms ProductiveProjectPortfolioEquilibrium.witnessMarket

/-- **Non-vacuity witness, two competing projects.** Pool
`2`, net sought `2, 2`: each project individually fits the
pool and jointly they exceed it. Pro-rata allocates `1, 1`
with total shortfall `2` and payoff `4`; priority to the
first project allocates `2, 0` with payoff `3`, starving the
higher-return second project. Issue proceeds against pro-rata
cash fit inside the pool, and the witness subscription markets
subscribe `3` in total, exactly aggregate saving plus retained
cash. Every headline hypothesis holds at these numbers. -/
theorem witness_two_projects :
    ∃ (E : PortfolioEquilibrium witnessPortfolio)
      (F : PortfolioEquilibrium witnessPortfolio),
      E.alloc = prorataAlloc witnessPortfolio ∧
      E.alloc 0 = 1 ∧ E.alloc 1 = 1 ∧
      ∑ j : Fin 2, shortfall witnessPortfolio E.alloc j = 2 ∧
      payoff witnessPortfolio E.alloc = 4 ∧
      F.alloc = priorityAlloc witnessPortfolio {0} ∧
      F.alloc 0 = 2 ∧ F.alloc 1 = 0 ∧
      payoff witnessPortfolio F.alloc = 3 ∧
      payoff witnessPortfolio F.alloc
        < payoff witnessPortfolio E.alloc ∧
      (∀ j : Fin 2,
        netSought witnessPortfolio j ≤ witnessPortfolio.savings) ∧
      witnessPortfolio.savings
        < totalNetSought witnessPortfolio ∧
      ∑ j : Fin 2, ComputeEquityIssueClearing.proceeds
          ((fun _ : Fin 2 =>
            (⟨2, 1, 1, 1⟩ :
              ComputeEquityIssueClearing.EquityIssue)) j)
        ≤ 2 ∧
      ∑ j : Fin 2,
          EndogenousComputeSubscriptions.subscribed
            (witnessMarket j) = 3 ∧
      ∑ j : Fin 2,
          EndogenousComputeSubscriptions.subscribed
            (witnessMarket j)
        ≤ (∑ _i : Fin 1, (2 : ℝ))
          + ∑ j : Fin 2, (witnessMarket j).retained := by
  have hnet0 : netSought witnessPortfolio 0 = 2 := by
    norm_num [witnessPortfolio, netSought]
  have hnet1 : netSought witnessPortfolio 1 = 2 := by
    norm_num [witnessPortfolio, netSought]
  have hnet : ∀ j : Fin 2, 0 ≤ netSought witnessPortfolio j := by
    rw [Fin.forall_fin_two]
    constructor <;>
      norm_num [witnessPortfolio, netSought,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
  have htotal : totalNetSought witnessPortfolio = 4 := by
    unfold totalNetSought
    rw [Fin.sum_univ_two, hnet0, hnet1]
    norm_num
  have hsav : (0 : ℝ) ≤ witnessPortfolio.savings := by
    norm_num [witnessPortfolio]
  obtain ⟨E, hEalloc, -, -⟩ := prorata_equilibrium
    (P := witnessPortfolio) hsav hnet
  have hE0 : E.alloc 0 = 1 := by
    rw [hEalloc]
    unfold prorataAlloc
    rw [ite_eq_right (by rw [htotal]; norm_num [witnessPortfolio]),
      hnet0, htotal]
    norm_num [witnessPortfolio]
  have hE1 : E.alloc 1 = 1 := by
    rw [hEalloc]
    unfold prorataAlloc
    rw [ite_eq_right (by rw [htotal]; norm_num [witnessPortfolio]),
      hnet1, htotal]
    norm_num [witnessPortfolio]
  have hshort : ∑ j : Fin 2,
      shortfall witnessPortfolio E.alloc j = 2 := by
    have h := (equilibrium_exhaustion (P := witnessPortfolio)
      (E := E) hnet).2.2.1
    rw [htotal] at h
    have hmax : max (4 - witnessPortfolio.savings) 0 = 2 := by
      norm_num [witnessPortfolio]
    rw [hmax] at h
    exact h
  have hpayE : payoff witnessPortfolio E.alloc = 4 := by
    unfold payoff riskAdjustedReturn
    rw [Fin.sum_univ_two, hE0, hE1]
    norm_num [witnessPortfolio, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
  obtain ⟨F, hFalloc, hF1, -, -, -⟩ := priority_equilibrium
    (P := witnessPortfolio) (A := {0}) (j0 := 1)
    (by norm_num [witnessPortfolio]) hnet
    (by rw [hnet1]; norm_num)
    (by simp)
    (by rw [Finset.sum_singleton, hnet0]; norm_num [witnessPortfolio])
  have hF0 : F.alloc 0 = 2 := by
    rw [hFalloc]
    unfold priorityAlloc
    rw [ite_eq_left (by simp), Finset.sum_singleton, hnet0]
    norm_num [witnessPortfolio]
  have hpayF : payoff witnessPortfolio F.alloc = 3 := by
    unfold payoff riskAdjustedReturn
    rw [Fin.sum_univ_two, hF0, hF1]
    norm_num [witnessPortfolio, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
  have hissue := (issue_proceeds_compete (P := witnessPortfolio)
    (E := E)
    (fun _ : Fin 2 =>
      (⟨2, 1, 1, 1⟩ : ComputeEquityIssueClearing.EquityIssue))
    (by rw [Fin.forall_fin_two]; exact ⟨by simp [hE0], by simp [hE1]⟩)
    (fun j : Fin 2 => by norm_num)
    (fun j : Fin 2 => by norm_num)).2.1
  rw [htotal] at hissue
  have hmin : min witnessPortfolio.savings 4 = 2 := by
    norm_num [witnessPortfolio]
  rw [hmin] at hissue
  have hsub_bound := (subscription_competition
    (ι := Fin 1) (J := Fin 2) witnessMarket
    (fun _ : Fin 1 => 2) (fun _ : Fin 1 => 1)
    (by simp)
    (fun j : Fin 2 => rfl)
    (fun i : Fin 1 => by norm_num)
    (fun j : Fin 2 => fun i : Fin 1 => by
      norm_num [witnessMarket])
    (fun i : Fin 1 => by
      norm_num [Fin.sum_univ_two, witnessMarket])).2.1
  have hsub_total : ∑ j : Fin 2,
        EndogenousComputeSubscriptions.subscribed
          (witnessMarket j) = 3 := by
    norm_num [Fin.sum_univ_two, Fin.sum_univ_one,
      witnessMarket, witnessPortfolio,
      EndogenousComputeSubscriptions.subscribed]
  refine ⟨E, F, hEalloc, hE0, hE1, hshort, hpayE, hFalloc,
    hF0, hF1, hpayF, by rw [hpayF, hpayE]; norm_num,
    by rw [Fin.forall_fin_two]; constructor <;>
        norm_num [witnessPortfolio, netSought,
          Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons],
    by rw [htotal]; norm_num [witnessPortfolio],
    hissue, hsub_total, hsub_bound⟩

#print axioms ProductiveProjectPortfolioEquilibrium.witness_two_projects

end ProductiveProjectPortfolioEquilibrium
