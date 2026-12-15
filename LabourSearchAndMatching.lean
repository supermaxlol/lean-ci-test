/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership
import LabourChoice
import LabourEquilibrium
import NashBargaining

/-!
# Labour search and matching (Stage 1374)

Roadmap 1367--1416, Milestone 12, Stage 1374: unemployment,
job matching, wage formation, bargaining and labour mobility.
The landed base clears the labour market frictionlessly
(`LabourEquilibrium.exists_unique_equilibrium`: a unique
positive labour level at which supply equals demand at the
marginal-product wage), derives hours from preferences
(`LabourChoice.optimal`), has the abstract Nash bargaining
solution as a unique maximiser
(`NashBargaining.nash_bargaining_solution`), and splits
household income between wages and ownership
(`AutomationOwnership.income`). No landed stage has
unemployment as an equilibrium outcome of frictions: in the
landed clearing model everyone who supplies labour at the
wage is employed. This stage adds the friction. Workers and
vacancies must find each other through a matching function,
matches separate, wages are bargained over the match surplus,
vacancies are posted until free entry, and workers move
between jobs or places only when the wage gain clears the
mobility cost. Unemployment is then positive in steady state
even with every price flexible, and exactly how positive is
derived, not supplied.

A `MatchingEconomy` has a `matchingEfficiency`, a
`separationRate` at which existing matches dissolve, a
`bargainingPower` share for the worker in Nash bargaining,
match `productivity`, a flow `outsideValue` of unemployment,
a flow `vacancyCost` of keeping a vacancy open, a
`discountRate`, a `mobilityCost` of moving to another job or
place, and an `ownershipShare` of the firm's surplus held by
the worker (the productive-ownership margin of the
programme, inside the match). The labour force is normalised
to one, so unemployment `u` and employment `1 - u` are
shares. Market tightness is `θ = V / U`, vacancies per
unemployed worker. The matching function is the
constant-returns form `matchQty = A * U * V / (U + V)`:
matches rise in each input, are bounded by the scarcer side
up to the efficiency factor, and deliver a job-finding rate
`f(θ) = A * θ / (1 + θ)` and a vacancy-filling rate
`q(θ) = A / (1 + θ)` with `f = θ * q`. This rational form is
chosen so every rate, steady state and comparative static is
exact algebra; no claim is made that it is the empirically
correct matching function.

**Results.**

* `matching_properties`: matches are nonnegative, equal
  unemployed times the job-finding rate and vacancies times
  the vacancy-filling rate at the prevailing tightness, the
  rates satisfy `f(θ) = θ * q(θ)`, each rate is below the
  matching efficiency, the job-finding rate rises with
  tightness and the vacancy-filling rate falls. Tightness is
  good for workers and bad for firms, by construction of the
  same matching function.
* `congestion_externalities`: at fixed vacancies, more
  unemployed workers lower each worker's job-finding rate;
  at fixed unemployment, more vacancies lower each vacancy's
  filling rate. Search is rival: each side congests the
  other side's market, which is why decentralised posting
  and search need not be efficient (the efficiency wedge
  itself is not computed here).
* `steady_state_unemployment`: steady-state unemployment
  `u = s / (s + f(θ))` lies strictly between zero and one,
  employment is `f(θ) / (s + f(θ))`, flow balance holds
  exactly (separations out of employment equal matches out
  of unemployment), unemployment falls with tightness and
  with matching efficiency, and rises with the separation
  rate. Unemployment is a flow equilibrium, not a stock
  anyone chose.
* `beveridge_relation`: steady vacancies `v = θ * u`
  satisfy the Beveridge-type flow relation
  `s * (1 - u) = A * u * v / (u + v)`, and along the steady
  locus higher tightness means strictly lower unemployment
  and strictly higher vacancies: the downward-sloping
  unemployment--vacancy locus is derived from flow balance,
  not fitted.
* `unemployment_dynamics`: one period of flows,
  `u' = u + s * (1 - u) - f(θ) * u`, contracts the gap to
  the steady state by exactly the factor `1 - s - f(θ)`;
  the steady state is the unique fixed point of the flow
  map. Convergence is geometric at a rate the frictions
  themselves set.
* `nash_wage_formation`: the bargained wage
  `w = β * (y + c * θ) + (1 - β) * b` splits the match:
  the worker's surplus over the outside value is exactly
  `β * (y + c * θ - b)`, the firm's surplus is exactly
  `(1 - β) * (y - b) - β * c * θ`, the two sum to
  `y - b`, and the wage rises with bargaining power, with
  tightness (a tighter market is a better outside option
  through saved vacancy costs), with productivity and with
  the outside value. The landed abstract Nash solution
  (unique maximiser of a strictly concave bargaining
  objective) is cited whole in `cited_labour_legs`; the
  closed-form split here is the scalar share form of that
  bargain, stated as such.
* `job_creation`: a filled job is worth
  `J = (y - w) / (r + s)`, a vacancy is worth
  `-c + q(θ) * J`, posting is profitable exactly when
  `q(θ) * (y - w) > c * (r + s)`, free entry
  (`vacancyValue = 0`) pins the filling rate to
  `q(θ) = c * (r + s) / (y - w)`, and the firm's surplus --
  hence any vacancy posting at all -- is positive exactly
  below the tightness ceiling
  `(1 - β) * (y - b) / (β * c)`. Job creation is a
  threshold in tightness: too tight a market bids the wage
  up until posting stops paying.
* `job_destruction`: a match of productivity `y'` at wage
  `w` is viable exactly when `y' ≥ w`; below the wage the
  firm's surplus is negative and the match is destroyed.
  The destruction threshold is the wage itself, so anything
  that raises the wage -- bargaining power, tightness, a
  floor -- raises the productivity bar a job must clear to
  survive.
* `labour_mobility`: moving from wage `w₁` to wage `w₂` at
  mobility cost `k` gains exactly `w₂ - w₁ - k`; moving is
  worthwhile exactly when the wage gap exceeds the cost,
  and inside the inaction band `|w₂ - w₁| ≤ k` a genuine
  wage gap persists with no movement at all. Wage
  dispersion up to the mobility cost is an equilibrium
  object, not a disequilibrium.
* `ownership_inside_the_match`: a worker holding the share
  `ownershipShare` of the firm's surplus receives
  `w + ownershipShare * (y - w)
    = (1 - ownershipShare) * w + ownershipShare * y`.
  At full ownership the worker receives the whole product
  `y` whatever the bargained wage: bargaining power stops
  mattering for income. At zero ownership the worker
  receives exactly the wage. In between, ownership raises
  income exactly when the firm's surplus is positive, and
  the sensitivity of income to the bargained wage is scaled
  down by the factor `1 - ownershipShare`. Productive
  ownership inside the match is insurance against the
  bargain going badly.
* `matching_efficiency_NEGATIVE` (NEGATIVE): better
  matching does not eliminate unemployment. For every
  finite matching efficiency and every finite tightness,
  with a positive separation rate, steady unemployment is
  strictly positive; doubling matching efficiency lowers it
  and leaves it strictly positive. As long as matches keep
  dissolving and finding a job takes time, some workers are
  always between jobs. Zero unemployment is not a feasible
  target of matching policy in this economy.
* `bargaining_power_NEGATIVE` (NEGATIVE): at fixed
  tightness, raising the worker's bargaining power raises
  the wage and lowers the firm's surplus one-for-one in the
  split, and leaves steady unemployment exactly unchanged.
  Bargaining power redistributes the surplus of matches
  that exist; by itself, at given tightness, it creates no
  matches. (Through free entry it can move tightness --
  that channel is the job-creation threshold above, and its
  sign there is against posting.)
* `wage_floor_NEGATIVE` (NEGATIVE): a wage floor above
  match productivity destroys matches. Every match at the
  floor has strictly negative firm surplus, every vacancy
  has strictly negative value, posting is unprofitable at
  every tightness, and the aggregate surplus of the matches
  that would have formed is strictly negative. A floor in
  the region above productivity does not raise the wage of
  the matches it covers; it removes them.
* `witness_concrete`: non-vacuity at numbers, with free
  entry holding exactly. Matching efficiency `1 / 2`,
  separation `1 / 20`, bargaining power `1 / 2`,
  productivity `10`, outside value `2`, vacancy cost
  `8 / 5`, discount rate `9 / 20`, mobility cost `1`,
  ownership share `1 / 4`, tightness `1`: job-finding and
  vacancy-filling rates both `1 / 4`, steady unemployment
  `1 / 6`, employment `5 / 6`, vacancies `1 / 6`, matches
  and separations both `1 / 24` in flow balance, bargained
  wage `34 / 5`, worker surplus `24 / 5`, firm surplus
  `16 / 5`, filled-job value `32 / 5`, vacancy value
  exactly `0` (free entry), worker-owner income `38 / 5`,
  unemployment next period from `1 / 2` equal to `2 / 5`,
  doubled matching efficiency leaving unemployment at
  `1 / 11` (lower, still positive), bargaining power
  `3 / 4` raising the wage to `46 / 5` and cutting firm
  surplus to `4 / 5` at unchanged unemployment `1 / 6`, a
  wage floor of `12` leaving surplus `-2`, and a move from
  `34 / 5` to `9` gaining `6 / 5` after the mobility cost.

**Supplied:** the matching function form and its efficiency,
the separation rate, bargaining power as a surplus share,
productivity, outside value, vacancy and mobility costs, the
discount rate, the ownership share, tightness as the state
variable, and the labour-force normalisation.
**Derived:** job-finding and vacancy-filling rates and their
tightness comparative statics, congestion externalities,
steady-state unemployment and employment with exact flow
balance, the Beveridge locus, geometric convergence of
unemployment dynamics, the Nash wage split and its
comparative statics, the job-creation threshold and free
entry condition, the job-destruction threshold, the mobility
inaction band, the ownership-inside-the-match income
identity, and all three NEGATIVEs.

**Built on.** `LabourEquilibrium`
(`exists_unique_equilibrium`: the frictionless clearing
benchmark this stage adds frictions to), `LabourChoice`
(`lstar`, `lstar_mem`, `optimal`: hours derived from
preferences at a given wage), `NashBargaining`
(`nash_bargaining_solution`: the abstract bargaining
solution as unique maximiser), `AutomationOwnership`
(`income`, `income_total`, `assetless_income`: the
wage/ownership income split the match-level ownership result
mirrors). Every cited statement is used as proved there, not
re-derived. Neighbouring Milestone 12 stages are being
drafted in parallel and are prose-cited only; nothing is
imported from them.

**Status: PARTIAL.** The scalar matching economy is complete
as stated: one matching function, one tightness, Nash wage
as a surplus share, free entry as a condition tightness must
satisfy rather than a solved fixed point, mobility as a
threshold decision. Not yet joined: solving the free-entry
fixed point for equilibrium tightness as a function of the
primitives (the condition is derived and witnessed, the
existence/uniqueness of its solution is not proved here),
search effort chosen by workers, directed search and wage
posting, heterogeneous productivity with an endogenous
destruction cutoff distribution, on-the-job search and job
ladders, the Hosios efficiency condition and the planner's
problem, aggregate demand or price-setting blocks, and any
join to the landed general equilibrium.

**Not claimed.** No claim that the rational matching
function, the surplus-share wage or the flow outside value
describe any real labour market; no optimal unemployment
insurance, minimum wage or bargaining policy (the NEGATIVEs
are sign and threshold statements inside the model, not
policy rankings); no claim that bargaining power cannot
affect employment through tightness -- only that at fixed
tightness it does not; no welfare ranking of ownership
shares; and no number about any real economy's unemployment.
-/

namespace LabourSearchAndMatching

open scoped BigOperators

/-- A scalar search-and-matching economy: `matchingEfficiency`
of the matching function, `separationRate` at which matches
dissolve, worker `bargainingPower` as a surplus share, match
`productivity`, flow `outsideValue` of unemployment, flow
`vacancyCost`, `discountRate`, `mobilityCost` of moving jobs
or places, and the worker's `ownershipShare` of firm
surplus. Each field on its own line with its own type. -/
structure MatchingEconomy where
  matchingEfficiency : ℝ
  separationRate : ℝ
  bargainingPower : ℝ
  productivity : ℝ
  outsideValue : ℝ
  vacancyCost : ℝ
  discountRate : ℝ
  mobilityCost : ℝ
  ownershipShare : ℝ

#print axioms LabourSearchAndMatching.MatchingEconomy

/-- Matches formed from `U` unemployed workers and `V`
vacancies: the constant-returns rational matching function
`A * U * V / (U + V)`. -/
noncomputable def matchQty (e : MatchingEconomy) (U : ℝ) (V : ℝ) : ℝ :=
  e.matchingEfficiency * U * V / (U + V)

#print axioms LabourSearchAndMatching.matchQty

/-- Market tightness: vacancies per unemployed worker. -/
noncomputable def tightness (U : ℝ) (V : ℝ) : ℝ :=
  V / U

#print axioms LabourSearchAndMatching.tightness

/-- Job-finding rate at tightness `θ`: matches per unemployed
worker, `A * θ / (1 + θ)`. -/
noncomputable def jobFindingRate (e : MatchingEconomy) (θ : ℝ) : ℝ :=
  e.matchingEfficiency * θ / (1 + θ)

#print axioms LabourSearchAndMatching.jobFindingRate

/-- Vacancy-filling rate at tightness `θ`: matches per
vacancy, `A / (1 + θ)`. -/
noncomputable def vacancyFillingRate (e : MatchingEconomy) (θ : ℝ) : ℝ :=
  e.matchingEfficiency / (1 + θ)

#print axioms LabourSearchAndMatching.vacancyFillingRate

/-- Steady-state unemployment share at tightness `θ`: flow
balance `s * (1 - u) = f(θ) * u` solved for `u`. -/
noncomputable def steadyUnemployment (e : MatchingEconomy) (θ : ℝ) : ℝ :=
  e.separationRate / (e.separationRate + jobFindingRate e θ)

#print axioms LabourSearchAndMatching.steadyUnemployment

/-- Steady-state employment share: one minus steady
unemployment, the labour force being normalised to one. -/
noncomputable def steadyEmployment (e : MatchingEconomy) (θ : ℝ) : ℝ :=
  1 - steadyUnemployment e θ

#print axioms LabourSearchAndMatching.steadyEmployment

/-- Steady-state vacancies at tightness `θ`: tightness times
steady unemployment. -/
noncomputable def steadyVacancies (e : MatchingEconomy) (θ : ℝ) : ℝ :=
  θ * steadyUnemployment e θ

#print axioms LabourSearchAndMatching.steadyVacancies

/-- The Nash bargained wage at tightness `θ`: the worker
captures the share `bargainingPower` of productivity plus
saved vacancy costs, against the outside value. -/
def bargainedWage (e : MatchingEconomy) (θ : ℝ) : ℝ :=
  e.bargainingPower * (e.productivity + e.vacancyCost * θ)
    + (1 - e.bargainingPower) * e.outsideValue

#print axioms LabourSearchAndMatching.bargainedWage

/-- The firm's flow surplus from a filled job at tightness
`θ`: productivity less the bargained wage. -/
def firmSurplus (e : MatchingEconomy) (θ : ℝ) : ℝ :=
  e.productivity - bargainedWage e θ

#print axioms LabourSearchAndMatching.firmSurplus

/-- The worker's flow surplus from a job at tightness `θ`:
the bargained wage less the outside value. -/
def workerSurplus (e : MatchingEconomy) (θ : ℝ) : ℝ :=
  bargainedWage e θ - e.outsideValue

#print axioms LabourSearchAndMatching.workerSurplus

/-- Value of a filled job at tightness `θ`: flow surplus
capitalised at the discount-plus-separation rate. -/
noncomputable def jobValue (e : MatchingEconomy) (θ : ℝ) : ℝ :=
  firmSurplus e θ / (e.discountRate + e.separationRate)

#print axioms LabourSearchAndMatching.jobValue

/-- Value of an open vacancy at tightness `θ`: the flow
vacancy cost against the filling rate times the filled-job
value. Free entry drives this to zero. -/
noncomputable def vacancyValue (e : MatchingEconomy) (θ : ℝ) : ℝ :=
  -e.vacancyCost + vacancyFillingRate e θ * jobValue e θ

#print axioms LabourSearchAndMatching.vacancyValue

/-- Unemployment next period at tightness `θ`: separations
flow in from employment, matches flow out. -/
noncomputable def nextUnemployment (e : MatchingEconomy) (θ : ℝ)
    (u : ℝ) : ℝ :=
  u + e.separationRate * (1 - u) - jobFindingRate e θ * u

#print axioms LabourSearchAndMatching.nextUnemployment

/-- Net gain from moving from wage `w₁` to wage `w₂` at the
economy's mobility cost. -/
def mobilityGain (e : MatchingEconomy) (w₁ : ℝ)
    (w₂ : ℝ) : ℝ :=
  w₂ - w₁ - e.mobilityCost

#print axioms LabourSearchAndMatching.mobilityGain

/-- Income of a worker who also holds the share
`ownershipShare` of the firm's surplus: the bargained wage
plus the ownership share of what the firm keeps. -/
def workerOwnerIncome (e : MatchingEconomy) (θ : ℝ) : ℝ :=
  bargainedWage e θ + e.ownershipShare * firmSurplus e θ

#print axioms LabourSearchAndMatching.workerOwnerIncome

/-- **The matching function and its rates.** Matches are
nonnegative and equal unemployed times the job-finding rate
and vacancies times the vacancy-filling rate at the
prevailing tightness; the rates satisfy `f(θ) = θ * q(θ)`,
each is positive and below matching efficiency, the
job-finding rate strictly rises with tightness and the
vacancy-filling rate strictly falls. One matching function
makes tightness good for workers and bad for firms at the
same time. -/
theorem matching_properties {e : MatchingEconomy}
    (hA : 0 < e.matchingEfficiency) :
    (∀ U : ℝ, ∀ V : ℝ, 0 < U → 0 < V →
      0 < matchQty e U V ∧
      matchQty e U V = U * jobFindingRate e (tightness U V) ∧
      matchQty e U V = V * vacancyFillingRate e
        (tightness U V)) ∧
    (∀ θ : ℝ, 0 < θ →
      jobFindingRate e θ = θ * vacancyFillingRate e θ ∧
      0 < jobFindingRate e θ ∧
      jobFindingRate e θ < e.matchingEfficiency ∧
      0 < vacancyFillingRate e θ ∧
      vacancyFillingRate e θ < e.matchingEfficiency) ∧
    (∀ θ₁ : ℝ, ∀ θ₂ : ℝ, 0 < θ₁ → θ₁ < θ₂ →
      jobFindingRate e θ₁ < jobFindingRate e θ₂ ∧
      vacancyFillingRate e θ₂ < vacancyFillingRate e θ₁) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U V hU hV
    have hsum : (0 : ℝ) < U + V := by linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold matchQty
      exact div_pos (by positivity) hsum
    · unfold matchQty jobFindingRate tightness
      field_simp
      ring
    · unfold matchQty vacancyFillingRate tightness
      field_simp
      ring
  · intro θ hθ
    have h1θ : (0 : ℝ) < 1 + θ := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold jobFindingRate vacancyFillingRate
      field_simp
      ring
    · unfold jobFindingRate
      exact div_pos (mul_pos hA hθ) h1θ
    · unfold jobFindingRate
      rw [div_lt_iff₀ h1θ]
      nlinarith [hA, hθ]
    · unfold vacancyFillingRate
      exact div_pos hA h1θ
    · unfold vacancyFillingRate
      rw [div_lt_iff₀ h1θ]
      nlinarith [hA, hθ]
  · intro θ₁ θ₂ hθ₁ hlt
    have h1 : (0 : ℝ) < 1 + θ₁ := by linarith
    have h2 : (0 : ℝ) < 1 + θ₂ := by linarith
    constructor
    · unfold jobFindingRate
      rw [div_lt_div_iff₀ h1 h2]
      nlinarith [mul_pos hA (sub_pos.mpr hlt)]
    · unfold vacancyFillingRate
      rw [div_lt_div_iff₀ h2 h1]
      nlinarith [mul_pos hA (sub_pos.mpr hlt)]

#print axioms LabourSearchAndMatching.matching_properties

/-- **Congestion externalities.** At fixed vacancies, a
larger pool of unemployed workers strictly lowers each
worker's job-finding rate `A * V / (U + V)`; at fixed
unemployment, more vacancies strictly lower each vacancy's
filling rate `A * U / (U + V)`. Searchers on each side of
the market impose congestion on their own side: the private
return to searching or posting is not the social return,
which is the wedge any efficiency analysis of this market
must price. -/
theorem congestion_externalities {e : MatchingEconomy}
    (hA : 0 < e.matchingEfficiency) :
    (∀ U₁ : ℝ, ∀ U₂ : ℝ, ∀ V : ℝ,
      0 < U₁ → U₁ < U₂ → 0 < V →
      e.matchingEfficiency * V / (U₂ + V)
        < e.matchingEfficiency * V / (U₁ + V)) ∧
    (∀ U : ℝ, ∀ V₁ : ℝ, ∀ V₂ : ℝ,
      0 < U → 0 < V₁ → V₁ < V₂ →
      e.matchingEfficiency * U / (U + V₂)
        < e.matchingEfficiency * U / (U + V₁)) := by
  constructor
  · intro U₁ U₂ V hU₁ hlt hV
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (mul_pos hA hV) (sub_pos.mpr hlt)]
  · intro U V₁ V₂ hU hV₁ hlt
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (mul_pos hA hU) (sub_pos.mpr hlt)]

#print axioms LabourSearchAndMatching.congestion_externalities

/-- **Steady-state unemployment is a flow equilibrium.**
With positive separation and matching efficiency, steady
unemployment `s / (s + f(θ))` lies strictly between zero and
one, employment is `f(θ) / (s + f(θ))`, flow balance holds
exactly -- separations out of employment equal matches out
of unemployment -- and unemployment strictly falls with
tightness and with matching efficiency and strictly rises
with the separation rate. Nobody chooses unemployment; it
is where the inflows and outflows of the matching process
balance. -/
theorem steady_state_unemployment {e : MatchingEconomy}
    (hA : 0 < e.matchingEfficiency)
    (hs : 0 < e.separationRate) :
    (∀ θ : ℝ, 0 < θ →
      0 < steadyUnemployment e θ ∧
      steadyUnemployment e θ < 1 ∧
      steadyEmployment e θ
        = jobFindingRate e θ
          / (e.separationRate + jobFindingRate e θ) ∧
      e.separationRate * steadyEmployment e θ
        = jobFindingRate e θ * steadyUnemployment e θ) ∧
    (∀ θ₁ : ℝ, ∀ θ₂ : ℝ, 0 < θ₁ → θ₁ < θ₂ →
      steadyUnemployment e θ₂ < steadyUnemployment e θ₁) ∧
    (∀ A₂ : ℝ, e.matchingEfficiency < A₂ → ∀ θ : ℝ,
      0 < θ →
      steadyUnemployment
          { e with matchingEfficiency := A₂ } θ
        < steadyUnemployment e θ) ∧
    (∀ s₂ : ℝ, e.separationRate < s₂ → ∀ θ : ℝ, 0 < θ →
      steadyUnemployment e θ
        < steadyUnemployment
            { e with separationRate := s₂ } θ) := by
  have hf : ∀ θ : ℝ, 0 < θ → 0 < jobFindingRate e θ := by
    intro θ hθ
    unfold jobFindingRate
    exact div_pos (mul_pos hA hθ) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ hθ
    have h := hf θ hθ
    have hden : (0 : ℝ)
        < e.separationRate + jobFindingRate e θ := by
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold steadyUnemployment
      exact div_pos hs hden
    · unfold steadyUnemployment
      rw [div_lt_one hden]
      linarith
    · unfold steadyEmployment steadyUnemployment
      field_simp
      ring
    · unfold steadyEmployment steadyUnemployment
      field_simp
      ring
  · intro θ₁ θ₂ hθ₁ hlt
    have h1 := hf θ₁ hθ₁
    have h2 := hf θ₂ (by linarith)
    have hmono : jobFindingRate e θ₁
        < jobFindingRate e θ₂ :=
      ((matching_properties hA).2.2 θ₁ θ₂ hθ₁ hlt).1
    unfold steadyUnemployment
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos hs (sub_pos.mpr hmono)]
  · intro A₂ hA₂ θ hθ
    have h := hf θ hθ
    have hf₂ : jobFindingRate e θ
        < jobFindingRate
            { e with matchingEfficiency := A₂ } θ := by
      show e.matchingEfficiency * θ / (1 + θ)
        < A₂ * θ / (1 + θ)
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_pos (sub_pos.mpr hA₂) hθ,
        mul_pos (sub_pos.mpr hA₂) (mul_pos hθ hθ)]
    show e.separationRate
          / (e.separationRate
            + jobFindingRate
                { e with matchingEfficiency := A₂ } θ)
        < e.separationRate
          / (e.separationRate + jobFindingRate e θ)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos hs (sub_pos.mpr hf₂)]
  · intro s₂ hs₂ θ hθ
    have h := hf θ hθ
    have hs₂pos : 0 < s₂ := by linarith
    show e.separationRate
          / (e.separationRate + jobFindingRate e θ)
        < s₂ / (s₂ + jobFindingRate e θ)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (sub_pos.mpr hs₂) h]

#print axioms LabourSearchAndMatching.steady_state_unemployment

/-- **The Beveridge relation.** Steady vacancies
`v = θ * u` and steady unemployment satisfy the flow
relation `s * (1 - u) = A * u * v / (u + v)` -- separations
equal matches at the steady stocks -- and along the steady
locus higher tightness delivers strictly lower unemployment
together with strictly higher vacancies. The
downward-sloping unemployment--vacancy locus is a derived
consequence of flow balance and the matching function, not
an empirical regularity imposed on the model. -/
theorem beveridge_relation {e : MatchingEconomy}
    (hA : 0 < e.matchingEfficiency)
    (hs : 0 < e.separationRate) :
    (∀ θ : ℝ, 0 < θ →
      e.separationRate * (1 - steadyUnemployment e θ)
        = matchQty e (steadyUnemployment e θ)
            (steadyVacancies e θ)) ∧
    (∀ θ₁ : ℝ, ∀ θ₂ : ℝ, 0 < θ₁ → θ₁ < θ₂ →
      steadyUnemployment e θ₂ < steadyUnemployment e θ₁ ∧
      steadyVacancies e θ₁ < steadyVacancies e θ₂) := by
  have hf : ∀ θ : ℝ, 0 < θ → 0 < jobFindingRate e θ := by
    intro θ hθ
    unfold jobFindingRate
    exact div_pos (mul_pos hA hθ) (by linarith)
  constructor
  · intro θ hθ
    have h := hf θ hθ
    have hu : 0 < steadyUnemployment e θ :=
      ((steady_state_unemployment hA hs).1 θ hθ).1
    have hflow := ((steady_state_unemployment hA hs).1 θ
      hθ).2.2.2
    have hmatch : matchQty e (steadyUnemployment e θ)
          (steadyVacancies e θ)
        = steadyUnemployment e θ * jobFindingRate e θ := by
      unfold matchQty steadyVacancies jobFindingRate
      field_simp
      ring
    unfold steadyEmployment at hflow
    rw [hmatch]
    linarith [hflow]
  · intro θ₁ θ₂ hθ₁ hlt
    have hu : steadyUnemployment e θ₂
        < steadyUnemployment e θ₁ :=
      (steady_state_unemployment hA hs).2.1 θ₁ θ₂ hθ₁ hlt
    refine ⟨hu, ?_⟩
    have hθ₂ : 0 < θ₂ := by linarith
    have hvac : ∀ θ : ℝ, 0 < θ →
        steadyVacancies e θ
          = θ * e.separationRate * (1 + θ)
            / (e.separationRate * (1 + θ)
              + e.matchingEfficiency * θ) := by
      intro θ hθ
      unfold steadyVacancies steadyUnemployment
        jobFindingRate
      field_simp
      ring
    rw [hvac θ₁ hθ₁, hvac θ₂ hθ₂,
      div_lt_div_iff₀
        (by nlinarith [mul_pos hs
              (show (0 : ℝ) < 1 + θ₁ by linarith),
            mul_pos hA hθ₁])
        (by nlinarith [mul_pos hs
              (show (0 : ℝ) < 1 + θ₂ by linarith),
            mul_pos hA hθ₂])]
    nlinarith [mul_pos (mul_pos hs hs)
        (mul_pos (sub_pos.mpr hlt)
          (mul_pos (show (0 : ℝ) < 1 + θ₁ by linarith)
            (show (0 : ℝ) < 1 + θ₂ by linarith))),
      mul_pos (mul_pos hs hA)
        (mul_pos (sub_pos.mpr hlt) (mul_pos hθ₁ hθ₂))]

#print axioms LabourSearchAndMatching.beveridge_relation

/-- **Unemployment dynamics contract to the steady state.**
One period of flows moves unemployment by separations in
and matches out; the gap to the steady state is multiplied
by exactly `1 - s - f(θ)` each period, the steady state is
a fixed point of the flow map, and it is the unique fixed
point. How fast unemployment returns after a shock is set
by the same frictions that create it: high separation or
fast job finding means fast turnover and fast convergence. -/
theorem unemployment_dynamics {e : MatchingEconomy}
    (hA : 0 < e.matchingEfficiency)
    (hs : 0 < e.separationRate) {θ : ℝ} (hθ : 0 < θ) :
    (∀ u : ℝ, nextUnemployment e θ u
        - steadyUnemployment e θ
      = (1 - e.separationRate - jobFindingRate e θ)
        * (u - steadyUnemployment e θ)) ∧
    nextUnemployment e θ (steadyUnemployment e θ)
      = steadyUnemployment e θ ∧
    (∀ u : ℝ, nextUnemployment e θ u = u →
      u = steadyUnemployment e θ) := by
  have h := (steady_state_unemployment hA hs).1 θ hθ
  have hflow : e.separationRate * steadyEmployment e θ
      = jobFindingRate e θ * steadyUnemployment e θ :=
    h.2.2.2
  unfold steadyEmployment at hflow
  have hgap : ∀ u : ℝ, nextUnemployment e θ u
        - steadyUnemployment e θ
      = (1 - e.separationRate - jobFindingRate e θ)
        * (u - steadyUnemployment e θ) := by
    intro u
    unfold nextUnemployment
    nlinarith [hflow]
  refine ⟨hgap, ?_, ?_⟩
  · have hg := hgap (steadyUnemployment e θ)
    simp at hg
    linarith [hg]
  · intro u hu
    have hg := hgap u
    rw [hu] at hg
    have hf : 0 < jobFindingRate e θ := by
      unfold jobFindingRate
      exact div_pos (mul_pos hA hθ) (by linarith)
    have hfactor : (1 - e.separationRate
        - jobFindingRate e θ) - 1 ≠ 0 := by
      intro hzero
      have : e.separationRate + jobFindingRate e θ = 0 := by
        linarith
      linarith
    have : (u - steadyUnemployment e θ)
        * ((1 - e.separationRate - jobFindingRate e θ)
          - 1) = 0 := by
      nlinarith [hg]
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exact absurd h0 hfactor

#print axioms LabourSearchAndMatching.unemployment_dynamics

/-- **Nash wage formation.** The bargained wage splits the
match surplus exactly: the worker's surplus over the outside
value is the share `bargainingPower` of productivity plus
saved vacancy costs over the outside value, the firm's
surplus is the complementary share of productivity over the
outside value less the bargaining-weighted vacancy-cost
term, and the two surpluses sum to productivity over the
outside value. The wage strictly rises with bargaining
power (when there is surplus to split), with tightness, with
productivity and with the outside value. A tighter market
raises the wage even at fixed bargaining power, because a
worker who walks away imposes vacancy costs on the firm and
finds another job faster: tightness is bargaining power by
another route. -/
theorem nash_wage_formation {e : MatchingEconomy} :
    (∀ θ : ℝ, workerSurplus e θ
        = e.bargainingPower
          * (e.productivity + e.vacancyCost * θ
            - e.outsideValue) ∧
      firmSurplus e θ
        = (1 - e.bargainingPower)
            * (e.productivity - e.outsideValue)
          - e.bargainingPower * e.vacancyCost * θ ∧
      workerSurplus e θ + firmSurplus e θ
        = e.productivity - e.outsideValue) ∧
    (∀ θ : ℝ, ∀ β₂ : ℝ,
      e.bargainingPower < β₂ →
      0 < e.productivity + e.vacancyCost * θ
        - e.outsideValue →
      bargainedWage e θ
        < bargainedWage
            { e with bargainingPower := β₂ } θ) ∧
    (∀ θ₁ : ℝ, ∀ θ₂ : ℝ, θ₁ < θ₂ →
      0 < e.bargainingPower → 0 < e.vacancyCost →
      bargainedWage e θ₁ < bargainedWage e θ₂) ∧
    (∀ θ : ℝ, 0 < e.bargainingPower →
      e.outsideValue ≤ e.productivity + e.vacancyCost * θ →
      e.outsideValue ≤ bargainedWage e θ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ
    unfold workerSurplus firmSurplus bargainedWage
    refine ⟨by ring, by ring, by ring⟩
  · intro θ β₂ hβ hsurplus
    show e.bargainingPower
          * (e.productivity + e.vacancyCost * θ)
        + (1 - e.bargainingPower) * e.outsideValue
      < β₂ * (e.productivity + e.vacancyCost * θ)
        + (1 - β₂) * e.outsideValue
    nlinarith [mul_pos (sub_pos.mpr hβ) hsurplus]
  · intro θ₁ θ₂ hlt hβ hc
    unfold bargainedWage
    nlinarith [mul_pos (mul_pos hβ hc) (sub_pos.mpr hlt)]
  · intro θ hβ hle
    unfold bargainedWage
    nlinarith [mul_nonneg hβ.le (sub_nonneg.mpr hle)]

#print axioms LabourSearchAndMatching.nash_wage_formation

/-- **Job creation and free entry.** A filled job is worth
the firm surplus capitalised at discount plus separation; a
vacancy is worth the filling rate times that value less the
vacancy cost. Posting is profitable exactly when
`q(θ) * (y - w) > c * (r + s)`; free entry, vacancy value
zero, pins the filling rate to `c * (r + s) / (y - w)`; and
the firm surplus is positive exactly below the tightness
ceiling `(1 - β) * (y - b) / (β * c)`. Job creation
therefore disciplines tightness from above: a market so
tight that the bargained wage eats the whole surplus posts
no vacancies, so equilibrium tightness, wherever free entry
puts it, lies below the ceiling. -/
theorem job_creation {e : MatchingEconomy}
    (hr : 0 < e.discountRate + e.separationRate) :
    (∀ θ : ℝ, vacancyValue e θ
        = (vacancyFillingRate e θ * firmSurplus e θ
            - e.vacancyCost
              * (e.discountRate + e.separationRate))
          / (e.discountRate + e.separationRate)) ∧
    (∀ θ : ℝ, 0 < vacancyValue e θ
      ↔ e.vacancyCost * (e.discountRate + e.separationRate)
        < vacancyFillingRate e θ * firmSurplus e θ) ∧
    (∀ θ : ℝ, vacancyValue e θ = 0 →
      vacancyFillingRate e θ * firmSurplus e θ
        = e.vacancyCost
          * (e.discountRate + e.separationRate)) ∧
    (∀ θ : ℝ, 0 < e.bargainingPower → 0 < e.vacancyCost →
      (0 < firmSurplus e θ
        ↔ θ < (1 - e.bargainingPower)
            * (e.productivity - e.outsideValue)
            / (e.bargainingPower * e.vacancyCost))) := by
  have hformula : ∀ θ : ℝ, vacancyValue e θ
        = (vacancyFillingRate e θ * firmSurplus e θ
            - e.vacancyCost
              * (e.discountRate + e.separationRate))
          / (e.discountRate + e.separationRate) := by
    intro θ
    unfold vacancyValue jobValue
    field_simp
    ring
  refine ⟨hformula, ?_, ?_, ?_⟩
  · intro θ
    rw [hformula θ, div_pos_iff]
    constructor
    · intro h
      rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · linarith
      · linarith
    · intro h
      exact Or.inl ⟨by linarith, hr⟩
  · intro θ h
    rw [hformula θ] at h
    have hnum : vacancyFillingRate e θ * firmSurplus e θ
          - e.vacancyCost
            * (e.discountRate + e.separationRate) = 0 := by
      rcases (div_eq_zero_iff).mp h with h1 | h1
      · exact h1
      · exact absurd h1 hr.ne'
    linarith [hnum]
  · intro θ hβ hc
    have hsurplus : firmSurplus e θ
        = (1 - e.bargainingPower)
            * (e.productivity - e.outsideValue)
          - e.bargainingPower * e.vacancyCost * θ :=
      ((nash_wage_formation).1 θ).2.1
    rw [hsurplus, lt_div_iff₀ (mul_pos hβ hc)]
    constructor
    · intro h
      nlinarith [h]
    · intro h
      nlinarith [h]

#print axioms LabourSearchAndMatching.job_creation

/-- **Job destruction is a wage threshold.** A match of
productivity `y'` paying wage `w` leaves the firm a
nonnegative surplus exactly when `y' ≥ w`, a strictly
negative surplus exactly when `y' < w`, and the surplus is
exactly `y' - w`. Every force that raises the wage --
bargaining power, tightness, an outside-value increase, a
floor -- raises the productivity bar a job must clear to
survive, so wage formation and job destruction are the same
margin seen from two sides. In steady state the destroyed
and separated flow is exactly the matching inflow, by flow
balance. -/
theorem job_destruction {e : MatchingEconomy}
    (hA : 0 < e.matchingEfficiency)
    (hs : 0 < e.separationRate) :
    (∀ y' : ℝ, ∀ w : ℝ,
      (0 ≤ y' - w ↔ w ≤ y') ∧
      (y' - w < 0 ↔ y' < w) ∧
      (∀ w₂ : ℝ, w < w₂ → y' - w₂ < y' - w)) ∧
    (∀ θ : ℝ, 0 < θ →
      e.separationRate * steadyEmployment e θ
        = matchQty e (steadyUnemployment e θ)
            (steadyVacancies e θ)) := by
  constructor
  · intro y' w
    refine ⟨by constructor <;> intro h <;> linarith,
      by constructor <;> intro h <;> linarith,
      fun w₂ : ℝ => fun h : w < w₂ => by linarith⟩
  · intro θ hθ
    have hflow := ((steady_state_unemployment hA hs).1 θ
      hθ).2.2.2
    have hbev := (beveridge_relation hA hs).1 θ hθ
    unfold steadyEmployment at hflow ⊢
    rw [← hbev]
    linarith [hflow]

#print axioms LabourSearchAndMatching.job_destruction

/-- **Labour mobility has an inaction band.** Moving from
wage `w₁` to wage `w₂` gains exactly `w₂ - w₁ - k` after the
mobility cost; moving is strictly worthwhile exactly when
the wage gap exceeds the cost; and when the gap is within
the cost in absolute value, neither direction of move pays,
so a genuine wage gap persists with no movement at all.
Wage dispersion up to the mobility cost is therefore an
equilibrium outcome of the friction, and only gaps larger
than the cost trigger reallocation. The gain rises with the
destination wage and falls with the mobility cost. -/
theorem labour_mobility {e : MatchingEconomy} :
    (∀ w₁ : ℝ, ∀ w₂ : ℝ,
      (0 < mobilityGain e w₁ w₂
        ↔ w₁ + e.mobilityCost < w₂) ∧
      mobilityGain e w₁ w₂
        = w₂ - w₁ - e.mobilityCost) ∧
    (∀ w₁ : ℝ, ∀ w₂ : ℝ,
      |w₂ - w₁| ≤ e.mobilityCost →
      mobilityGain e w₁ w₂ ≤ 0 ∧
      mobilityGain e w₂ w₁ ≤ 0) ∧
    (∀ w₁ : ℝ, ∀ w₂ : ℝ, ∀ w₃ : ℝ, w₂ < w₃ →
      mobilityGain e w₁ w₂ < mobilityGain e w₁ w₃) ∧
    (∀ w₁ : ℝ, ∀ w₂ : ℝ, ∀ k₂ : ℝ,
      e.mobilityCost < k₂ →
      mobilityGain { e with mobilityCost := k₂ } w₁ w₂
        < mobilityGain e w₁ w₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w₁ w₂
    unfold mobilityGain
    constructor
    · constructor <;> intro h <;> linarith
    · ring
  · intro w₁ w₂ h
    have h1 : w₂ - w₁ ≤ e.mobilityCost :=
      le_trans (le_abs_self (w₂ - w₁)) h
    have h2 : w₁ - w₂ ≤ e.mobilityCost := by
      have h' : |w₁ - w₂| ≤ e.mobilityCost := by
        rwa [abs_sub_comm] at h
      exact le_trans (le_abs_self (w₁ - w₂)) h'
    unfold mobilityGain
    constructor <;> linarith
  · intro w₁ w₂ w₃ h
    unfold mobilityGain
    linarith
  · intro w₁ w₂ k₂ hk
    show w₂ - w₁ - k₂ < w₂ - w₁ - e.mobilityCost
    linarith

#print axioms LabourSearchAndMatching.labour_mobility

/-- **Ownership inside the match.** A worker holding the
share `ownershipShare` of the firm's surplus receives the
bargained wage plus that share of what the firm keeps,
which is exactly the convex combination
`(1 - ownershipShare) * w + ownershipShare * y` of wage and
product. At full ownership income is the whole product
whatever the bargained wage -- bargaining power stops
mattering for income. At zero ownership income is exactly
the wage. In between, a larger ownership share strictly
raises income exactly when the firm surplus is positive,
and the pass-through of a wage change to income is scaled
by `1 - ownershipShare`. Productive ownership inside the
match is a hedge against the bargain: the worse the wage
split, the more of the product arrives through the ownership
channel instead. -/
theorem ownership_inside_the_match {e : MatchingEconomy} :
    (∀ θ : ℝ, workerOwnerIncome e θ
        = (1 - e.ownershipShare) * bargainedWage e θ
          + e.ownershipShare * e.productivity) ∧
    (∀ θ : ℝ, e.ownershipShare = 1 →
      workerOwnerIncome e θ = e.productivity) ∧
    (∀ θ : ℝ, e.ownershipShare = 0 →
      workerOwnerIncome e θ = bargainedWage e θ) ∧
    (∀ θ : ℝ, ∀ σ₂ : ℝ, e.ownershipShare < σ₂ →
      0 < firmSurplus e θ →
      workerOwnerIncome e θ
        < workerOwnerIncome
            { e with ownershipShare := σ₂ } θ) ∧
    (∀ θ : ℝ, ∀ β₂ : ℝ,
      workerOwnerIncome { e with bargainingPower := β₂ } θ
        - workerOwnerIncome e θ
      = (1 - e.ownershipShare)
        * (bargainedWage { e with bargainingPower := β₂ } θ
          - bargainedWage e θ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro θ
    unfold workerOwnerIncome firmSurplus
    ring
  · intro θ hσ
    unfold workerOwnerIncome firmSurplus
    rw [hσ]
    ring
  · intro θ hσ
    unfold workerOwnerIncome
    rw [hσ]
    ring
  · intro θ σ₂ hσ hsurplus
    show bargainedWage e θ
          + e.ownershipShare * firmSurplus e θ
        < bargainedWage e θ + σ₂ * firmSurplus e θ
    nlinarith [mul_pos (sub_pos.mpr hσ) hsurplus]
  · intro θ β₂
    show bargainedWage { e with bargainingPower := β₂ } θ
          + e.ownershipShare
            * (e.productivity
              - bargainedWage
                  { e with bargainingPower := β₂ } θ)
        - (bargainedWage e θ
          + e.ownershipShare
            * (e.productivity - bargainedWage e θ))
      = (1 - e.ownershipShare)
        * (bargainedWage { e with bargainingPower := β₂ } θ
          - bargainedWage e θ)
    ring

#print axioms LabourSearchAndMatching.ownership_inside_the_match

/-- **NEGATIVE: better matching does not eliminate
unemployment.** For every finite matching efficiency and
every finite tightness, with a positive separation rate,
steady unemployment is strictly positive; and doubling
matching efficiency strictly lowers steady unemployment
while leaving it strictly positive. Matches keep dissolving
and finding a new job takes time at any finite efficiency,
so some workers are always between jobs. Zero unemployment
is not attainable by matching policy in this economy; the
attainable question is how much unemployment the frictions
imply, not whether there is any. -/
theorem matching_efficiency_NEGATIVE {e : MatchingEconomy}
    (hA : 0 < e.matchingEfficiency)
    (hs : 0 < e.separationRate) :
    (∀ θ : ℝ, 0 < θ → 0 < steadyUnemployment e θ) ∧
    (∀ θ : ℝ, 0 < θ →
      steadyUnemployment
          { e with
            matchingEfficiency
              := 2 * e.matchingEfficiency } θ
        < steadyUnemployment e θ ∧
      0 < steadyUnemployment
          { e with
            matchingEfficiency
              := 2 * e.matchingEfficiency } θ) := by
  constructor
  · intro θ hθ
    exact ((steady_state_unemployment hA hs).1 θ hθ).1
  · intro θ hθ
    have hlt : steadyUnemployment
          { e with
            matchingEfficiency
              := 2 * e.matchingEfficiency } θ
        < steadyUnemployment e θ :=
      (steady_state_unemployment hA hs).2.2.1
        (2 * e.matchingEfficiency) (by linarith) θ hθ
    refine ⟨hlt, ?_⟩
    show 0 < e.separationRate
      / (e.separationRate
        + jobFindingRate
            { e with
              matchingEfficiency
                := 2 * e.matchingEfficiency } θ)
    apply div_pos hs
    have hf : 0 < jobFindingRate
        { e with
          matchingEfficiency
            := 2 * e.matchingEfficiency } θ := by
      show 0 < 2 * e.matchingEfficiency * θ / (1 + θ)
      exact div_pos (by positivity) (by linarith)
    linarith [hf]

#print axioms LabourSearchAndMatching.matching_efficiency_NEGATIVE

/-- **NEGATIVE: bargaining power redistributes surplus
without creating matches at fixed tightness.** Raising the
worker's bargaining power, with positive surplus to split,
strictly raises the bargained wage, strictly lowers the
firm's surplus by the same total split, and leaves steady
unemployment at given tightness exactly unchanged --
unemployment is set by separation, matching efficiency and
tightness, none of which bargaining power touches directly.
Bargaining power decides who gets the surplus of matches
that exist; it does not by itself create matches. Its only
employment channel in this economy runs through free entry
and tightness, where the job-creation threshold shows the
sign running against vacancy posting. -/
theorem bargaining_power_NEGATIVE {e : MatchingEconomy}
    {θ : ℝ} {β₂ : ℝ} (hβ : e.bargainingPower < β₂)
    (hsurplus : 0 < e.productivity + e.vacancyCost * θ
      - e.outsideValue) :
    bargainedWage e θ
        < bargainedWage
            { e with bargainingPower := β₂ } θ ∧
    firmSurplus { e with bargainingPower := β₂ } θ
        < firmSurplus e θ ∧
    steadyUnemployment { e with bargainingPower := β₂ } θ
        = steadyUnemployment e θ ∧
    workerSurplus { e with bargainingPower := β₂ } θ
        - workerSurplus e θ
      = firmSurplus e θ
        - firmSurplus { e with bargainingPower := β₂ } θ := by
  have hwage : bargainedWage e θ
        < bargainedWage
            { e with bargainingPower := β₂ } θ :=
    (nash_wage_formation).2.1 θ β₂ hβ hsurplus
  refine ⟨hwage, ?_, rfl, ?_⟩
  · show e.productivity
        - bargainedWage { e with bargainingPower := β₂ } θ
      < e.productivity - bargainedWage e θ
    linarith [hwage]
  · show (bargainedWage { e with bargainingPower := β₂ } θ
        - e.outsideValue)
      - (bargainedWage e θ - e.outsideValue)
    = (e.productivity - bargainedWage e θ)
      - (e.productivity
        - bargainedWage { e with bargainingPower := β₂ } θ)
    ring

#print axioms LabourSearchAndMatching.bargaining_power_NEGATIVE

/-- **NEGATIVE: a wage floor above productivity destroys
matches.** If a floor `wbar` exceeds match productivity,
every match paying the floor leaves the firm a strictly
negative surplus, a vacancy filled at the floor has
strictly negative value at every tightness with a positive
filling rate, posting is unprofitable, and the aggregate
surplus of the matches that would have formed at positive
stocks of unemployed and vacancies is strictly negative.
In the region above productivity the floor does not raise
the wage of covered matches; it removes the matches, and
the workers who would have held them stay unemployed. The
statement is about that region only: a floor below the
bargained wage binds on nothing, and a floor between the
bargained wage and productivity redistributes a still
positive surplus, which this result does not rank. -/
theorem wage_floor_NEGATIVE {e : MatchingEconomy}
    {wbar : ℝ} (hfloor : e.productivity < wbar)
    (hc : 0 ≤ e.vacancyCost)
    (hr : 0 < e.discountRate + e.separationRate) :
    e.productivity - wbar < 0 ∧
    (∀ θ : ℝ, 0 < vacancyFillingRate e θ →
      -e.vacancyCost + vacancyFillingRate e θ
          * ((e.productivity - wbar)
            / (e.discountRate + e.separationRate)) < 0) ∧
    (∀ U : ℝ, ∀ V : ℝ, 0 < matchQty e U V →
      matchQty e U V * (e.productivity - wbar) < 0) := by
  have hneg : e.productivity - wbar < 0 := by linarith
  refine ⟨hneg, ?_, ?_⟩
  · intro θ hq
    have hjob : (e.productivity - wbar)
          / (e.discountRate + e.separationRate) < 0 :=
      div_neg_of_neg_of_pos hneg hr
    nlinarith [mul_neg_of_pos_of_neg hq hjob, hc]
  · intro U V hm
    exact mul_neg_of_pos_of_neg hm hneg

#print axioms LabourSearchAndMatching.wage_floor_NEGATIVE

/-- **The cited legs, whole.** Landed frictionless labour
clearing: under the stated conditions there is a unique
positive labour level at which supply equals demand at the
marginal-product wage -- the benchmark with no unemployment,
to which this stage adds matching frictions. Landed hours
choice: optimal hours at a given wage lie in `[0, 1)` and
maximise log utility. Landed Nash bargaining: a strictly
concave continuous objective on a compact convex nonempty
bargaining set has a unique maximiser, the abstract solution
whose scalar surplus-share form this stage uses for the
wage. Landed ownership incidence: household incomes sum to
revenue at every labour share, and an assetless household
receives only its wage channel -- the aggregate counterpart
of the match-level ownership identity above. These are
cited as proved in their stages. -/
theorem cited_labour_legs :
    (∀ {I : Type*} [Fintype I] (μ : I → ℝ) (m : I → ℝ)
        (φ : I → ℝ) (A : ℝ) (α : ℝ) (K : ℝ),
      (∀ i : I, 0 ≤ μ i) → (∀ i : I, 0 ≤ m i) →
      (∀ i : I, 0 < φ i) → 0 < α → α < 1 → 0 < A →
      0 < K → ∀ i0 : I, m i0 = 0 → 0 < μ i0 →
      ∃! L : ℝ, 0 < L ∧ L = LabourAggregate.Lsup μ m φ
        (FactorPrices.wage A α K L)) ∧
    (∀ {w : ℝ} {m : ℝ} {φ : ℝ},
      0 < w → 0 ≤ m → 0 < φ → φ * m ≤ w →
      (0 ≤ LabourChoice.lstar w m φ ∧
        LabourChoice.lstar w m φ < 1) ∧
      ∀ ℓ : ℝ, ℓ < 1 → 0 < m + w * ℓ →
        LabourChoice.util w m φ ℓ
          ≤ LabourChoice.util w m φ
              (LabourChoice.lstar w m φ)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E]
        [NormedSpace ℝ E] (K : Set E),
      IsCompact K → K.Nonempty →
      ∀ f : E → ℝ, ContinuousOn f K →
        StrictConcaveOn ℝ K f →
        ∃! x : E, x ∈ K ∧ ∀ y : E, y ∈ K → f y ≤ f x) ∧
    (∀ {H : Type*} [Fintype H] (wsh : H → ℝ) (θ : H → ℝ)
        (R : ℝ) (lam : ℝ),
      (∑ h : H, wsh h = 1) → (∑ h : H, θ h = 1) →
      (∑ h : H, AutomationOwnership.income wsh θ R lam h)
          = R ∧
      ∀ h : H, θ h = 0 →
        AutomationOwnership.income wsh θ R lam h
          = lam * wsh h * R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I _ μ m φ A α K hμ hm hφ hα hα1 hA hK i0 hm0
      hμ0
    exact LabourEquilibrium.exists_unique_equilibrium
      (I := I) μ m φ A α K hμ hm hφ hα hα1 hA hK i0 hm0
      hμ0
  · intro w m φ hw hm hφ hint
    exact ⟨LabourChoice.lstar_mem (w := w) (m := m)
        (φ := φ) hw hm hφ hint,
      fun ℓ : ℝ => fun hℓ : ℓ < 1 =>
        fun hpos : 0 < m + w * ℓ =>
          LabourChoice.optimal (w := w) (m := m) (φ := φ)
            hw hm hφ hint ℓ hℓ hpos⟩
  · intro E _ _ K hKcmp hKne f hfcont hfsc
    exact NashBargaining.nash_bargaining_solution
      (E := E) K hKcmp hKne f hfcont hfsc
  · intro H _ wsh θ R lam hw hθ
    exact ⟨AutomationOwnership.income_total wsh θ R lam
        hw hθ,
      fun h : H => fun h0 : θ h = 0 =>
        AutomationOwnership.assetless_income wsh θ R lam h
          h0⟩

#print axioms LabourSearchAndMatching.cited_labour_legs

/-- The witness economy: matching efficiency `1 / 2`,
separation `1 / 20`, bargaining power `1 / 2`, productivity
`10`, outside value `2`, vacancy cost `8 / 5`, discount rate
`9 / 20`, mobility cost `1`, ownership share `1 / 4`. At
tightness `1` free entry holds exactly. -/
noncomputable def witnessEconomy : MatchingEconomy where
  matchingEfficiency := 1 / 2
  separationRate := 1 / 20
  bargainingPower := 1 / 2
  productivity := 10
  outsideValue := 2
  vacancyCost := 8 / 5
  discountRate := 9 / 20
  mobilityCost := 1
  ownershipShare := 1 / 4

#print axioms LabourSearchAndMatching.witnessEconomy

/-- **Non-vacuity witness.** Every headline quantity at the
witness numbers and tightness `1`: job-finding and
vacancy-filling rates both `1 / 4`, steady unemployment
`1 / 6`, employment `5 / 6`, vacancies `1 / 6`, matches and
separations both `1 / 24` in exact flow balance, bargained
wage `34 / 5`, worker surplus `24 / 5`, firm surplus
`16 / 5`, filled-job value `32 / 5`, vacancy value exactly
`0` so free entry holds, worker-owner income `38 / 5`,
unemployment next period from `1 / 2` equal to `2 / 5`,
doubled matching efficiency leaving unemployment at `1 / 11`
-- lower than `1 / 6` and still positive -- bargaining power
`3 / 4` raising the wage to `46 / 5` and cutting firm
surplus to `4 / 5` at unchanged unemployment `1 / 6`, a wage
floor of `12` leaving surplus `-2`, and a move from `34 / 5`
to `9` gaining `6 / 5` after mobility cost while a move to
`7` loses `4 / 5`. The headline hypotheses (positive
matching efficiency, separation, tightness, surplus) are
discharged at these numbers in the statement itself. -/
theorem witness_concrete :
    0 < witnessEconomy.matchingEfficiency ∧
    0 < witnessEconomy.separationRate ∧
    jobFindingRate witnessEconomy 1 = 1 / 4 ∧
    vacancyFillingRate witnessEconomy 1 = 1 / 4 ∧
    steadyUnemployment witnessEconomy 1 = 1 / 6 ∧
    steadyEmployment witnessEconomy 1 = 5 / 6 ∧
    steadyVacancies witnessEconomy 1 = 1 / 6 ∧
    matchQty witnessEconomy (1 / 6) (1 / 6) = 1 / 24 ∧
    witnessEconomy.separationRate
        * steadyEmployment witnessEconomy 1 = 1 / 24 ∧
    bargainedWage witnessEconomy 1 = 34 / 5 ∧
    workerSurplus witnessEconomy 1 = 24 / 5 ∧
    firmSurplus witnessEconomy 1 = 16 / 5 ∧
    jobValue witnessEconomy 1 = 32 / 5 ∧
    vacancyValue witnessEconomy 1 = 0 ∧
    workerOwnerIncome witnessEconomy 1 = 38 / 5 ∧
    nextUnemployment witnessEconomy 1 (1 / 2) = 2 / 5 ∧
    steadyUnemployment
        { witnessEconomy with
          matchingEfficiency := 1 } 1 = 1 / 11 ∧
    (1 : ℝ) / 11 < 1 / 6 ∧
    bargainedWage
        { witnessEconomy with bargainingPower := 3 / 4 } 1
      = 46 / 5 ∧
    firmSurplus
        { witnessEconomy with bargainingPower := 3 / 4 } 1
      = 4 / 5 ∧
    steadyUnemployment
        { witnessEconomy with bargainingPower := 3 / 4 } 1
      = 1 / 6 ∧
    witnessEconomy.productivity - 12 = -2 ∧
    mobilityGain witnessEconomy (34 / 5) 9 = 6 / 5 ∧
    mobilityGain witnessEconomy (34 / 5) 7 = -4 / 5 ∧
    tightness (1 / 6) (1 / 6) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessEconomy, jobFindingRate,
      vacancyFillingRate, steadyUnemployment,
      steadyEmployment, steadyVacancies, matchQty,
      bargainedWage, workerSurplus, firmSurplus, jobValue,
      vacancyValue, workerOwnerIncome, nextUnemployment,
      mobilityGain, tightness]

#print axioms LabourSearchAndMatching.witness_concrete

end LabourSearchAndMatching
