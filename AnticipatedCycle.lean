import FormedCycle

/-! Stage 794 (draft): formation and the cycle as one equilibrium, with correct expectations at the handoff.

In 791 formation is solved first and the cycle is started from its result: buyers value date 1 at the formation
economy's payoff `income_s + a · output_s`, but the cycle actually hands them `(1 − τ₀) · res_i` (after the
operating loss of the realised state, the buffer, and the contribution to the fund). Their date-0 choice is not
made against what the cycle gives them.

Here the two are solved together. Fix the loss rule `L(s)` (the operating loss in each formation state) and the
contribution `τ₀ ∈ (0, 1)`. The anticipating economy (`antEconomy`) gives each buyer the date-1 payoff the cycle
will actually deliver: income `(1 − τ₀) income_s` and per-unit output `(1 − τ₀)(output_s − unitLoss(L(s)))`.

A joint equilibrium (`Joint`) is a price `q`, holdings `a` and, for every formation state `s`, a path of the
funded cycle, such that
  - `(q, a)` is a voluntary formation equilibrium (399/404) of the anticipating economy: every buyer's choice is a
    CRRA optimum against the date-1 savings the cycle will hand it, the issue clears, and the issuer enters;
  - each path starts from the seed of 791 for the realised state, built from the same `a`;
  - each path is an evidence-gated path of the 788 cycle.

(i)   `joint_consistent`: expectations are correct: in every state each buyer's planned date-1 wealth equals its
      realised date-1 savings in the cycle.
(ii)  `joint_admissible`: every state of every path is admissible.
(iii) `joint_unique`: there is at most one joint equilibrium: price, holdings and every path coincide.
(iv)  `joint_exists`, `joint_iff`: a joint equilibrium exists iff the cost-demand condition of 399 holds in the
      anticipating economy (`supply ≤ aggregate demand at the floor price`).

Not claimed: buyers value only the cycle's date-1 savings (the formation objective is two-period CRRA, 399). The
contribution to the fund, and later reserve income and dividends, are not priced at formation. A fully forward-
looking formation valuation of the whole cycle (an infinite-horizon fixed point) remains OPEN. The loss rule `L(s)`
and `τ₀` are given, not chosen. -/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace AnticipatedCycle
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop ReserveMaster ReserveNetMaster
  FundedCycle FundedReturn PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation FormedCycle

variable {I S Sx J Ξ : Type*} [Fintype I] [Fintype S] [Fintype Sx] [Fintype J]

omit [Fintype I] [Fintype S] in
theorem unit_le (Pl : Plan) (E : Economy I S) {s : S} {L : ℝ}
    (hL : max (L - Pl.buffer) 0 ≤ supply Pl * E.output s) : unitLoss Pl L ≤ E.output s := by
  unfold unitLoss; rw [div_le_iff₀ (FormedCycle.supply_pos Pl)]; linarith [hL]

/-- The anticipating economy: buyers' date-1 payoff is what the cycle actually hands them. -/
def antEconomy (Pl : Plan) (E : Economy I S) (Lm : S → ℝ) {τ0 : ℝ} (hτ1 : τ0 < 1)
    (hL : ∀ s, max (Lm s - Pl.buffer) 0 ≤ supply Pl * E.output s) : Economy I S where
  buyers i :=
    { cash := (E.buyers i).cash
      gamma := (E.buyers i).gamma
      income := fun s => (1 - τ0) * (E.buyers i).income s
      eta := (E.buyers i).eta
      weight := (E.buyers i).weight
      output := fun s => (1 - τ0) * (E.output s - unitLoss Pl (Lm s))
      cash_pos := (E.buyers i).cash_pos
      gamma_pos := (E.buyers i).gamma_pos
      income_pos := fun s => mul_pos (by linarith) ((E.buyers i).income_pos s)
      eta_pos := (E.buyers i).eta_pos
      weight_nonneg := (E.buyers i).weight_nonneg
      output_nonneg := fun s => mul_nonneg (by linarith) (sub_nonneg.mpr (unit_le Pl E (hL s))) }
  output s := (1 - τ0) * (E.output s - unitLoss Pl (Lm s))
  output_nonneg s := mul_nonneg (by linarith) (sub_nonneg.mpr (unit_le Pl E (hL s)))
  commonOutput _ _ := rfl

omit [Fintype S] [Fintype J] in
/-- Planned date-1 wealth in the anticipating economy = the cycle's date-1 savings. -/
theorem future_eq (Pl : Plan) (E : Economy I S) (Lm : S → ℝ) {τ0 : ℝ} (hτ1 : τ0 < 1)
    (hL : ∀ s, max (Lm s - Pl.buffer) 0 ≤ supply Pl * E.output s) (a : I → ℝ) (X0 m0 : J → ℝ) (i : I)
    (s : S) :
    future ((antEconomy Pl E Lm hτ1 hL).buyers i) s (a i) = (seed Pl E a s (Lm s) τ0 X0 m0).1.1 i := by
  show (1 - τ0) * (E.buyers i).income s + a i * ((1 - τ0) * (E.output s - unitLoss Pl (Lm s))) =
    (1 - τ0) * ((E.buyers i).income s + a i * (E.output s - unitLoss Pl (Lm s)))
  ring

omit [Fintype S] [Fintype J] in
/-- The seed is admissible for any nonnegative holdings. -/
theorem seed_ok' [Nonempty I] (Pl : Plan) (E : Economy I S) {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (s : S)
    {L : ℝ} (hL : max (L - Pl.buffer) 0 ≤ supply Pl * E.output s) {τ0 : ℝ} (hτ0 : 0 < τ0)
    (hτ1 : τ0 < 1) {X0 m0 : J → ℝ} (hX : ∀ j, 0 ≤ X0 j) (hm : ∀ j, 0 < m0 j) :
    FOk (seed Pl E a s L τ0 X0 m0) := by
  have hr : ∀ i, 0 < resources Pl E a s L i := fun i => by
    unfold resources
    have hu := unit_le Pl E hL
    have hinc := (E.buyers i).income_pos s
    nlinarith [mul_nonneg (ha i) (sub_nonneg.mpr hu)]
  refine ⟨⟨fun i => mul_pos (by linarith) (hr i), hX, hm⟩, ?_⟩
  obtain ⟨i0⟩ := ‹Nonempty I›
  have hs : 0 < ∑ i, resources Pl E a s L i :=
    sum_pos (fun i _ => hr i) ⟨i0, mem_univ _⟩
  show 0 < max (Pl.buffer - L) 0 + τ0 * ∑ i, resources Pl E a s L i
  have := mul_pos hτ0 hs
  linarith [le_max_right (Pl.buffer - L) 0]

/-- A joint equilibrium of formation and the funded cycle. -/
structure Joint (Av : (J → ℝ) → Finset J) (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) I)
    (r : Rules Sx J I Ξ) (g : FSt I J → Ξ → J → ℝ) (Pl : Plan) (E : Economy I S) (Lm : S → ℝ) {τ0 : ℝ}
    (hτ1 : τ0 < 1) (hL : ∀ s, max (Lm s - Pl.buffer) 0 ≤ supply Pl * E.output s) (X0 m0 : J → ℝ)
    (cert : FSt I J → Ξ → Sx → Prop) (ξ : ℕ → Ξ) (σ : ℕ → Sx) (q : ℝ) (a : I → ℝ)
    (path : S → ℕ → FSt I J) : Prop where
  formation : Equilibrium Pl (antEconomy Pl E Lm hτ1 hL) q a
  start : ∀ s, path s 0 = seed Pl E a s (Lm s) τ0 X0 m0
  cycle : ∀ s t, GatedPath.Gated (RStep Av P r g) cert (path s t) (ξ t) (σ t) (path s (t + 1))

variable {Av : (J → ℝ) → Finset J} {P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) I}
  {r : Rules Sx J I Ξ} {g : FSt I J → Ξ → J → ℝ} {Pl : Plan} {E : Economy I S} {Lm : S → ℝ} {τ0 : ℝ}
  {hτ1 : τ0 < 1} {hL : ∀ s, max (Lm s - Pl.buffer) 0 ≤ supply Pl * E.output s} {X0 m0 : J → ℝ}
  {cert : FSt I J → Ξ → Sx → Prop} {ξ : ℕ → Ξ} {σ : ℕ → Sx}

omit [Fintype J] in
/-- (i) Correct expectations at the handoff. -/
theorem joint_consistent {q : ℝ} {a : I → ℝ} {path : S → ℕ → FSt I J}
    (hj : Joint Av P r g Pl E Lm hτ1 hL X0 m0 cert ξ σ q a path) (i : I) (s : S) :
    future ((antEconomy Pl E Lm hτ1 hL).buyers i) s (a i) = (path s 0).1.1 i := by
  rw [hj.start s]; exact future_eq Pl E Lm hτ1 hL a X0 m0 i s

omit [Fintype J] in
/-- Each joint path is the gated path from its seed (788 uniqueness). -/
theorem joint_path [Nonempty I] (hAv : ∀ X, (Av X).Nonempty) (hr : Ok r) (hg : ∀ p ξ j, 0 ≤ g p ξ j)
    (hτ0 : 0 < τ0) (hX : ∀ j, 0 ≤ X0 j) (hm : ∀ j, 0 < m0 j) {q : ℝ} {a : I → ℝ}
    {path : S → ℕ → FSt I J} (hj : Joint Av P r g Pl E Lm hτ1 hL X0 m0 cert ξ σ q a path) (s : S) :
    path s = GatedPath.gpath (RStep Av P r g) cert (seed Pl E a s (Lm s) τ0 X0 m0) ξ σ := by
  have h0 := seed_ok' Pl E (fun i => (hj.formation.feasible i).1) s (hL s) hτ0 hτ1 hX hm
  obtain ⟨-, -, h3⟩ := GatedPath.gated_path (Step := RStep Av P r g) (cert := cert) (ξ := ξ) (σ := σ) FOk
    (fun p hp a b => rstep_exists hAv P hr hp a b) (fun p a b p' hp hs => rstep_pos hr hg hp hs)
    (fun p a b p1 p2 hp h1 h2 => rstep_unique hr hp h1 h2) h0
  exact h3 (path s) (hj.start s) (hj.cycle s)

omit [Fintype J] in
/-- (ii) Every state of every joint path is admissible. -/
theorem joint_admissible [Nonempty I] (hAv : ∀ X, (Av X).Nonempty) (hr : Ok r) (hg : ∀ p ξ j, 0 ≤ g p ξ j)
    (hτ0 : 0 < τ0) (hX : ∀ j, 0 ≤ X0 j) (hm : ∀ j, 0 < m0 j) {q : ℝ} {a : I → ℝ}
    {path : S → ℕ → FSt I J} (hj : Joint Av P r g Pl E Lm hτ1 hL X0 m0 cert ξ σ q a path) (s : S) (t : ℕ) :
    FOk (path s t) := by
  have h0 := seed_ok' Pl E (fun i => (hj.formation.feasible i).1) s (hL s) hτ0 hτ1 hX hm
  obtain ⟨h1, -, -⟩ := GatedPath.gated_path (Step := RStep Av P r g) (cert := cert) (ξ := ξ) (σ := σ) FOk
    (fun p hp a b => rstep_exists hAv P hr hp a b) (fun p a b p' hp hs => rstep_pos hr hg hp hs)
    (fun p a b p1 p2 hp h1 h2 => rstep_unique hr hp h1 h2) h0
  rw [joint_path hAv hr hg hτ0 hX hm hj s]; exact h1 t

omit [Fintype J] in
/-- (iii) At most one joint equilibrium. -/
theorem joint_unique [Nonempty I] (hAv : ∀ X, (Av X).Nonempty) (hr : Ok r) (hg : ∀ p ξ j, 0 ≤ g p ξ j)
    (hτ0 : 0 < τ0) (hX : ∀ j, 0 ≤ X0 j) (hm : ∀ j, 0 < m0 j) {q q' : ℝ} {a a' : I → ℝ}
    {path path' : S → ℕ → FSt I J} (hj : Joint Av P r g Pl E Lm hτ1 hL X0 m0 cert ξ σ q a path)
    (hj' : Joint Av P r g Pl E Lm hτ1 hL X0 m0 cert ξ σ q' a' path') :
    q = q' ∧ a = a' ∧ path = path' := by
  obtain ⟨hq, ha⟩ := actual_formation_unique Pl _ hj.formation hj'.formation
  refine ⟨hq, ha, funext fun s => ?_⟩
  rw [joint_path hAv hr hg hτ0 hX hm hj s, joint_path hAv hr hg hτ0 hX hm hj' s, ha]

omit [Fintype J] in
/-- (iv) Existence from the cost-demand condition of the anticipating economy. -/
theorem joint_exists [Nonempty I] (hAv : ∀ X, (Av X).Nonempty) (hr : Ok r) (hg : ∀ p ξ j, 0 ≤ g p ξ j)
    (hτ0 : 0 < τ0) (hX : ∀ j, 0 ≤ X0 j) (hm : ∀ j, 0 < m0 j)
    (hc : supply Pl ≤ aggregate (antEconomy Pl E Lm hτ1 hL) (floorPrice Pl)) :
    ∃ q a path, Joint Av P r g Pl E Lm hτ1 hL X0 m0 cert ξ σ q a path := by
  obtain ⟨q, a, he⟩ := voluntary_formation_exists Pl _ hc
  refine ⟨q, a, fun s => GatedPath.gpath (RStep Av P r g) cert (seed Pl E a s (Lm s) τ0 X0 m0) ξ σ,
    he, fun s => rfl, fun s => ?_⟩
  have h0 := seed_ok' Pl E (fun i => (he.feasible i).1) s (hL s) hτ0 hτ1 hX hm
  obtain ⟨-, h2, -⟩ := GatedPath.gated_path (Step := RStep Av P r g) (cert := cert) (ξ := ξ) (σ := σ) FOk
    (fun p hp a b => rstep_exists hAv P hr hp a b) (fun p a b p' hp hs => rstep_pos hr hg hp hs)
    (fun p a b p1 p2 hp h1 h2 => rstep_unique hr hp h1 h2) h0
  exact h2

omit [Fintype J] in
/-- (iv) A joint equilibrium exists iff the anticipating economy's cost-demand condition holds. -/
theorem joint_iff [Nonempty I] (hAv : ∀ X, (Av X).Nonempty) (hr : Ok r) (hg : ∀ p ξ j, 0 ≤ g p ξ j)
    (hτ0 : 0 < τ0) (hX : ∀ j, 0 ≤ X0 j) (hm : ∀ j, 0 < m0 j) :
    (∃ q a path, Joint Av P r g Pl E Lm hτ1 hL X0 m0 cert ξ σ q a path) ↔
      supply Pl ≤ aggregate (antEconomy Pl E Lm hτ1 hL) (floorPrice Pl) := by
  constructor
  · rintro ⟨q, a, path, hj⟩
    exact (PrimaryCRRAFormation.formation_iff_cost_demand Pl _).mp ⟨q, a, hj.formation⟩
  · exact joint_exists hAv hr hg hτ0 hX hm

#print axioms AnticipatedCycle.unit_le
#print axioms AnticipatedCycle.future_eq
#print axioms AnticipatedCycle.seed_ok'
#print axioms AnticipatedCycle.joint_consistent
#print axioms AnticipatedCycle.joint_path
#print axioms AnticipatedCycle.joint_admissible
#print axioms AnticipatedCycle.joint_unique
#print axioms AnticipatedCycle.joint_exists
#print axioms AnticipatedCycle.joint_iff

end AnticipatedCycle

end
