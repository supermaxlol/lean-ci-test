import FundedReturn
import PrimaryCRRAFormation

/-! Stage 791 (draft): formation as date 0 of the funded productive cycle (one theorem from initial wealth
to the whole path).

Date 0 is the accepted voluntary formation (`PrimaryCRRAFormation.Equilibrium`, stages 399/404): buyers choose
CRRA optima, the issue clears and funds physical cost, buffer and outside option. A state `s` and an operating loss
`L` are realised; the buffer absorbs the loss first and owners bear the rest under the loss bound (399). Each
buyer's resources `res_i > 0` are those of 399 (`CycleHandoff.resources`, restated below with the identical
formula so this file needs only the formation module).

The reserve fund is then seeded by an actual mechanism: the buffer left after the loss, `max (B − L) 0`, plus a
contribution `τ₀ ∈ (0, 1)` of every buyer's resources. Buyers carry `(1 − τ₀) res_i` as savings into date 1.

(i)   `seed_ok`: the date-0 state is admissible (savings > 0, fund > 0 even if the loss exhausts the buffer).
(ii)  `seed_accounts`: savings + fund = resources + remaining buffer. Nothing is created at date 0.
(iii) `formed_cycle`: from a formation equilibrium, exactly one evidence-gated path of the 788 cycle exists, every
      date is admissible, and the fund never falls below `min(B₀, d / (1 − (1 − ρ)(1 − κ)))` when the tranche
      earns at least `d ≥ 0`.
(iv)  `formation_to_cycle`: the same from primitives only: the accepted cost-demand condition
      (`supply ≤ aggregate demand at the floor price`) and the loss bound.

Not claimed: that the buyers' period-1 preferences are the cycle's preferences (the setup family is supplied);
joint simultaneous equilibrium of formation and the cycle; optimality of `τ₀`. -/
noncomputable section
open scoped BigOperators
open Set Finset
open scoped Classical

namespace FormedCycle
open OverlapUniqueness OverlapHeteroExistence IncomeMultiplier ReserveLoop ReserveMaster ReserveNetMaster
  FundedCycle FundedReturn PrimaryCRRA VoluntaryPrimaryMarket PrimaryCRRAFormation

variable {I S Sx J Ξ : Type*} [Fintype I] [Fintype S] [Fintype Sx] [Fintype J]

/-- Per-unit loss borne by owners after the buffer (as `CycleHandoff.unitLoss`, stage 399). -/
def unitLoss (Pl : Plan) (L : ℝ) : ℝ := max (L - Pl.buffer) 0 / supply Pl

/-- Resources after formation, state `s` and loss `L` (as `CycleHandoff.resources`, stage 399). -/
def resources (Pl : Plan) (E : Economy I S) (a : I → ℝ) (s : S) (L : ℝ) (i : I) : ℝ :=
  (E.buyers i).income s + a i * (E.output s - unitLoss Pl L)

theorem supply_pos (Pl : Plan) : 0 < supply Pl := by
  unfold supply; exact_mod_cast Pl.cap_pos

theorem resources_pos (Pl : Plan) (E : Economy I S) {q : ℝ} {a : I → ℝ} (he : Equilibrium Pl E q a) (s : S)
    {L : ℝ} (hL : max (L - Pl.buffer) 0 ≤ supply Pl * E.output s) (i : I) : 0 < resources Pl E a s L i := by
  unfold resources
  have ha : 0 ≤ a i := (he.feasible i).1
  have hu : unitLoss Pl L ≤ E.output s := by
    unfold unitLoss; rw [div_le_iff₀ (supply_pos Pl)]; linarith [hL]
  have hinc := (E.buyers i).income_pos s
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hu)]

/-- The date-0 state of the funded cycle after formation, state `s` and loss `L`. -/
def seed (Pl : Plan) (E : Economy I S) (a : I → ℝ) (s : S) (L τ0 : ℝ) (X0 m0 : J → ℝ) : FSt I J :=
  ((fun i => (1 - τ0) * resources Pl E a s L i, X0, m0),
    max (Pl.buffer - L) 0 + τ0 * ∑ i, resources Pl E a s L i)

omit [Fintype J] in
/-- (i) The date-0 state is admissible. -/
theorem seed_ok [Nonempty I] (Pl : Plan) (E : Economy I S) {q : ℝ} {a : I → ℝ} (he : Equilibrium Pl E q a)
    (s : S) {L : ℝ} (hL : max (L - Pl.buffer) 0 ≤ supply Pl * E.output s) {τ0 : ℝ} (hτ0 : 0 < τ0)
    (hτ1 : τ0 < 1) {X0 m0 : J → ℝ} (hX : ∀ j, 0 ≤ X0 j) (hm : ∀ j, 0 < m0 j) :
    FOk (seed Pl E a s L τ0 X0 m0) := by
  have hr := fun i => resources_pos Pl E he s hL i
  refine ⟨⟨fun i => mul_pos (by linarith) (hr i), hX, hm⟩, ?_⟩
  obtain ⟨i0⟩ := ‹Nonempty I›
  have hs : 0 < ∑ i, resources Pl E a s L i :=
    sum_pos (fun i _ => hr i) ⟨i0, mem_univ _⟩
  show 0 < max (Pl.buffer - L) 0 + τ0 * ∑ i, resources Pl E a s L i
  have := mul_pos hτ0 hs
  linarith [le_max_right (Pl.buffer - L) 0]

omit [Fintype S] [Fintype J] in
/-- (ii) Date-0 accounts. -/
theorem seed_accounts (Pl : Plan) (E : Economy I S) (a : I → ℝ) (s : S) (L τ0 : ℝ) (X0 m0 : J → ℝ) :
    ∑ i, (seed Pl E a s L τ0 X0 m0).1.1 i + (seed Pl E a s L τ0 X0 m0).2 =
      ∑ i, resources Pl E a s L i + max (Pl.buffer - L) 0 := by
  simp only [seed]
  have : ∑ i, (1 - τ0) * resources Pl E a s L i = (1 - τ0) * ∑ i, resources Pl E a s L i := by
    rw [mul_sum]
  rw [this]; ring

omit [Fintype J] in
/-- (iii) From a formation equilibrium: exactly one gated path, all dates admissible, with the long-run floor. -/
theorem formed_cycle [Nonempty I] {Av : (J → ℝ) → Finset J} (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) I) {r : Rules Sx J I Ξ} (hr : Ok r)
    {g : FSt I J → Ξ → J → ℝ} (hg : ∀ p ξ j, 0 ≤ g p ξ j)
    (Pl : Plan) (E : Economy I S) {q : ℝ} {a : I → ℝ} (he : Equilibrium Pl E q a)
    (s : S) {L : ℝ} (hL : max (L - Pl.buffer) 0 ≤ supply Pl * E.output s) {τ0 : ℝ} (hτ0 : 0 < τ0)
    (hτ1 : τ0 < 1) {X0 m0 : J → ℝ} (hX : ∀ j, 0 ≤ X0 j) (hm : ∀ j, 0 < m0 j)
    (cert : FSt I J → Ξ → Sx → Prop) (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    (∀ t, FOk (GatedPath.gpath (RStep Av P r g) cert (seed Pl E a s L τ0 X0 m0) ξ σ t)) ∧
    (∀ t, GatedPath.Gated (RStep Av P r g) cert
      (GatedPath.gpath (RStep Av P r g) cert (seed Pl E a s L τ0 X0 m0) ξ σ t) (ξ t) (σ t)
      (GatedPath.gpath (RStep Av P r g) cert (seed Pl E a s L τ0 X0 m0) ξ σ (t + 1))) ∧
    (∀ Qa : ℕ → FSt I J, Qa 0 = seed Pl E a s L τ0 X0 m0 →
      (∀ t, GatedPath.Gated (RStep Av P r g) cert (Qa t) (ξ t) (σ t) (Qa (t + 1))) →
      Qa = GatedPath.gpath (RStep Av P r g) cert (seed Pl E a s L τ0 X0 m0) ξ σ) ∧
    ∀ {d : ℝ}, 0 ≤ d →
      (∀ (p : FSt I J) (ξ : Ξ) (s : Sx) (x : (I → ℝ) × (Av p.1.2.1 → ℝ) × (I → Av p.1.2.1 → ℝ)),
        IsEq (P p.1.2.1 ξ p.1.2.2).θ (P p.1.2.1 ξ p.1.2.2).K (P p.1.2.1 ξ p.1.2.2).c (P p.1.2.1 ξ p.1.2.2).π
          (P p.1.2.1 ξ p.1.2.2).R (yF r p.2) p.1.1 x → d ≤ div (g p ξ) (P p.1.2.1 ξ p.1.2.2).R s x.2.2) →
      ∀ t, min (seed Pl E a s L τ0 X0 m0).2 (d / (1 - (1 - r.ρ) * (1 - r.κ)))
        ≤ (GatedPath.gpath (RStep Av P r g) cert (seed Pl E a s L τ0 X0 m0) ξ σ t).2 := by
  have h0 := seed_ok Pl E he s hL hτ0 hτ1 hX hm
  obtain ⟨h1, h2, h3⟩ := GatedPath.gated_path (Step := RStep Av P r g) (cert := cert) (ξ := ξ) (σ := σ) FOk
    (fun p hp a b => rstep_exists hAv P hr hp a b) (fun p a b p' hp hs => rstep_pos hr hg hp hs)
    (fun p a b p1 p2 hp h1 h2 => rstep_unique hr hp h1 h2) h0
  exact ⟨h1, h2, h3, fun hd hdiv t => long_floor hAv P hr hg hd hdiv cert h0 ξ σ t⟩

omit [Fintype J] in
/-- (iv) From primitives: formation exists and starts an admissible, unique gated cycle. -/
theorem formation_to_cycle [Nonempty I] {Av : (J → ℝ) → Finset J} (hAv : ∀ X, (Av X).Nonempty)
    (P : ∀ X : J → ℝ, Ξ → (J → ℝ) → RSetup Sx (Av X) I) {r : Rules Sx J I Ξ} (hr : Ok r)
    {g : FSt I J → Ξ → J → ℝ} (hg : ∀ p ξ j, 0 ≤ g p ξ j)
    (Pl : Plan) (E : Economy I S) (hc : supply Pl ≤ aggregate E (floorPrice Pl))
    (s : S) {L : ℝ} (hL : max (L - Pl.buffer) 0 ≤ supply Pl * E.output s) {τ0 : ℝ} (hτ0 : 0 < τ0)
    (hτ1 : τ0 < 1) {X0 m0 : J → ℝ} (hX : ∀ j, 0 ≤ X0 j) (hm : ∀ j, 0 < m0 j)
    (cert : FSt I J → Ξ → Sx → Prop) (ξ : ℕ → Ξ) (σ : ℕ → Sx) :
    ∃ q a, Equilibrium Pl E q a ∧
      (∀ t, FOk (GatedPath.gpath (RStep Av P r g) cert (seed Pl E a s L τ0 X0 m0) ξ σ t)) ∧
      ∀ Qa : ℕ → FSt I J, Qa 0 = seed Pl E a s L τ0 X0 m0 →
        (∀ t, GatedPath.Gated (RStep Av P r g) cert (Qa t) (ξ t) (σ t) (Qa (t + 1))) →
        Qa = GatedPath.gpath (RStep Av P r g) cert (seed Pl E a s L τ0 X0 m0) ξ σ := by
  obtain ⟨q, a, he⟩ := voluntary_formation_exists Pl E hc
  obtain ⟨h1, -, h3, -⟩ := formed_cycle hAv P hr hg Pl E he s hL hτ0 hτ1 hX hm cert ξ σ
  exact ⟨q, a, he, h1, h3⟩

#print axioms FormedCycle.resources_pos
#print axioms FormedCycle.seed_ok
#print axioms FormedCycle.seed_accounts
#print axioms FormedCycle.formed_cycle
#print axioms FormedCycle.formation_to_cycle

end FormedCycle

end
