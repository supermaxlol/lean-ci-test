import DynamicIntegratedEconomy
import SidePayments

/-!
# Stage 855: Adversarial evidence, attester stake-slashing, and collusion boundaries inside Stage 846

Stage 846 (`IntegratedOwnershipEconomy`) integrates claimant-side incentive compatibility
(`ClaimsIncentive.gain ≤ 0`) and evidence-determined payouts under supplied error curves `(αe, βe)`,
while Stages 541–560 (`StakeSlash`, `ChallengeRound`, `CoalitionChallenge`, `SidePayments`)
analysed attester reporting games in isolation (and left external bribery open).

Here we connect the attester stake-slashing and challenge-round machinery directly to Stage 846's
endogenous equilibrium prices `(p, v)` and derive sharp positive and adversarial boundaries:

1. **Derived verification error curves (`derived_audit_curves_valid`):**
   A quadratic verification-intensity mechanism (`αAud α₀ σ = α₀ (1 − σ)²`, `βAud β₀ σ = β₀ σ²`)
   satisfies every Stage 846 `OwnershipEconomy` regularity axiom (`Continuous`, `ConvexOn ℝ [0, 1]`,
   `[0, 1]` bounds, and strict IC at `σ = 1` whenever claimant stake is positive).
2. **External bribe-proofness threshold (`bribe_proof_iff`):**
   Closes the open external-briber boundary flagged in Stage 560 (`SidePayments`): in a verified
   challenge round with reward `R` and slashed stake `S` (`-S < R`), any external bribe `b` that
   makes every liar in a deviating set `L` weakly prefer lying requires total bribe outlay at least
   `L.card * (R + S)`. Conversely, whenever an external briber has budget `B > L.card * (R + S)`
   (`L.Nonempty`), there exists an explicit bribe strictly below `B` making every liar strictly
   prefer lying to telling the truth.
3. **Price-dependent bribe deterrence inside Stage 846 (`equilibrium_bribe_bound`,
   `integrated_collusion_proof_equilibrium`):**
   When attester rewards, slashed stakes, challenger bonds, and audit costs are denominated in
   physical goods baskets `(R_bask, S_bask, D_bask, c_bask)` valued at Stage 846 equilibrium prices
   `blockD pv d`:
   * if `Lfal f d g ≤ k * (R_bask g + S_bask g)` and `D_bask g + c_bask g < ρ * k * S_bask g`
     coordinatewise, then at the Stage 846 equilibrium prices `(p, v)`:
     (a) every challenger strictly profits from disputing any wrong quorum of size `≥ k`,
     (b) truthful attestation is strictly dominant for every attester,
     (c) no coalition can profit with arbitrary internal zero-sum side payments,
     (d) no rational false claimant (whose max bribe budget is the equilibrium value
         `val (blockD pv d) (Lfal f d)`) can profitably bribe any winning quorum `≥ k`, AND
     (e) full Stage 846 equilibrium, reserves, and claimant-side IC hold simultaneously.
4. **Two sharp adversarial boundaries (`unchallenged_collusion_persists`,
   `bribery_breaks_under_low_stake`):**
   * Without an active challenger (for instance when `ρ * S * m ≤ D + c`), unanimous false reporting
     `fun _ => !θ` remains a Nash equilibrium of the stake-slash game regardless of how large `S` is.
   * Whenever equilibrium prices make the false-claim value `val (blockD pv d) (Lfal f d)` strictly
     exceed quorum stake plus reward `k * (R_val + S_val)`, a false claimant can strictly fund a
     bribe that induces a winning quorum of `k` attesters to lie.

Not claimed: that physical ground truth `θ` is observed without a trusted or independent check
mechanism (challenge verification remains an explicit institutional boundary).
-/

noncomputable section
open scoped BigOperators
open scoped Classical
open Filter Topology GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy ProductiveOwnershipGE
  IntegratedOwnershipEconomy DynamicIntegratedEconomy QuorumConsistency StakeSlash ChallengeRound CoalitionChallenge SidePayments

namespace AdversarialEvidenceGE

/-! ### Part 1: Derived verification error curves satisfying Stage 846 axioms -/

/-- False-claim acceptance curve `α₀ (1 − σ)²` from verification intensity `σ ∈ [0, 1]`. -/
def αAud (α₀ σ : ℝ) : ℝ := α₀ * (1 - σ) ^ 2

/-- Honest-claim rejection curve `β₀ σ²` from verification intensity `σ ∈ [0, 1]`. -/
def βAud (β₀ σ : ℝ) : ℝ := β₀ * σ ^ 2

/-- **Derived verification curves satisfy every Stage 846 regularity and strict-IC axiom:**
for any baseline rates `α₀, β₀ ∈ [0, 1]` and positive claimant stake `Kstk > 0`, `αAud α₀` and
`βAud β₀` are continuous, convex on `[0, 1]`, bounded in `[0, 1]`, and satisfy strict IC at `σ = 1`. -/
theorem derived_audit_curves_valid {α₀ β₀ : ℝ} (hα : α₀ ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β₀ ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (αAud α₀) ∧
    Continuous (βAud β₀) ∧
    ConvexOn ℝ (Set.Icc 0 1) (αAud α₀) ∧
    ConvexOn ℝ (Set.Icc 0 1) (βAud β₀) ∧
    (∀ σ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ αAud α₀ σ ∧ αAud α₀ σ ≤ 1) ∧
    (∀ σ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ βAud β₀ σ ∧ βAud β₀ σ ≤ 1) ∧
    (∀ (Lfal Kstk : ℝ), 0 < Kstk → αAud α₀ 1 * (Lfal + Kstk) < Kstk) := by
  have hsq_cvx : ∀ (c : ℝ) (hc : 0 ≤ c) (x y a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      c * (a * x + b * y) ^ 2 ≤ a * (c * x ^ 2) + b * (c * y ^ 2) := by
    intro c hc x y a b ha hb hab
    have h0 : 0 ≤ c * (a * b * (x - y) ^ 2) := mul_nonneg hc (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
    have ha1 : a * (1 - a) = a * b := by linear_combination -a * hab
    have hb1 : b * (1 - b) = a * b := by linear_combination -b * hab
    have hid : (a * (c * x ^ 2) + b * (c * y ^ 2)) - c * (a * x + b * y) ^ 2
        = c * (a * b * (x - y) ^ 2) := by
      linear_combination (c * x ^ 2) * ha1 + (c * y ^ 2) * hb1
    linarith
  refine ⟨by unfold αAud; fun_prop, by unfold βAud; fun_prop,
    ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩,
    ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩,
    fun σ hσ => ?_, fun σ hσ => ?_, fun Lfal Kstk hK => ?_⟩
  · unfold αAud; simp only [smul_eq_mul]
    have hrew : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by linear_combination -hab
    rw [hrew]
    exact hsq_cvx α₀ hα.1 (1 - x) (1 - y) a b ha hb hab
  · unfold βAud; simp only [smul_eq_mul]
    exact hsq_cvx β₀ hβ.1 x y a b ha hb hab
  · unfold αAud
    have h1 : 0 ≤ (1 - σ) ^ 2 := sq_nonneg _
    have h2 : (1 - σ) ^ 2 ≤ 1 := by nlinarith [hσ.1, hσ.2]
    exact ⟨mul_nonneg hα.1 h1, by nlinarith [hα.1, hα.2]⟩
  · unfold βAud
    have h1 : 0 ≤ σ ^ 2 := sq_nonneg _
    have h2 : σ ^ 2 ≤ 1 := by nlinarith [hσ.1, hσ.2]
    exact ⟨mul_nonneg hβ.1 h1, by nlinarith [hβ.1, hβ.2]⟩
  · unfold αAud; simpa using hK

/-! ### Part 2: External bribe-proofness threshold and adversarial collusion boundaries -/

section AttesterBribery

variable {A : Type*} [Fintype A]

/-- Set of dishonest attesters in profile `r` relative to ground truth `θ`. -/
def liars (r : A → Bool) (θ : Bool) : Finset A :=
  Finset.univ.filter (fun a => r a ≠ θ)

/-- **External bribe-proofness threshold (closes Stage 560's open briber boundary):**
in a verified challenge round with reward `R` and slashed stake `S` (`-S < R`):
(i) any non-negative external bribe `b` making every liar in `L = liars r θ` weakly prefer lying
    costs at least `(L.card : ℝ) * (R + S)`;
(ii) conversely, if a briber has budget `B` strictly exceeding `(L.card : ℝ) * (R + S)` (with
    `L.Nonempty`), there exists an explicit bribe strictly below `B` making every liar strictly
    prefer lying to telling the truth. -/
theorem bribe_proof_iff {R S g : ℝ} (hRS : -S < R) (k : ℕ) (θ : Bool)
    (r : A → Bool) :
    let L := liars r θ
    (∀ b : A → ℝ,
      (∀ a ∈ L, pay' R S g (fin k (fun _ : A => θ) θ) (fun _ : A => θ) a ≤ pay' R S g (fin k r θ) r a + b a) →
      (L.card : ℝ) * (R + S) ≤ ∑ a ∈ L, b a) ∧
    (∀ B : ℝ, L.Nonempty → (L.card : ℝ) * (R + S) < B →
      ∃ b : A → ℝ, (∀ a, 0 ≤ b a) ∧ (∑ a ∈ L, b a < B) ∧
        ∀ a ∈ L, pay' R S g (fin k (fun _ : A => θ) θ) (fun _ : A => θ) a < pay' R S g (fin k r θ) r a + b a) := by
  intro L
  have hloss : ∀ a ∈ L, pay' R S g (fin k (fun _ : A => θ) θ) (fun _ : A => θ) a
      - pay' R S g (fin k r θ) r a = R + S := by
    intro a ha
    have hne : r a ≠ θ := (Finset.mem_filter.1 ha).2
    rw [pay_own, pay_own, ite_eq_left rfl, ite_eq_right hne]
    ring
  refine ⟨fun b hb => ?_, fun B hLne hlt => ?_⟩
  · have hterm : ∀ a ∈ L, R + S ≤ b a := fun a ha => by linarith [hloss a ha, hb a ha]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    exact hsum
  · have hcard : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.2 hLne.card_pos
    let δ : ℝ := (B - (L.card : ℝ) * (R + S)) / (2 * (L.card : ℝ))
    have hδ : 0 < δ := div_pos (by linarith) (by positivity)
    let b : A → ℝ := fun a => if a ∈ L then R + S + δ else 0
    refine ⟨b, fun a => by
      dsimp only [b]; split_ifs
      · linarith
      · exact le_rfl, ?_, fun a ha => ?_⟩
    · have hsum : ∑ a ∈ L, b a = (L.card : ℝ) * (R + S + δ) := by
        have h1 : ∑ a ∈ L, b a = ∑ _a ∈ L, (R + S + δ) :=
          Finset.sum_congr rfl (fun a ha => by simp [b, ha])
        rw [h1, Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      have hmul : (L.card : ℝ) * δ = (B - (L.card : ℝ) * (R + S)) / 2 := by
        dsimp only [δ]; field_simp [hcard.ne']
      have : (L.card : ℝ) * (R + S + δ) = (L.card : ℝ) * (R + S) + (L.card : ℝ) * δ := by ring
      linarith
    · simp only [b, ha, ite_true]
      linarith [hloss a ha]

/-- **Adversarial limit 1 (unchallenged collusion persists for arbitrarily large stake):**
without an active challenger (for example when challenger bounty `ρ * S * m ≤ D + c`), unanimous
false attestation `fun _ => !θ` remains a Nash equilibrium of the `StakeSlash` game for any
`-S ≤ R` regardless of how large the stake `S` is. -/
theorem unchallenged_collusion_persists {R S g ρ D_b c : ℝ} {k m : ℕ}
    (hRS : -S ≤ R) (hk2 : 2 ≤ k) (hkn : k + 1 ≤ Fintype.card A)
    (hnoch : ρ * S * m ≤ D_b + c) (θ : Bool) :
    ρ * S * m - D_b - c ≤ 0 ∧
    ∀ (a : A) (b : Bool),
      pay R S g k (Function.update (fun _ => !θ) a b) a ≤ pay R S g k (fun _ => !θ) a :=
  ⟨by linarith, collusive_equilibrium hRS hk2 hkn θ⟩

end AttesterBribery

/-! ### Part 3: Price-dependent collusion-proof equilibrium and bribery failure inside Stage 846 -/

section IntegratedAdversarial

private lemma val_pos_of_simplex {G : Type*} [Fintype G] (p w : G → ℝ)
    (hp0 : ∀ g, 0 ≤ p g) (hp1 : ∑ g, p g = 1) (hw : ∀ g, 0 < w g) :
    0 < val p w := by
  have hex : ∃ g : G, 0 < p g := by
    by_contra hall; push Not at hall
    have hle : ∑ g : G, p g ≤ 0 := Finset.sum_nonpos (fun g _ => hall g)
    linarith
  obtain ⟨g₀, hg₀⟩ := hex
  unfold val
  exact Finset.sum_pos' (fun g _ => mul_nonneg (hp0 g) (hw g).le)
    ⟨g₀, Finset.mem_univ g₀, mul_pos hg₀ (hw g₀)⟩

variable {I J F D G A : Type*} [Fintype I] [Fintype J] [Fintype F] [Fintype D] [Fintype G]
  [Fintype A]
  [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G]
  [DecidableEq D] [DecidableEq G] [DecidableEq J]

omit [Fintype J] [Fintype D] [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq D] [DecidableEq G] [DecidableEq J] in
/-- **Price-dependent bribe deterrence:** at equilibrium prices `blockD pv d`, if total reward plus
slashed stake per quorum member satisfies `val (blockD pv d) Lfal ≤ k * (R_val + S_val)`
(`-S_val < R_val`, `1 ≤ k`), then no external bribe funded within the equilibrium value of the
false claim can make every attester in any winning dishonest quorum (`k ≤ (liars r θ).card`)
strictly prefer lying. -/
theorem equilibrium_bribe_bound {pv : ((D × G) ⊕ J) → ℝ} {d : D}
    {Lfal : G → ℝ} {R_val S_val g_priv : ℝ} (hRS : -S_val < R_val) {k : ℕ} (hk1 : 1 ≤ k)
    (hstake : val (blockD pv d) Lfal ≤ (k : ℝ) * (R_val + S_val))
    (θ : Bool) (r : A → Bool) (hquorum : k ≤ (liars r θ).card)
    (b : A → ℝ) (hbudget : ∑ a ∈ liars r θ, b a ≤ val (blockD pv d) Lfal) :
    ¬ (∀ a ∈ liars r θ,
      pay' R_val S_val g_priv (fin k (fun _ : A => θ) θ) (fun _ : A => θ) a
        < pay' R_val S_val g_priv (fin k r θ) r a + b a) := by
  intro hall
  have hloss : ∀ a ∈ liars r θ, R_val + S_val < b a := by
    intro a ha
    have hne : r a ≠ θ := (Finset.mem_filter.1 ha).2
    have h1 := hall a ha
    rw [pay_own, pay_own, ite_eq_left rfl, ite_eq_right hne] at h1
    linarith
  have hne : (liars r θ).Nonempty := Finset.card_pos.1 (by omega)
  have hlt_sum : ((liars r θ).card : ℝ) * (R_val + S_val) < ∑ a ∈ liars r θ, b a := by
    have hs := Finset.sum_lt_sum_of_nonempty hne hloss
    rwa [Finset.sum_const, nsmul_eq_mul] at hs
  have hk_le : (k : ℝ) ≤ ((liars r θ).card : ℝ) := Nat.cast_le.2 hquorum
  have hRSpos : 0 < R_val + S_val := by linarith
  have hk_mul : (k : ℝ) * (R_val + S_val) ≤ ((liars r θ).card : ℝ) * (R_val + S_val) :=
    mul_le_mul_of_nonneg_right hk_le hRSpos.le
  linarith

omit [Fintype J] [Fintype D] [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq D] [DecidableEq G] [DecidableEq J] in
/-- **Adversarial limit 2 (bribery breaks attestation when equilibrium false-claim value exceeds
quorum stake + reward):** at any equilibrium price `pv` where
`k * (R_val + S_val) < val (blockD pv d) Lfal` (`-S_val < R_val`), for any dishonest quorum
`r` with `1 ≤ (liars r θ).card = k`, there exists an explicit bribe `b` strictly cheaper than the
false claim value `val (blockD pv d) Lfal` under which every dishonest attester strictly prefers
lying to telling the truth. -/
theorem bribery_breaks_under_low_stake {pv : ((D × G) ⊕ J) → ℝ} {d : D}
    {Lfal : G → ℝ} {R_val S_val g_priv : ℝ} (hRS : -S_val < R_val) {k : ℕ}
    (hlow : (k : ℝ) * (R_val + S_val) < val (blockD pv d) Lfal)
    (θ : Bool) (r : A → Bool) (hcard : (liars r θ).card = k) (hk1 : 1 ≤ k) :
    ∃ b : A → ℝ, (∀ a, 0 ≤ b a) ∧ (∑ a ∈ liars r θ, b a < val (blockD pv d) Lfal) ∧
      ∀ a ∈ liars r θ,
        pay' R_val S_val g_priv (fin k (fun _ : A => θ) θ) (fun _ : A => θ) a
          < pay' R_val S_val g_priv (fin k r θ) r a + b a := by
  have hne : (liars r θ).Nonempty := Finset.card_pos.1 (by omega)
  have hlt : ((liars r θ).card : ℝ) * (R_val + S_val) < val (blockD pv d) Lfal := by
    rwa [hcard]
  exact (bribe_proof_iff hRS k θ r).2 (val (blockD pv d) Lfal) hne hlt

omit [Nonempty I] in
/-- **Main positive Stage 855 theorem — integrated collusion-proof and bribe-proof equilibrium:**
for any Stage 846 `OwnershipEconomy` with semistrictly quasi-concave utilities, equipped with an
attester committee `(A, k)` (`1 ≤ k`), challenger bounty share `ρ > 0`, and physical reward,
stake, challenger-bond, and audit-cost baskets `(R_bask, S_bask, D_bask, c_bask)` satisfying:
- coordinatewise stake coverage `Lfal f d g ≤ k * (R_bask f d g + S_bask f d g)` with
  `0 < R_bask f d g + S_bask f d g`; and
- coordinatewise challenger profitability `D_bask f d g + c_bask f d g < ρ * k * S_bask f d g`;
there exists a full Stage 846 integrated equilibrium `z = (pv, x, h, y, u)` in which, at every
fund `f` and operating date `d ≠ d₀` with baskets valued at equilibrium prices `blockD pv d`:
1. every challenger strictly profits from disputing any wrong quorum (`≥ k` liars);
2. truthful reporting is strictly dominant for every individual attester;
3. no coalition can profit even with arbitrary internal zero-sum side payments;
4. no rational false claimant (budget `≤ val (blockD pv d) (E.Lfal f d)`) can profitably bribe
   any winning quorum of `≥ k` attesters; AND
5. all Stage 846 equilibrium guarantees (voluntary contributions, production, reserves,
   claimant-side IC, solvency, and market clearing) hold simultaneously. -/
theorem integrated_collusion_proof_equilibrium (E : OwnershipEconomy I J F D G)
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x'))
    (k : ℕ) (hk1 : 1 ≤ k) (ρ : ℝ) (hρ : 0 < ρ)
    (R_bask S_bask D_bask c_bask : F → D → G → ℝ)
    (hRS_pos : ∀ f d, d ≠ E.d₀ → ∀ g, 0 < R_bask f d g + S_bask f d g)
    (hS_nonneg : ∀ f d, d ≠ E.d₀ → ∀ g, 0 ≤ S_bask f d g)
    (hstake_cov : ∀ f d, d ≠ E.d₀ → ∀ g,
      E.Lfal f d g ≤ (k : ℝ) * (R_bask f d g + S_bask f d g))
    (hchal_cov : ∀ f d, d ≠ E.d₀ → ∀ g,
      D_bask f d g + c_bask f d g < ρ * (k : ℝ) * S_bask f d g) :
    ∃ z : EqTuple I J F D G, IsIntegratedEq E z ∧
      ∀ (f : F) (d : D), d ≠ E.d₀ →
        let R_v := val (blockD z.1 d) (R_bask f d)
        let S_v := val (blockD z.1 d) (S_bask f d)
        let D_v := val (blockD z.1 d) (D_bask f d)
        let c_v := val (blockD z.1 d) (c_bask f d)
        -- (1) Challenger strictly profits on any wrong quorum of size m ≥ k
        (∀ m : ℕ, k ≤ m → 0 < ρ * S_v * (m : ℝ) - D_v - c_v) ∧
        -- (2) Truthful reporting strictly dominates for every attester
        (∀ (g_priv : ℝ) (θ : Bool) (r : A → Bool) (a : A),
          pay' R_v S_v g_priv (final k (Function.update r a (!θ)) θ
              (decide (acc k (Function.update r a (!θ)) ≠ θ))) (Function.update r a (!θ)) a
            < pay' R_v S_v g_priv (final k (Function.update r a θ) θ
              (decide (acc k (Function.update r a θ) ≠ θ))) (Function.update r a θ) a) ∧
        -- (3) Coalition-proof under arbitrary internal zero-sum side payments
        (∀ (g_priv : ℝ) (θ : Bool) (r : A → Bool) (C : Finset A),
          (∀ a, r a ≠ θ → a ∈ C) → r ≠ (fun _ => θ) →
          ∀ t : A → ℝ, ∑ a ∈ C, t a = 0 →
            ∃ a ∈ C, pay' R_v S_v g_priv (fin k r θ) r a + t a
              < pay' R_v S_v g_priv (fin k (fun _ : A => θ) θ) (fun _ : A => θ) a) ∧
        -- (4) Bribe-proof against any rational false claimant at equilibrium prices
        (∀ (g_priv : ℝ) (θ : Bool) (r : A → Bool), k ≤ (liars r θ).card →
          ∀ b : A → ℝ, ∑ a ∈ liars r θ, b a ≤ val (blockD z.1 d) (E.Lfal f d) →
            ¬ ∀ a ∈ liars r θ,
              pay' R_v S_v g_priv (fin k (fun _ : A => θ) θ) (fun _ : A => θ) a
                < pay' R_v S_v g_priv (fin k r θ) r a + b a) := by
  obtain ⟨z, hz⟩ := exists_integrated_eq E hss
  refine ⟨z, hz, fun f d hd => ?_⟩
  set pv := z.1
  set R_v := val (blockD pv d) (R_bask f d)
  set S_v := val (blockD pv d) (S_bask f d)
  set D_v := val (blockD pv d) (D_bask f d)
  set c_v := val (blockD pv d) (c_bask f d)
  have hpd := hz.1.2 d hd
  have hRS_sum : 0 < R_v + S_v := by
    have heq : R_v + S_v = val (blockD pv d) (fun g => R_bask f d g + S_bask f d g) := by
      unfold R_v S_v val; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun g _ => by ring)
    rw [heq]
    exact val_pos_of_simplex (blockD pv d) _ hpd.1 hpd.2 (hRS_pos f d hd)
  have hRS : -S_v < R_v := by linarith
  have hS_nn : 0 ≤ S_v :=
    Finset.sum_nonneg (fun g _ => mul_nonneg (hpd.1 g) (hS_nonneg f d hd g))
  have hchal_k : D_v + c_v < ρ * S_v * (k : ℝ) := by
    have hpos : 0 < val (blockD pv d) (fun g => ρ * (k : ℝ) * S_bask f d g - (D_bask f d g + c_bask f d g)) :=
      val_pos_of_simplex (blockD pv d) _ hpd.1 hpd.2 (fun g => sub_pos.2 (hchal_cov f d hd g))
    have heq : val (blockD pv d) (fun g => ρ * (k : ℝ) * S_bask f d g - (D_bask f d g + c_bask f d g))
        = ρ * S_v * (k : ℝ) - (D_v + c_v) := by
      unfold S_v D_v c_v val
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl (fun g _ => by ring)
    linarith
  have hstake_eq : val (blockD pv d) (E.Lfal f d) ≤ (k : ℝ) * (R_v + S_v) := by
    have heq : (k : ℝ) * (R_v + S_v) = val (blockD pv d) (fun g => (k : ℝ) * (R_bask f d g + S_bask f d g)) := by
      unfold R_v S_v val
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun g _ => by ring)
    rw [heq]
    exact Finset.sum_le_sum (fun g _ => mul_le_mul_of_nonneg_left (hstake_cov f d hd g) (hpd.1 g))
  refine ⟨fun m hm => ?_, fun g_priv θ r a => truth_dominant hRS k θ r a,
    fun g_priv θ r C hC hr t ht => side_payments hRS k θ r C hC hr t ht,
    fun g_priv θ r hq b hbud => equilibrium_bribe_bound hRS hk1 hstake_eq θ r hq b hbud⟩
  have hkm : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
  have hmul : ρ * S_v * (k : ℝ) ≤ ρ * S_v * (m : ℝ) :=
    mul_le_mul_of_nonneg_left hkm (mul_nonneg hρ.le hS_nn)
  exact challenge_pays (lt_of_lt_of_le hchal_k hmul)

end IntegratedAdversarial

end AdversarialEvidenceGE

#print axioms AdversarialEvidenceGE.derived_audit_curves_valid
#print axioms AdversarialEvidenceGE.bribe_proof_iff
#print axioms AdversarialEvidenceGE.unchallenged_collusion_persists
#print axioms AdversarialEvidenceGE.equilibrium_bribe_bound
#print axioms AdversarialEvidenceGE.bribery_breaks_under_low_stake
#print axioms AdversarialEvidenceGE.integrated_collusion_proof_equilibrium

