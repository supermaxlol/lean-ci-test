import WindDownEmbed
import StorageSetup

/-! Stage 650 (draft): stage 524's claims and tilt layers ARE the wind-down of stage 538.

Stage 649 embedded the wind-down in the stage-491 economy and left the tilt and pool layers of stage 524 unchecked.
Here they are checked. Stage 524 (`CombinedCycle`) is generic over any `FullCycle.Setup P`: the owners' gross
payoff `owners κ m E.R` may be zero or small in any state (individual or correlated failure), and its claims layer
`net C R = max(R − φD, 0)`, `paid C R = min(R, φD)` is exactly the wind-down rule of stage 538 with one claimant
bucket of size `φD`:

(i)   `net_rest`, `paid_pay`: `net = rest`, `paid = ∑ pay` (claims first, owners the residual, limited liability).
(ii)  `failure_zero`: when the gross payoff does not cover claims (failure), owners get `0` and claimants all of it.
(iii) `division_delivers`: a project under tilt `a ∈ [0,1]` is two divisions with separate liability (524's own
      reading). Winding each division down by 538's `wind` at capacities `(1−a)X` and `aX` credits holder `h`
      `(1−a)·u·net_R` and `a·u·net_B` (649 `wind_delivers`); `tilt_split`: their sum is `netA P a s j · u h j`,
      the payoff in 524's pre-pool income `fincA`.
(iv)  `claimants_receive`: what the divisions pay to claimants per unit is `paidA P a s j`, the claimants' term of
      `fincA`.
(v)   The pool layer (`settledF`, `finalF`) acts on `fincA` only, so it is unchanged by how the payoffs arose;
      `settled_sum`, `final_sum`, `xaccounts` and `xpath_exists_unique` apply verbatim, and with 601's storage the
      path exists even under joint failure (`StorageSetup.storage_xpath`).

So failure, its wind-down and its pricing are inside stage 524 for every risk aversion, tilt and pooling rate.
This closes the item left OPEN by 538/543/552 and the 524 re-check left by 649.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical

namespace WindDownFull
open Lifecycle Restructuring CycleLifecycle WindDownEmbed ClaimsCycle FullCycle ControlCycle CombinedCycle
  OverlapUniqueness

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- One claimant bucket holding the allowed claims. -/
def bucket (C : Claims Sx J Hh) (s : Sx) (j : J) : Unit → ℝ := fun _ => C.φ s j * C.D s j

lemma C_bucket (C : Claims Sx J Hh) (s : Sx) (j : J) : Restructuring.C (bucket C s j) = C.φ s j * C.D s j := by
  simp [Restructuring.C, bucket]

lemma bucket_nonneg (C : Claims Sx J Hh) (s : Sx) (j : J) (i : Unit) : 0 ≤ bucket C s j i :=
  mul_nonneg (C.hφ s j) (C.hD s j)

/-- (i) Owners' net payoff is the wind-down residual. -/
theorem net_rest (C : Claims Sx J Hh) (R : Sx → J → ℝ) (s : Sx) (j : J) :
    net C R s j = rest (R s j) (bucket C s j) := by
  unfold net rest; rw [C_bucket, max_comm]

/-- (i) Claimants' payment is what the wind-down pays them. -/
theorem paid_pay (C : Claims Sx J Hh) {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) (s : Sx) (j : J) :
    paid C R s j = ∑ i, pay (R s j) (bucket C s j) i := by
  rw [paid_claims (hR s j) (bucket_nonneg C s j), C_bucket]; rfl

/-- (ii) Failure: gross payoff below claims, owners receive nothing, claimants all of it. -/
theorem failure_zero (C : Claims Sx J Hh) {R : Sx → J → ℝ} (_hR : ∀ s j, 0 ≤ R s j) {s : Sx} {j : J}
    (hf : R s j ≤ C.φ s j * C.D s j) : net C R s j = 0 ∧ paid C R s j = R s j := by
  unfold net paid
  exact ⟨max_eq_right (by linarith), min_eq_left hf⟩

omit [Fintype Sx] [Fintype J] in
/-- (iii) The tilted payoff splits into the two divisions' residuals. -/
theorem tilt_split (R B : Sx → J → ℝ) (a : J → ℝ) (s : Sx) (j : J) (x : ℝ) :
    (1 - a j) * x * R s j + a j * x * B s j = tilt R B a s j * x := by
  unfold tilt; ring

/-- (iii) Each division, wound down by stage 538's rule, credits each holder its share of the residual. -/
theorem division_delivers (C : Claims Sx J Hh) (R : Sx → J → ℝ) {w : ℝ} (hw : 0 < w) {u : Hh → ℝ}
    (hu : 0 < ∑ k, u k) (s : Sx) (j : J) (st : St Hh) (hf : st.f = (∑ k, w * u k) * R s j) (h : Hh) :
    (wind (fun i => (∑ k, w * u k) * bucket C s j i) (hold fun k => w * u k) st).h h
      = st.h h + w * u h * net C R s j := by
  have hv : 0 < ∑ k, w * u k := by rw [← Finset.mul_sum]; exact mul_pos hw hu
  rw [wind_delivers hv _ _ st hf h, windR, ← net_rest]

/-- (iii) Both divisions together credit 524's pre-pool payoff `netA P a s j · u h j`. -/
theorem divisions_total (P : Setup Sx J Hh) (a : J → ℝ) (s : Sx) (j : J) (u : Hh → J → ℝ) (h : Hh) :
    (1 - a j) * u h j * (eco P).R s j + a j * u h j * altNet P s j = netA P a s j * u h j :=
  tilt_split _ _ a s j (u h j)

/-- (iv) The divisions pay claimants exactly `paidA` per unit. -/
theorem claimants_receive (P : Setup Sx J Hh) (a : J → ℝ) (s : Sx) (j : J) :
    (1 - a j) * ∑ i, pay (owners P.κ P.m P.E.R s j) (bucket P.C s j) i
      + a j * ∑ i, pay (owners P.κ P.m P.B s j) (bucket P.C s j) i = paidA P a s j := by
  have h1 : ∀ s j, 0 ≤ owners P.κ P.m P.E.R s j := fun s j => (EffortCycle.withEffort P.E P.κ P.m P.hκ P.hm).hR s j
  have h2 : ∀ s j, 0 ≤ owners P.κ P.m P.B s j := fun s j => by
    show 0 ≤ EffortContract.pay P.κ P.m P.B (fun _ => 1 / 2) s j
    rw [EffortContract.pay_half P.hκ]
    exact mul_nonneg (div_pos (P.hm j) (by have := P.hκ j; linarith)).le (P.hB s j)
  rw [← paid_pay P.C h1, ← paid_pay P.C h2]
  rfl

/-- (v) The pool layer and the path need nothing more: 524's path, failure included. -/
theorem failure_xpath [Nonempty Hh] (P : Setup Sx J Hh) {δ : Hh → ℝ} (hδ : ∀ h, -1 < δ h) {S0 : Hh → ℝ}
    (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, XStep P δ (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, XStep P δ (T t) (ω t) (T (t + 1))) → T = S :=
  xpath_exists_unique P hδ hS0 ω

end WindDownFull

end

#print axioms WindDownFull.net_rest
#print axioms WindDownFull.paid_pay
#print axioms WindDownFull.division_delivers
#print axioms WindDownFull.claimants_receive
#print axioms WindDownFull.failure_xpath
