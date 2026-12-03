import EndogenousCycle
import PoolVote
import SavingChoice

/-! Stage 497 (draft): the recurring economy with private losses, a voted pool and chosen saving.

Stage 491 took the saving and pooling rates as rules. Here each period runs as follows. Savings fix the
stage-490 equilibrium. Before the state is known, households vote on a pooling rate (stage 494),
with equal votes. A state is realised; household `h` keeps the fraction `z h s ∈ (0,1]` of its
portfolio payoff, the rest being a private loss, and receives its share of founders' surplus. The
pool operates at the voted rate. Household `h` then consumes and saves by stage 493.

(i) `loss_neutral`: private losses do not change the household's optimal portfolio, so the
    equilibrium of stage 490 stands when portfolios are chosen on own payoffs.
(ii) `rate_undefeated`: the rate used is in `[0,1]` and no rival rate defeats it.
(iii) `saving_optimal`: the saving rule is the household's optimum at next period's prices.
(iv) `vpath_exists_unique`: each sequence of states gives exactly one path of savings, all positive
     (given the rule that selects among undefeated rates).
(v) `vaccounts`: incomes, private losses and real costs add up to output plus savings spent.
(vi) `pool_balances`: the pool pays out exactly what it collects.
(vii) `vtotal_step`: total savings are bounded as in stage 491.

Limits: households do not foresee the pool or the surplus when choosing portfolios and saving, and
do not foresee future votes. `E.β`, `E.τ` of stage 491 are not used. The project list, unit payoffs,
beliefs, `z`, and founders' shares are primitives. No growth claim. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace VotedCycle
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (i) Private losses shift utility by a constant, so `Kelly` portfolios stay optimal. -/
theorem loss_neutral {π z : Sx → ℝ} {R : Sx → J → ℝ} {S : ℝ} {q u v : J → ℝ}
    (hk : Kelly π R S q u) (hS : 0 < S) (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1)
    (hz : ∀ s, 0 < z s) (hv : ∀ j, 0 ≤ v j) (hWv : ∀ s, 0 < W R v s)
    (hbud : ∑ j, q j * v j ≤ S) :
    ∑ s, π s * Real.log (z s * W R v s) ≤ ∑ s, π s * Real.log (z s * W R u s) := by
  have e : ∀ x : J → ℝ, (∀ s, 0 < W R x s) →
      ∑ s, π s * Real.log (z s * W R x s) = ∑ s, π s * Real.log (z s) + EU π R x := by
    intro x hx
    unfold EU
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Real.log_mul (hz s).ne' (hx s).ne', mul_add]
  rw [e v hWv, e u hk.wpos]
  linarith [kelly_kkt_optimal hk hS hπ hπ1 hv hWv hbud]

/-- Income after private loss. -/
def inc (E : Economy Sx J Hh) (z : Hh → Sx → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh) (s : Sx) : ℝ :=
  z h s * W E.R (u h) s + E.ς h * surplus E q u

/-- A pooling rate that no rival defeats under equal votes. -/
def Undefeated (π y : Hh → Sx → ℝ) (m : ℝ) : Prop :=
  m ∈ Icc (0 : ℝ) 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1, (Fintype.card Hh : ℝ) ≤ 2 * (Finset.univ.filter
    (fun k => PoolVote.V (π k) (y k) (PoolVote.mean y) x
      ≤ PoolVote.V (π k) (y k) (PoolVote.mean y) m)).card

/-- The rate used: a fixed selection of an undefeated rate from the profile of prospects. -/
def rate (π y : Hh → Sx → ℝ) : ℝ := if h : ∃ m, Undefeated π y m then h.choose else 0

theorem undefeated_exists [Nonempty Hh] {π y : Hh → Sx → ℝ} (hπ : ∀ h s, 0 ≤ π h s)
    (hy : ∀ h s, 0 < y h s) : ∃ m, Undefeated π y m := by
  obtain ⟨m, hm, hc, _⟩ := PoolVote.pool_vote (w := fun _ => (1 : ℝ)) hπ hy fun _ => zero_le_one
  refine ⟨m, hm, fun x hx => ?_⟩
  have := hc x hx
  simpa [Finset.card_univ] using this

/-- (ii) The rate used is undefeated. -/
theorem rate_undefeated [Nonempty Hh] {π y : Hh → Sx → ℝ} (hπ : ∀ h s, 0 ≤ π h s)
    (hy : ∀ h s, 0 < y h s) : Undefeated π y (rate π y) := by
  have h := undefeated_exists hπ hy
  unfold rate
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Resources after the pool. -/
def pooled (E : Economy Sx J Hh) (z : Hh → Sx → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh) (s : Sx) :
    ℝ :=
  PoolVote.after (inc E z q u h) (PoolVote.mean (inc E z q u)) (rate E.π (inc E z q u)) s

/-- One period. -/
def VStep (E : Economy Sx J Hh) (z : Hh → Sx → ℝ) (γ : Hh → ℝ) (S : Hh → ℝ) (s : Sx)
    (S' : Hh → ℝ) : Prop :=
  ∃ q u, Eqm E S q u ∧ ∀ h, S' h = γ h * pooled E z q u h s / (1 + γ h)

theorem inc_pos (E : Economy Sx J Hh) {z : Hh → Sx → ℝ} (hz : ∀ h s, 0 < z h s) {S : Hh → ℝ}
    {q : J → ℝ} {u : Hh → J → ℝ} (e : Eqm E S q u) (h : Hh) (s : Sx) : 0 < inc E z q u h s :=
  add_pos_of_pos_of_nonneg (mul_pos (hz h s) ((e.kelly h).wpos s))
    (mul_nonneg (E.hς h) (surplus_nonneg E e))

theorem pooled_pos [Nonempty Hh] (E : Economy Sx J Hh) {z : Hh → Sx → ℝ} (hz : ∀ h s, 0 < z h s)
    {S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ} (e : Eqm E S q u) (h : Hh) (s : Sx) :
    0 < pooled E z q u h s :=
  PoolVote.after_pos (inc_pos E hz e h) (PoolVote.mean_pos (inc_pos E hz e))
    (rate_undefeated (fun h s => (E.hπ h s).le) (inc_pos E hz e)).1 s

theorem vstep_exists [Nonempty Hh] (E : Economy Sx J Hh) (z : Hh → Sx → ℝ) (γ : Hh → ℝ)
    {S : Hh → ℝ} (hS : ∀ h, 0 < S h) (s : Sx) : ∃ S', VStep E z γ S s S' := by
  obtain ⟨q, u, e⟩ := sel_exists E.hθ E.hc E.hK hS E.hπ E.hπ1 E.hR E.hcov E.hpay
  exact ⟨_, q, u, e, fun _ => rfl⟩

theorem vstep_pos [Nonempty Hh] (E : Economy Sx J Hh) {z : Hh → Sx → ℝ} (hz : ∀ h s, 0 < z h s)
    {γ : Hh → ℝ} (hγ : ∀ h, 0 < γ h) {S S' : Hh → ℝ} {s : Sx} (h : VStep E z γ S s S') (k : Hh) :
    0 < S' k := by
  obtain ⟨q, u, e, hn⟩ := h
  rw [hn]
  exact div_pos (mul_pos (hγ k) (pooled_pos E hz e k s)) (by linarith [hγ k])

theorem surplus_unique (E : Economy Sx J Hh) {S : Hh → ℝ} (hS : ∀ h, 0 < S h) {q q' : J → ℝ}
    {u u' : Hh → J → ℝ} (e : Eqm E S q u) (e' : Eqm E S q' u') :
    surplus E q u = surplus E q' u' := by
  obtain ⟨_, hX, hq⟩ := sel_unique E.hθ hS E.hπ E.hπ1 e e'
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold realCost
  rw [← hX j]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun h (_ : h ∈ Finset.univ) =>
    (e.kelly h).nonneg j) with h0 | h0
  · rw [← h0]; ring
  · rw [hq j h0]

theorem vstep_unique (E : Economy Sx J Hh) (z : Hh → Sx → ℝ) (γ : Hh → ℝ) {S : Hh → ℝ}
    (hS : ∀ h, 0 < S h) {s : Sx} {S1 S2 : Hh → ℝ} (h1 : VStep E z γ S s S1)
    (h2 : VStep E z γ S s S2) : S1 = S2 := by
  obtain ⟨q, u, e, hn⟩ := h1
  obtain ⟨q', u', e', hn'⟩ := h2
  have hW := (sel_unique E.hθ hS E.hπ E.hπ1 e e').1
  have hinc : inc E z q u = inc E z q' u' := by
    funext h t
    unfold inc
    rw [hW h t, surplus_unique E hS e e']
  funext h
  rw [hn h, hn' h]
  unfold pooled
  rw [hinc]

/-- (iii) The saving rule is the household's optimum. -/
theorem saving_optimal [Nonempty Hh] (E : Economy Sx J Hh) {z : Hh → Sx → ℝ}
    (hz : ∀ h s, 0 < z h s) {γ : Hh → ℝ} (hγ : ∀ h, 0 < γ h) {S S' : Hh → ℝ} {s : Sx}
    {q : J → ℝ} {u : Hh → J → ℝ} (e : Eqm E S q u)
    (hS' : ∀ h, S' h = γ h * pooled E z q u h s / (1 + γ h))
    {q' : J → ℝ} {u' : Hh → J → ℝ} (e' : Eqm E S' q' u') (h : Hh) {c : ℝ} {v : J → ℝ}
    (hc : 0 < c) (hv : ∀ j, 0 ≤ v j) (hWv : ∀ t, 0 < W E.R v t)
    (hb : c + ∑ j, q' j * v j ≤ pooled E z q u h s) :
    SavingChoice.U (γ h) (E.π h) E.R c v
      ≤ SavingChoice.U (γ h) (E.π h) E.R (pooled E z q u h s / (1 + γ h)) (u' h) :=
  SavingChoice.joint_optimal (hγ h) (pooled_pos E hz e h s) (hS' h ▸ e'.kelly h)
    (fun t => (E.hπ h t).le) (E.hπ1 h) hc hv hWv hb

/-- (iv) Exactly one path for each sequence of states. -/
theorem vpath_exists_unique [Nonempty Hh] (E : Economy Sx J Hh) {z : Hh → Sx → ℝ}
    (hz : ∀ h s, 0 < z h s) {γ : Hh → ℝ} (hγ : ∀ h, 0 < γ h) {S0 : Hh → ℝ}
    (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, VStep E z γ (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, VStep E z γ (T t) (ω t) (T (t + 1))) → T = S := by
  choose f hf using fun (S : {S : Hh → ℝ // ∀ h, 0 < S h}) (s : Sx) => vstep_exists E z γ S.2 s
  let g : ℕ → {S : Hh → ℝ // ∀ h, 0 < S h} := fun t =>
    Nat.rec ⟨S0, hS0⟩ (fun n S => ⟨f S (ω n), vstep_pos E hz hγ (hf S (ω n))⟩) t
  have hstep : ∀ t, VStep E z γ (g t).1 (ω t) (g (t + 1)).1 := fun t => hf (g t) (ω t)
  refine ⟨fun t => (g t).1, ⟨rfl, hstep⟩, fun t => (g t).2, fun T hT => ?_⟩
  funext t
  induction t with
  | zero => exact hT.1
  | succ n ih =>
      have h1 := hT.2 n
      rw [ih] at h1
      exact vstep_unique E z γ (g n).2 h1 (hstep n)

/-- (v) Accounts with private losses. -/
theorem vaccounts (E : Economy Sx J Hh) (z : Hh → Sx → ℝ) {S : Hh → ℝ} {q : J → ℝ}
    {u : Hh → J → ℝ} (e : Eqm E S q u) (s : Sx) :
    ∑ h, inc E z q u h s + ∑ h, (1 - z h s) * W E.R (u h) s + ∑ j, realCost E u j
      = ∑ j, E.R s j * (∑ h, u h j) + ∑ h, S h := by
  rw [← accounts E e s, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold inc income
  ring

/-- (vi) The pool pays out what it collects. -/
theorem pool_balances [Nonempty Hh] (E : Economy Sx J Hh) (z : Hh → Sx → ℝ) (q : J → ℝ)
    (u : Hh → J → ℝ) (s : Sx) : ∑ h, pooled E z q u h s = ∑ h, inc E z q u h s := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold pooled PoolVote.after PoolVote.mean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- (vii) One-period bound on total savings. -/
theorem vtotal_step [Nonempty Hh] (E : Economy Sx J Hh) {z : Hh → Sx → ℝ}
    (hz : ∀ h s, 0 < z h s) (hz1 : ∀ h s, z h s ≤ 1) {γ : Hh → ℝ} {b M : ℝ}
    (hb0 : 0 ≤ b) (hb : ∀ h, γ h / (1 + γ h) ≤ b) (hM : ∀ s, ∑ j, E.R s j * E.K j ≤ M)
    {S S' : Hh → ℝ} {s : Sx} (h : VStep E z γ S s S') :
    ∑ h, S' h ≤ b * (M + ∑ h, S h) := by
  obtain ⟨q, u, e, hn⟩ := h
  simp only [hn]
  have h1 : ∑ h, γ h * pooled E z q u h s / (1 + γ h) ≤ b * ∑ h, pooled E z q u h s := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (hb h) (pooled_pos E hz e h s).le
  refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hb0)
  rw [pool_balances]
  have h2 := vaccounts E z e s
  have h3 : 0 ≤ ∑ h, (1 - z h s) * W E.R (u h) s := Finset.sum_nonneg fun h _ =>
    mul_nonneg (sub_nonneg.2 (hz1 h s)) ((e.kelly h).wpos s).le
  have h4 : 0 ≤ ∑ j, realCost E u j := Finset.sum_nonneg fun j _ => by
    have h5 : 0 ≤ ∑ h, u h j := Finset.sum_nonneg fun h _ => (e.kelly h).nonneg j
    exact add_nonneg (mul_nonneg (E.hc j) h5)
      (div_nonneg (sq_nonneg _) (by have := E.hθ j; linarith))
  have h6 : ∑ j, E.R s j * (∑ h, u h j) ≤ ∑ j, E.R s j * E.K j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by rw [e.clears j]; exact min_le_right _ _) (E.hR s j)
  linarith [hM s]

end VotedCycle

end

#print axioms VotedCycle.loss_neutral
#print axioms VotedCycle.undefeated_exists
#print axioms VotedCycle.rate_undefeated
#print axioms VotedCycle.vstep_exists
#print axioms VotedCycle.vstep_pos
#print axioms VotedCycle.vstep_unique
#print axioms VotedCycle.saving_optimal
#print axioms VotedCycle.vpath_exists_unique
#print axioms VotedCycle.vaccounts
#print axioms VotedCycle.pool_balances
#print axioms VotedCycle.vtotal_step
