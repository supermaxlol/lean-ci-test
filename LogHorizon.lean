import Mathlib

/-! Stage 670 (draft): saving with a long horizon (510's limit "utility looks one period ahead").

Stages 509/510/517 let a household value consumption now and the log certainty equivalent of wealth next period,
`log c + γ E log W'`. Here the household plans over `n` further periods with discount factor `β > 0`:
a plan picks, at every history of states and every wealth, consumption `c` and a portfolio `z ≥ 0` with
`c + q·z ≤ W`; next period's wealth in state `s` is `R s · z`; after the last period wealth is valued by `log`.
Prices `q`, payoffs `R` and state probabilities `π` are the same each period (i.i.d. states).

`ℓ` is the best expected log return per unit spent: `E log(R·z) ≤ ℓ + log(q·z)` for every portfolio, attained by
`z*` with `q·z* = 1` (stage 536/660/666).

(i)   `split`, `step_bound`, `step_attained`: the one-period problem `log c + γ E log(R·z)` has value
      `(1+γ) log W + K γ`, reached by `c = W/(1+γ)` and `z = (γW/(1+γ)) z*`.
(ii)  `plan_bound`: every feasible plan over `n` periods has value at most `a n · log W + b n`, where
      `a n = 1 + β + … + βⁿ` and `b (n+1) = β b n + K(β a n)`.
(iii) `policy_value`: the plan "consume `W / (1 + β a n)`, hold the rest in `z*`" reaches it, so it is optimal.
(iv)  `rate_limit`: for `β < 1` the consumption rate `1/(1 + β a n)` tends to `1 − β` as the horizon grows.

So a household that looks `n` periods ahead behaves exactly like the one-period household of 509/510/517 with
`γ = β a n` (the same portfolio `z*`; only the consumption rate changes), and the infinite-horizon rate is the
limit `γ = β/(1−β)`. Looking one period ahead is no loss of generality for log utility with i.i.d. states.
Not claimed: infinite-horizon optimality as a separate statement (only the limit of the finite-horizon rates);
time-varying prices; other utilities.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Finset Filter Topology

namespace LogHorizon

variable {S J : Type*} [Fintype S] [Fintype J]

/-- Wealth in state `s` from portfolio `z`. -/
def ret (R : S → J → ℝ) (z : J → ℝ) (s : S) : ℝ := ∑ j, R s j * z j

/-- Cost of a portfolio. -/
def cost (q : J → ℝ) (z : J → ℝ) : ℝ := ∑ j, q j * z j

/-- Expected log wealth. -/
def L (π : S → ℝ) (R : S → J → ℝ) (z : J → ℝ) : ℝ := ∑ s, π s * Real.log (ret R z s)

/-- The constant of the one-period value. -/
def K (ℓ γ : ℝ) : ℝ := γ * ℓ + γ * Real.log γ - (1 + γ) * Real.log (1 + γ)

/-- (i) Splitting wealth between consumption and saving. -/
theorem split {γ W c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hcW : c < W) :
    Real.log c + γ * Real.log (W - c) ≤
      (1 + γ) * Real.log W + γ * Real.log γ - (1 + γ) * Real.log (1 + γ) := by
  have hW : 0 < W := hc.trans hcW
  have h1γ : 0 < 1 + γ := by linarith
  set a1 := W / (1 + γ) with ha1
  set a2 := γ * W / (1 + γ) with ha2
  have ha1p : 0 < a1 := div_pos hW h1γ
  have ha2p : 0 < a2 := div_pos (mul_pos hγ hW) h1γ
  have e1 := Real.log_le_sub_one_of_pos (div_pos hc ha1p)
  have e2 := Real.log_le_sub_one_of_pos (div_pos (sub_pos.2 hcW) ha2p)
  rw [Real.log_div hc.ne' ha1p.ne'] at e1
  rw [Real.log_div (sub_pos.2 hcW).ne' ha2p.ne'] at e2
  have l1 : Real.log a1 = Real.log W - Real.log (1 + γ) := Real.log_div hW.ne' h1γ.ne'
  have l2 : Real.log a2 = Real.log γ + Real.log W - Real.log (1 + γ) := by
    rw [ha2, Real.log_div (mul_pos hγ hW).ne' h1γ.ne', Real.log_mul hγ.ne' hW.ne']
  have lin : c / a1 - 1 + γ * ((W - c) / a2 - 1) = 0 := by
    rw [ha1, ha2]; field_simp; ring
  have e2' := mul_le_mul_of_nonneg_left e2 hγ.le
  nlinarith [e1, e2', l1, l2, lin]

/-- Equality in `split` at `c = W/(1+γ)`. -/
theorem split_eq {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    Real.log (W / (1 + γ)) + γ * Real.log (W - W / (1 + γ)) =
      (1 + γ) * Real.log W + γ * Real.log γ - (1 + γ) * Real.log (1 + γ) := by
  have h1γ : 0 < 1 + γ := by linarith
  have hs : W - W / (1 + γ) = γ * W / (1 + γ) := by field_simp; ring
  rw [hs, Real.log_div hW.ne' h1γ.ne', Real.log_div (mul_pos hγ hW).ne' h1γ.ne',
    Real.log_mul hγ.ne' hW.ne']
  ring

variable {π : S → ℝ} {R : S → J → ℝ} {q : J → ℝ} {ℓ : ℝ}

/-- (i) The one-period bound. -/
theorem step_bound
    (hbound : ∀ z : J → ℝ, (∀ j, 0 ≤ z j) → 0 < cost q z → (∀ s, 0 < ret R z s) →
      L π R z ≤ ℓ + Real.log (cost q z))
    {γ W c : ℝ} {z : J → ℝ} (hγ : 0 < γ) (hc : 0 < c) (hz : ∀ j, 0 ≤ z j) (hcost : 0 < cost q z)
    (hret : ∀ s, 0 < ret R z s) (hbud : c + cost q z ≤ W) :
    Real.log c + γ * L π R z ≤ (1 + γ) * Real.log W + K ℓ γ := by
  have hcW : c < W := by linarith
  have h1 := hbound z hz hcost hret
  have h2 : Real.log (cost q z) ≤ Real.log (W - c) := Real.log_le_log hcost (by linarith)
  have h3 := split hγ hc hcW
  have h4 : γ * L π R z ≤ γ * ℓ + γ * Real.log (W - c) := by nlinarith
  unfold K; linarith

omit [Fintype S] in
lemma ret_smul (t : ℝ) (z : J → ℝ) (s : S) : ret R (t • z) s = t * ret R z s := by
  unfold ret; rw [mul_sum]; exact sum_congr rfl fun j _ => by simp [Pi.smul_apply, smul_eq_mul]; ring

lemma cost_smul (t : ℝ) (z : J → ℝ) : cost q (t • z) = t * cost q z := by
  unfold cost; rw [mul_sum]; exact sum_congr rfl fun j _ => by simp [Pi.smul_apply, smul_eq_mul]; ring

lemma L_smul (hπ1 : ∑ s, π s = 1) {t : ℝ} (ht : 0 < t) {z : J → ℝ} (hret : ∀ s, 0 < ret R z s) :
    L π R (t • z) = Real.log t + L π R z := by
  unfold L
  have : ∀ s, π s * Real.log (ret R (t • z) s) = π s * Real.log t + π s * Real.log (ret R z s) := fun s => by
    rw [ret_smul, Real.log_mul ht.ne' (hret s).ne']; ring
  rw [sum_congr rfl fun s _ => this s, sum_add_distrib, ← sum_mul, hπ1, one_mul]

/-- (i) The one-period bound is attained. -/
theorem step_attained (hπ1 : ∑ s, π s = 1) {zs : J → ℝ} (hzs : ∀ j, 0 ≤ zs j) (hq : cost q zs = 1)
    (hrs : ∀ s, 0 < ret R zs s) (hLs : L π R zs = ℓ) {γ W : ℝ} (hγ : 0 < γ) (hW : 0 < W) :
    let c := W / (1 + γ)
    let z := (γ * W / (1 + γ)) • zs
    0 < c ∧ (∀ j, 0 ≤ z j) ∧ 0 < cost q z ∧ (∀ s, 0 < ret R z s) ∧ c + cost q z = W ∧
      Real.log c + γ * L π R z = (1 + γ) * Real.log W + K ℓ γ := by
  intro c z
  have h1γ : 0 < 1 + γ := by linarith
  have ht : 0 < γ * W / (1 + γ) := div_pos (mul_pos hγ hW) h1γ
  have hs : W - W / (1 + γ) = γ * W / (1 + γ) := by field_simp; ring
  refine ⟨div_pos hW h1γ, fun j => ?_, ?_, fun s => ?_, ?_, ?_⟩
  · simp only [z, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg ht.le (hzs j)
  · simp only [z]; rw [cost_smul, hq, mul_one]; exact ht
  · simp only [z]; rw [ret_smul]; exact mul_pos ht (hrs s)
  · simp only [c, z]; rw [cost_smul, hq, mul_one, ← hs]; ring
  · simp only [c, z]
    rw [L_smul hπ1 ht hrs, hLs, ← hs]
    have := split_eq hγ hW
    unfold K; linarith

/-! Many periods. -/

/-- `a n = 1 + β + … + βⁿ`. -/
def a (β : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n + 1), β ^ i

lemma a_zero (β : ℝ) : a β 0 = 1 := by simp [a]

lemma a_succ (β : ℝ) (n : ℕ) : a β (n + 1) = 1 + β * a β n := by
  unfold a
  rw [sum_range_succ', pow_zero, mul_sum, add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by ring

lemma one_le_a {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : 1 ≤ a β n := by
  induction n with
  | zero => rw [a_zero]
  | succ n ih => rw [a_succ]; nlinarith

/-- The constants `b`. -/
def b (β ℓ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => β * b β ℓ n + K ℓ (β * a β n)

/-- A plan: given periods remaining after this one, the history and wealth, choose consumption and portfolio. -/
abbrev Plan (S J : Type*) := ℕ → List S → ℝ → ℝ × (J → ℝ)

/-- Value of a plan over `n` periods. -/
def val (π : S → ℝ) (R : S → J → ℝ) (β : ℝ) (P : Plan S J) : ℕ → List S → ℝ → ℝ
  | 0, _, W => Real.log W
  | n + 1, h, W => Real.log (P n h W).1 + β * ∑ s, π s * val π R β P n (s :: h) (ret R (P n h W).2 s)

/-- Feasible plans. -/
def Feasible (q : J → ℝ) (R : S → J → ℝ) (P : Plan S J) : Prop :=
  ∀ n h W, 0 < W → 0 < (P n h W).1 ∧ (∀ j, 0 ≤ (P n h W).2 j) ∧ 0 < cost q (P n h W).2 ∧
    (∀ s, 0 < ret R (P n h W).2 s) ∧ (P n h W).1 + cost q (P n h W).2 ≤ W

lemma exp_affine (hπ1 : ∑ s, π s = 1) (A B : ℝ) (z : J → ℝ) :
    ∑ s, π s * (A * Real.log (ret R z s) + B) = A * L π R z + B := by
  unfold L
  have : ∀ s, π s * (A * Real.log (ret R z s) + B) = A * (π s * Real.log (ret R z s)) + π s * B :=
    fun s => by ring
  rw [sum_congr rfl fun s _ => this s, sum_add_distrib, ← mul_sum, ← sum_mul, hπ1, one_mul]

/-- (ii) Every feasible plan is bounded by `a n log W + b n`. -/
theorem plan_bound (hπ : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1)
    (hbound : ∀ z : J → ℝ, (∀ j, 0 ≤ z j) → 0 < cost q z → (∀ s, 0 < ret R z s) →
      L π R z ≤ ℓ + Real.log (cost q z))
    {β : ℝ} (hβ : 0 < β) {P : Plan S J} (hP : Feasible q R P) :
    ∀ n h W, 0 < W → val π R β P n h W ≤ a β n * Real.log W + b β ℓ n := by
  intro n
  induction n with
  | zero => intro h W _; simp [val, a_zero, b]
  | succ n ih =>
    intro h W hW
    obtain ⟨hc, hz, hcost, hret, hbud⟩ := hP n h W hW
    have hsum : ∑ s, π s * val π R β P n (s :: h) (ret R (P n h W).2 s) ≤
        ∑ s, π s * (a β n * Real.log (ret R (P n h W).2 s) + b β ℓ n) :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ih _ _ (hret s)) (hπ s)
    rw [exp_affine hπ1] at hsum
    have hγ : 0 < β * a β n := mul_pos hβ (by linarith [one_le_a hβ.le n])
    have hstep := step_bound hbound hγ hc hz hcost hret hbud
    show Real.log (P n h W).1 + β * ∑ s, π s * val π R β P n (s :: h) (ret R (P n h W).2 s) ≤ _
    rw [a_succ]
    simp only [b]
    nlinarith [mul_le_mul_of_nonneg_left hsum hβ.le]

/-- The policy: consume `W/(1 + β a n)`, hold the rest in `z*`. -/
def pol (β : ℝ) (zs : J → ℝ) : Plan S J := fun n _ W =>
  (W / (1 + β * a β n), (β * a β n * W / (1 + β * a β n)) • zs)

/-- (iii) The policy is feasible and reaches the bound, so it is optimal. -/
theorem policy_value (hπ1 : ∑ s, π s = 1) {zs : J → ℝ} (hzs : ∀ j, 0 ≤ zs j) (hq : cost q zs = 1)
    (hrs : ∀ s, 0 < ret R zs s) (hLs : L π R zs = ℓ) {β : ℝ} (hβ : 0 < β) :
    Feasible q R (pol β zs) ∧
      ∀ n h W, 0 < W → val π R β (pol β zs) n h W = a β n * Real.log W + b β ℓ n := by
  have hγ : ∀ n, 0 < β * a β n := fun n => mul_pos hβ (by linarith [one_le_a hβ.le n])
  constructor
  · intro n h W hW
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := step_attained hπ1 hzs hq hrs hLs (hγ n) hW
    exact ⟨h1, h2, h3, h4, h5.le⟩
  · intro n
    induction n with
    | zero => intro h W _; simp [val, a_zero, b]
    | succ n ih =>
      intro h W hW
      obtain ⟨-, -, -, h4, -, h6⟩ := step_attained hπ1 hzs hq hrs hLs (hγ n) hW
      show Real.log (W / (1 + β * a β n)) +
        β * ∑ s, π s * val π R β (pol β zs) n (s :: h)
          (ret R ((β * a β n * W / (1 + β * a β n)) • zs) s) = _
      rw [sum_congr rfl fun s _ => by rw [ih _ _ (h4 s)], exp_affine hπ1, a_succ]
      simp only [b] at h6 ⊢
      linarith

/-- (iv) The consumption rate tends to `1 − β`. -/
theorem rate_limit {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun n => 1 / (1 + β * a β n)) atTop (𝓝 (1 - β)) := by
  have hne : β - 1 ≠ 0 := by linarith
  have hform : ∀ n, 1 + β * a β n = (β ^ (n + 2) - 1) / (β - 1) := fun n => by
    rw [← a_succ]; unfold a; rw [geom_sum_eq (by linarith : β ≠ 1)]
  have hp : Tendsto (fun n : ℕ => β ^ (n + 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).comp (tendsto_add_atTop_nat 2)
  have hlim : Tendsto (fun n : ℕ => (β ^ (n + 2) - 1) / (β - 1)) atTop (𝓝 ((0 - 1) / (β - 1))) :=
    (hp.sub_const 1).div_const (β - 1)
  have hl0 : (0 - 1) / (β - 1) ≠ 0 := div_ne_zero (by norm_num) hne
  have hinv := hlim.inv₀ hl0
  have hval : ((0 - 1) / (β - 1))⁻¹ = 1 - β := by field_simp; ring
  rw [hval] at hinv
  refine hinv.congr fun n => ?_
  rw [hform, one_div]

end LogHorizon

end

#print axioms LogHorizon.plan_bound
#print axioms LogHorizon.policy_value
#print axioms LogHorizon.rate_limit
