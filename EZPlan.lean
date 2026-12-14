import EZBest

/-! Stage 694 (draft): the history-by-history plan theorem (676/677 open item).

676/677 prove the Bellman step at a single node. Here the steps are assembled into a theorem about whole plans on
the event tree. A history is a list of realised states. At history `h` the household faces prices `q h`, payoffs
`R h s j` in the next state `s`, and a certainty equivalent `G h` that is homogeneous, monotone and positive. All of
these can vary arbitrarily across histories (prices, technology, beliefs).

A policy assigns consumption `cp n h W` and a portfolio `zp n h W` to every horizon-left `n`, history `h` and
wealth `W`. Its recursive Epstein–Zin value is
  `Val 0 h W = U W`,
  `Val (n+1) h W = U c + β U (G h (s ↦ U⁻¹ (Val n (h++[s]) W_s)))`,   with `W_s = Σ_j R h s j z_j`.
The value coefficients are `Co 0 h = 1` and `Co (n+1) h = nextA ρ β (m n h) 1`. Here `m n h` is the best weighted
certainty equivalent at `h`, with weights `a_s = Co n (h++[s])^(1/ρ)`; it exists by 693.

(i)   `plan_bound`: EVERY feasible policy has `Val n h W ≤ Co n h · U W` at every history and wealth.
(ii)  `plan_attained`: the explicit policy has `Val n h W = Co n h · U W`. It consumes `W/(1 + kap(β, m n h))`
      and holds the rest in the best portfolio `z*(n, h)`.
(iii) `explicit_feasible`: the explicit policy is feasible.
So the explicit policy is optimal among all feasible plans, history by history (not only one step at a time). In
any environment, not just a stationary one, the portfolio is separated from saving and the consumption rate does not
depend on wealth.

Hypotheses used: `G h` is monotone, homogeneous of degree one, and positive on positive vectors; every `m n h` is
the best value with a best portfolio paying in every state (693 supplies existence).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Finset

namespace EZPlan
open EISPlan EISBox EZHorizon EZHorizonHist

variable {J S : Type*} [Fintype J] [Fintype S]

/-- Inverse felicity: `U⁻¹ x = (ρ x)^(1/ρ)`. -/
def Uinv (ρ x : ℝ) : ℝ := (ρ * x) ^ (1 / ρ)

section env
variable (ρ β : ℝ) (G : List S → (S → ℝ) → ℝ) (R : List S → S → J → ℝ) (q : List S → J → ℝ)

/-- The recursive value of a policy. -/
def Val (cp : ℕ → List S → ℝ → ℝ) (zp : ℕ → List S → ℝ → J → ℝ) : ℕ → List S → ℝ → ℝ
  | 0, _, W => U ρ W
  | n + 1, h, W => U ρ (cp n h W) +
      β * U ρ (G h (fun s => Uinv ρ (Val cp zp n (h ++ [s]) (pay (R h) (zp n h W) s))))

/-- Feasibility: positive consumption, nonnegative holdings, budget, positive wealth in every next state. -/
def Feas (cp : ℕ → List S → ℝ → ℝ) (zp : ℕ → List S → ℝ → J → ℝ) : ℕ → List S → ℝ → Prop
  | 0, _, _ => True
  | n + 1, h, W => 0 < cp n h W ∧ (∀ j, 0 ≤ zp n h W j) ∧ cp n h W + ∑ j, q h j * zp n h W j ≤ W ∧
      (∀ s, 0 < pay (R h) (zp n h W) s) ∧ ∀ s, Feas cp zp n (h ++ [s]) (pay (R h) (zp n h W) s)

/-- Value coefficients from the best values `m`. -/
def Co (m : ℕ → List S → ℝ) : ℕ → List S → ℝ
  | 0, _ => 1
  | n + 1, h => nextA ρ β (m n h) 1

/-- Continuation weights. -/
def wt (m : ℕ → List S → ℝ) (n : ℕ) (h : List S) (s : S) : ℝ := Co ρ β m n (h ++ [s]) ^ (1 / ρ)

/-- The explicit policy. -/
def cstar (m : ℕ → List S → ℝ) (n : ℕ) (h : List S) (W : ℝ) : ℝ := c0 ρ β (m n h) 1 W

def zstar (m : ℕ → List S → ℝ) (zs : ℕ → List S → J → ℝ) (n : ℕ) (h : List S) (W : ℝ) : J → ℝ :=
  (W - c0 ρ β (m n h) 1 W) • zs n h

end env

section lemmas
variable {ρ : ℝ}

lemma rho_U (hρ0 : ρ ≠ 0) (x : ℝ) : ρ * U ρ x = x ^ ρ := by
  unfold U; field_simp

lemma Uinv_AU (hρ0 : ρ ≠ 0) {A W : ℝ} (hA : 0 < A) (hW : 0 < W) :
    Uinv ρ (A * U ρ W) = A ^ (1 / ρ) * W := by
  unfold Uinv
  rw [show ρ * (A * U ρ W) = A * W ^ ρ by rw [← rho_U hρ0]; ring,
    Real.mul_rpow hA.le (Real.rpow_nonneg hW.le _), one_div, Real.rpow_rpow_inv hW.le hρ0]

lemma U_mono {x y : ℝ} (hρ0 : ρ ≠ 0) (hx : 0 < x) (hxy : x ≤ y) : U ρ x ≤ U ρ y := by
  unfold U
  rcases lt_or_gt_of_ne hρ0 with hρ | hρ
  · exact div_le_div_of_nonpos_of_le hρ.le (Real.rpow_le_rpow_of_nonpos hx hxy hρ.le)
  · exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hx.le hxy hρ.le) hρ.le

lemma Uinv_mono {x y : ℝ} (hρ0 : ρ ≠ 0) (hx : 0 < ρ * x) (hy : 0 < ρ * y) (hxy : x ≤ y) :
    Uinv ρ x ≤ Uinv ρ y := by
  unfold Uinv
  rcases lt_or_gt_of_ne hρ0 with hρ | hρ
  · have h1 : ρ * y ≤ ρ * x := by nlinarith
    exact Real.rpow_le_rpow_of_nonpos hy h1 (by rw [one_div]; exact inv_nonpos.2 hρ.le)
  · have h1 : ρ * x ≤ ρ * y := by nlinarith
    exact Real.rpow_le_rpow hx.le h1 (by positivity)

lemma Uinv_pos {x : ℝ} (hx : 0 < ρ * x) : 0 < Uinv ρ x := Real.rpow_pos_of_pos hx _

omit [Fintype S] in
lemma Co_pos {β : ℝ} (hβ : 0 < β) {m : ℕ → List S → ℝ} (hm : ∀ n h, 0 < m n h) (n : ℕ)
    (h : List S) : 0 < Co ρ β m n h := by
  cases n with
  | zero => show (0 : ℝ) < 1; norm_num
  | succ n =>
    show 0 < nextA ρ β (m n h) 1
    exact Real.rpow_pos_of_pos (by linarith [kap_pos (ρ := ρ) (mul_pos hβ one_pos) (hm n h)]) _

end lemmas

section main
variable {ρ β : ℝ} {G : List S → (S → ℝ) → ℝ} {R : List S → S → J → ℝ} {q : List S → J → ℝ}
  {m : ℕ → List S → ℝ}

omit [Fintype S] in
/-- (i) Every feasible policy is bounded by `Co · U W`, at every history. -/
theorem plan_bound (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (hβ : 0 < β)
    (hGmono : ∀ h (v w : S → ℝ), (∀ s, 0 ≤ v s) → (∀ s, v s ≤ w s) → G h v ≤ G h w)
    (hGpos : ∀ h (v : S → ℝ), (∀ s, 0 < v s) → 0 < G h v)
    (_hR : ∀ h s j, 0 ≤ R h s j) (hm : ∀ n h, 0 < m n h)
    (hbound : ∀ n h (z : J → ℝ), (∀ j, 0 ≤ z j) →
      Mt (G h) (wt ρ β m n h) (R h) z ≤ m n h * ∑ j, q h j * z j)
    (cp : ℕ → List S → ℝ → ℝ) (zp : ℕ → List S → ℝ → J → ℝ) :
    ∀ n h W, 0 < W → Feas R q cp zp n h W →
      Val ρ β G R cp zp n h W ≤ Co ρ β m n h * U ρ W ∧ 0 < ρ * Val ρ β G R cp zp n h W := by
  intro n
  induction n with
  | zero =>
    intro h W hW _
    refine ⟨by show U ρ W ≤ 1 * U ρ W; rw [one_mul], ?_⟩
    show 0 < ρ * U ρ W
    rw [rho_U hρ0]; exact Real.rpow_pos_of_pos hW _
  | succ n ih =>
    intro h W hW hF
    obtain ⟨hc, hz, hbud, hpay, hnext⟩ := hF
    set z := zp n h W
    set c := cp n h W
    -- the continuation, state by state
    have hs : ∀ s, Val ρ β G R cp zp n (h ++ [s]) (pay (R h) z s) ≤
        Co ρ β m n (h ++ [s]) * U ρ (pay (R h) z s) ∧
        0 < ρ * Val ρ β G R cp zp n (h ++ [s]) (pay (R h) z s) :=
      fun s => ih (h ++ [s]) _ (hpay s) (hnext s)
    have hCo : ∀ s, 0 < Co ρ β m n (h ++ [s]) := fun s => Co_pos hβ hm n _
    have hAU : ∀ s, 0 < ρ * (Co ρ β m n (h ++ [s]) * U ρ (pay (R h) z s)) := fun s => by
      rw [show ρ * (Co ρ β m n (h ++ [s]) * U ρ (pay (R h) z s)) =
        Co ρ β m n (h ++ [s]) * (ρ * U ρ (pay (R h) z s)) by ring, rho_U hρ0]
      exact mul_pos (hCo s) (Real.rpow_pos_of_pos (hpay s) _)
    have hv : ∀ s, Uinv ρ (Val ρ β G R cp zp n (h ++ [s]) (pay (R h) z s)) ≤
        wt ρ β m n h s * pay (R h) z s := fun s => by
      have := Uinv_mono hρ0 (hs s).2 (hAU s) (hs s).1
      rwa [Uinv_AU hρ0 (hCo s) (hpay s)] at this
    have hvpos : ∀ s, 0 < Uinv ρ (Val ρ β G R cp zp n (h ++ [s]) (pay (R h) z s)) :=
      fun s => Uinv_pos (hs s).2
    set x := G h (fun s => Uinv ρ (Val ρ β G R cp zp n (h ++ [s]) (pay (R h) z s)))
    have hx : 0 < x := hGpos h _ hvpos
    have hxM : x ≤ Mt (G h) (wt ρ β m n h) (R h) z :=
      hGmono h _ _ (fun s => (hvpos s).le) hv
    have hMz : 0 < Mt (G h) (wt ρ β m n h) (R h) z :=
      lt_of_lt_of_le hx hxM
    have hW1 : U ρ c + β * U ρ x ≤ U ρ c + β * 1 * U ρ (Mt (G h) (wt ρ β m n h) (R h) z) := by
      have := U_mono hρ0 hx hxM
      nlinarith
    have hstep := hist_step hρ1 hρ0 hβ one_pos (hm n h) hW (hbound n h) hc hz hbud hMz
    refine ⟨?_, ?_⟩
    · show U ρ c + β * U ρ x ≤ nextA ρ β (m n h) 1 * U ρ W
      linarith
    · show 0 < ρ * (U ρ c + β * U ρ x)
      rw [mul_add, show ρ * (β * U ρ x) = β * (ρ * U ρ x) by ring, rho_U hρ0, rho_U hρ0]
      exact add_pos (Real.rpow_pos_of_pos hc _) (mul_pos hβ (Real.rpow_pos_of_pos hx _))

lemma c0_lt {β μ W : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (hW : 0 < W) :
    0 < c0 ρ β μ 1 W ∧ c0 ρ β μ 1 W < W := by
  have hk := kap_pos (ρ := ρ) (mul_pos hβ one_pos) hμ
  unfold c0
  refine ⟨div_pos hW (by linarith), ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

omit [Fintype S] in
/-- (ii) The explicit policy reaches the bound at every history. -/
theorem plan_attained (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (hβ : 0 < β)
    (hG : ∀ h (v : S → ℝ) (t : ℝ), (∀ s, 0 ≤ v s) → 0 < t → G h (t • v) = t * G h v)
    (hR : ∀ h s j, 0 ≤ R h s j) (hm : ∀ n h, 0 < m n h)
    {zs : ℕ → List S → J → ℝ} (hzs : ∀ n h j, 0 ≤ zs n h j) (hq : ∀ n h, ∑ j, q h j * zs n h j = 1)
    (hMs : ∀ n h, Mt (G h) (wt ρ β m n h) (R h) (zs n h) = m n h)
    (hzpay : ∀ n h s, 0 < pay (R h) (zs n h) s) :
    ∀ n h W, 0 < W →
      Val ρ β G R (cstar ρ β m) (zstar ρ β m zs) n h W = Co ρ β m n h * U ρ W := by
  intro n
  induction n with
  | zero => intro h W _; show U ρ W = 1 * U ρ W; rw [one_mul]
  | succ n ih =>
    intro h W hW
    obtain ⟨_, hlt⟩ := c0_lt (ρ := ρ) hβ (hm n h) hW
    have hgap : 0 < W - c0 ρ β (m n h) 1 W := by linarith
    have hpay : ∀ s, 0 < pay (R h) (zstar ρ β m zs n h W) s := fun s => by
      show 0 < ∑ j, R h s j * ((W - c0 ρ β (m n h) 1 W) • zs n h) j
      have : ∑ j, R h s j * ((W - c0 ρ β (m n h) 1 W) • zs n h) j =
          (W - c0 ρ β (m n h) 1 W) * pay (R h) (zs n h) s := by
        unfold pay; rw [mul_sum]; exact sum_congr rfl fun j _ => by simp [Pi.smul_apply]; ring
      rw [this]; exact mul_pos hgap (hzpay n h s)
    have hcont : (fun s => Uinv ρ (Val ρ β G R (cstar ρ β m) (zstar ρ β m zs) n (h ++ [s])
        (pay (R h) (zstar ρ β m zs n h W) s))) =
        fun s => wt ρ β m n h s * pay (R h) (zstar ρ β m zs n h W) s := by
      funext s
      rw [ih _ _ (hpay s), Uinv_AU hρ0 (Co_pos hβ hm n _) (hpay s)]
      rfl
    have hatt := (hist_attained hρ1 hβ one_pos (hm n h) hW (hG h)
      (fun s => (Real.rpow_pos_of_pos (Co_pos hβ hm n _) _).le) (hR h) (hzs n h) (hq n h)
      (hMs n h)).2
    show U ρ (cstar ρ β m n h W) + β * U ρ (G h _) = nextA ρ β (m n h) 1 * U ρ W
    rw [hcont]
    unfold cstar
    rw [← hatt, mul_one]
    rfl

omit [Fintype S] in
/-- (iii) The explicit policy is feasible. -/
theorem explicit_feasible (hβ : 0 < β) (hm : ∀ n h, 0 < m n h)
    {zs : ℕ → List S → J → ℝ} (hzs : ∀ n h j, 0 ≤ zs n h j) (hq : ∀ n h, ∑ j, q h j * zs n h j = 1)
    (hzpay : ∀ n h s, 0 < pay (R h) (zs n h) s) :
    ∀ n h W, 0 < W → Feas R q (cstar ρ β m) (zstar ρ β m zs) n h W := by
  intro n
  induction n with
  | zero => intro _ _ _; trivial
  | succ n ih =>
    intro h W hW
    obtain ⟨hc, hlt⟩ := c0_lt (ρ := ρ) hβ (hm n h) hW
    have hgap : 0 < W - c0 ρ β (m n h) 1 W := by linarith
    have hpay : ∀ s, 0 < pay (R h) (zstar ρ β m zs n h W) s := fun s => by
      show 0 < ∑ j, R h s j * ((W - c0 ρ β (m n h) 1 W) • zs n h) j
      have : ∑ j, R h s j * ((W - c0 ρ β (m n h) 1 W) • zs n h) j =
          (W - c0 ρ β (m n h) 1 W) * pay (R h) (zs n h) s := by
        unfold pay; rw [mul_sum]; exact sum_congr rfl fun j _ => by simp [Pi.smul_apply]; ring
      rw [this]; exact mul_pos hgap (hzpay n h s)
    refine ⟨hc, fun j => ?_, ?_, hpay, fun s => ih _ _ (hpay s)⟩
    · show 0 ≤ (W - c0 ρ β (m n h) 1 W) * zs n h j
      exact mul_nonneg hgap.le (hzs n h j)
    · show c0 ρ β (m n h) 1 W + ∑ j, q h j * ((W - c0 ρ β (m n h) 1 W) * zs n h j) ≤ W
      rw [show ∑ j, q h j * ((W - c0 ρ β (m n h) 1 W) * zs n h j) =
        (W - c0 ρ β (m n h) 1 W) * ∑ j, q h j * zs n h j by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring, hq n h]
      linarith

end main

end EZPlan

end

#print axioms EZPlan.plan_bound
#print axioms EZPlan.plan_attained
#print axioms EZPlan.explicit_feasible
