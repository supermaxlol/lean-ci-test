import Mathlib

/-!
# Stage 391: strictly convex, strictly monotone rationalisation from Afriat potentials

Stage 379 rationalised continuous excess demand with continuous, weakly monotone, quasi-concave
utilities. Its level sets are cones with apex at the endowment (every budget hyperplane passes
through the endowment), so strict convexity fails. This file proves the reduction that turns
**continuous Afriat potentials with a margin** into a utility that is **strictly concave** and
**strictly monotone**, and has each observed bundle as the **unique** maximiser on its budget.

Setting: a compact space of prices `P`, prices `pr p : Fin n → ℝ`, observed bundles `x p`,
potentials `U p` and `lam p ≥ 0`, a curvature function `φ` with `φ 0 = 0`, and

  `term p y = U p + lam p · Σ_i pr p i (y i − x p i) − φ (y − x p)`,  `u y = inf_p term p y`.

## What is proved

* `attain`: the infimum is attained (compactness, continuity in `p`).
* `u_at`: under the margin `U p ≤ term p' (x p)` for all `p, p'`, `u (x p) = U p`.
* `unique_max`: if moreover `φ v > 0` for `v ≠ 0`, every other bundle on or inside the budget of
  `p` is strictly worse: `x p` is the unique maximiser.
* `strictMono_u`, `strictConcave_u`: if every `term p` is strictly increasing / strictly concave,
  so is `u` (because the infimum is attained).
* `term_strictConcave`: `term p` is strictly concave whenever `φ` is strictly convex.

## Limits (stated honestly)

Limit (ii) is now closed: `exists_phi` builds a continuous, strictly convex `φ` with `φ 0 = 0`,
`φ > 0` off `0`, the margin, and strictly increasing terms, from potentials with a **strict
slack** (`≥ 0` always, `> 0` when `x p ≠ x p'`), `lam > 0` and positive prices. `φ = ψ ∘ h`, with
`h v = Σ (√(1 + v_i²) − 1)` and `ψ` the convex minorant of the slack (supremum of affine maps of
slope `≤ L`). `strict_rationalisation` combines it with the reduction.

Still open, so this is not yet strict SMD: (i) **constructing** continuous potentials `U, lam`
with that strict slack for the Debreu agents of the SMD decomposition (a continuous Afriat
theorem for infinitely many observations, with strict inequalities).

Update (2026-11-21): `StrictPotentials.lean` constructs such potentials when the excess-demand
map `z` is bounded and Lipschitz (7 clean audits, 0 sorryAx). The general continuous case is
still open.
-/

noncomputable section

open Finset Set

namespace StrictRationalisation

variable {n : ℕ} {P : Type*} [TopologicalSpace P] [CompactSpace P] [Nonempty P]

def term (U lam : P → ℝ) (pr x : P → Fin n → ℝ) (φ : (Fin n → ℝ) → ℝ) (p : P)
    (y : Fin n → ℝ) : ℝ :=
  U p + lam p * ∑ i, pr p i * (y i - x p i) - φ (y - x p)

def u (U lam : P → ℝ) (pr x : P → Fin n → ℝ) (φ : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ⨅ p, term U lam pr x φ p y

variable {U lam : P → ℝ} {pr x : P → Fin n → ℝ} {φ : (Fin n → ℝ) → ℝ}

omit [CompactSpace P] [Nonempty P] in
theorem cont_term (hU : Continuous U) (hl : Continuous lam) (hpr : Continuous pr)
    (hx : Continuous x) (hφ : Continuous φ) (y : Fin n → ℝ) :
    Continuous fun p => term U lam pr x φ p y := by
  unfold term
  have h1 : ∀ i, Continuous fun p => pr p i := fun i => (continuous_apply i).comp hpr
  have h2 : ∀ i, Continuous fun p => x p i := fun i => (continuous_apply i).comp hx
  have h3 : Continuous fun p => y - x p := continuous_const.sub hx
  have h4 : Continuous fun p => ∑ i, pr p i * (y i - x p i) :=
    continuous_finsetSum _ fun i _ => (h1 i).mul (continuous_const.sub (h2 i))
  exact (hU.add (hl.mul h4)).sub (hφ.comp h3)

/-- **The infimum is attained.** -/
theorem attain (hU : Continuous U) (hl : Continuous lam) (hpr : Continuous pr)
    (hx : Continuous x) (hφ : Continuous φ) (y : Fin n → ℝ) :
    ∃ p0, u U lam pr x φ y = term U lam pr x φ p0 y ∧ ∀ p, term U lam pr x φ p0 y ≤
      term U lam pr x φ p y := by
  obtain ⟨p0, -, hp0⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (cont_term hU hl hpr hx hφ y).continuousOn
  have hmin : ∀ p, term U lam pr x φ p0 y ≤ term U lam pr x φ p y :=
    fun p => isMinOn_iff.mp hp0 p (mem_univ p)
  have hbdd : BddBelow (range fun p => term U lam pr x φ p y) :=
    ⟨term U lam pr x φ p0 y, by rintro _ ⟨p, rfl⟩; exact hmin p⟩
  exact ⟨p0, le_antisymm (ciInf_le hbdd p0) (le_ciInf hmin), hmin⟩

theorem u_le (hU : Continuous U) (hl : Continuous lam) (hpr : Continuous pr)
    (hx : Continuous x) (hφ : Continuous φ) (y : Fin n → ℝ) (p : P) :
    u U lam pr x φ y ≤ term U lam pr x φ p y := by
  obtain ⟨p0, h0, hmin⟩ := attain hU hl hpr hx hφ y
  rw [h0]; exact hmin p

/-- **The observed bundle has utility `U p`.** -/
theorem u_at (hU : Continuous U) (hl : Continuous lam) (hpr : Continuous pr)
    (hx : Continuous x) (hφ : Continuous φ) (hφ0 : φ 0 = 0)
    (hmargin : ∀ p p', U p ≤ term U lam pr x φ p' (x p)) (p : P) :
    u U lam pr x φ (x p) = U p := by
  apply le_antisymm
  · have h := u_le hU hl hpr hx hφ (x p) p
    have : term U lam pr x φ p (x p) = U p := by simp [term, hφ0]
    linarith
  · exact le_ciInf fun p' => hmargin p p'

/-- **Unique maximiser on the budget.** -/
theorem unique_max (hU : Continuous U) (hl : Continuous lam) (hpr : Continuous pr)
    (hx : Continuous x) (hφ : Continuous φ) (hφ0 : φ 0 = 0) (hφpos : ∀ v, v ≠ 0 → 0 < φ v)
    (hlam : ∀ p, 0 ≤ lam p) (hmargin : ∀ p p', U p ≤ term U lam pr x φ p' (x p)) (p : P)
    (y : Fin n → ℝ) (hy : ∑ i, pr p i * (y i - x p i) ≤ 0) (hne : y ≠ x p) :
    u U lam pr x φ y < u U lam pr x φ (x p) := by
  rw [u_at hU hl hpr hx hφ hφ0 hmargin p]
  have h1 := u_le hU hl hpr hx hφ y p
  have h2 : 0 < φ (y - x p) := hφpos _ (sub_ne_zero.mpr hne)
  have h3 : lam p * ∑ i, pr p i * (y i - x p i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hlam p) hy
  unfold term at h1
  linarith

/-- **Strict monotonicity passes to the infimum.** -/
theorem strictMono_u (hU : Continuous U) (hl : Continuous lam) (hpr : Continuous pr)
    (hx : Continuous x) (hφ : Continuous φ) (hmono : ∀ p, StrictMono (term U lam pr x φ p)) :
    StrictMono (u U lam pr x φ) := by
  intro a b hab
  obtain ⟨p0, h0, -⟩ := attain hU hl hpr hx hφ b
  rw [h0]
  exact lt_of_le_of_lt (u_le hU hl hpr hx hφ a p0) (hmono p0 hab)

/-- **Strict concavity passes to the infimum.** -/
theorem strictConcave_u (hU : Continuous U) (hl : Continuous lam) (hpr : Continuous pr)
    (hx : Continuous x) (hφ : Continuous φ)
    (hconc : ∀ p, StrictConcaveOn ℝ univ (term U lam pr x φ p)) :
    StrictConcaveOn ℝ univ (u U lam pr x φ) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ hab s t hs ht hst
  obtain ⟨p0, h0, -⟩ := attain hU hl hpr hx hφ (s • a + t • b)
  rw [h0]
  have h1 := (hconc p0).2 (mem_univ a) (mem_univ b) hab hs ht hst
  have h2 := u_le hU hl hpr hx hφ a p0
  have h3 := u_le hU hl hpr hx hφ b p0
  have h4 : s * u U lam pr x φ a + t * u U lam pr x φ b ≤
      s * term U lam pr x φ p0 a + t * term U lam pr x φ p0 b := by
    nlinarith
  simp only [smul_eq_mul] at h1 ⊢
  linarith

omit [TopologicalSpace P] [CompactSpace P] [Nonempty P] in
/-- **Each term is strictly concave when `φ` is strictly convex.** -/
theorem term_strictConcave (hφ : StrictConvexOn ℝ univ φ) (p : P) :
    StrictConcaveOn ℝ univ (term U lam pr x φ p) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ hab s t hs ht hst
  have hlin : ∑ i, pr p i * ((s • a + t • b) i - x p i) =
      s * ∑ i, pr p i * (a i - x p i) + t * ∑ i, pr p i * (b i - x p i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (pr p i * x p i) * hst
  have hv : s • a + t • b - x p = s • (a - x p) + t • (b - x p) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
  have hne : a - x p ≠ b - x p := fun h => hab (sub_left_injective h)
  have hφs := hφ.2 (mem_univ (a - x p)) (mem_univ (b - x p)) hne hs ht hst
  simp only [smul_eq_mul] at hφs ⊢
  unfold term
  rw [hlin, hv]
  have : U p = s * U p + t * U p := by rw [← add_mul, hst, one_mul]
  nlinarith

/-! ## Constructing `φ` from a strict slack (limit (ii) closed)

Given continuous potentials with a **strict slack** — `U p ≤ U p' + lam p' · ⟨pr p', x p − x p'⟩`,
strictly when `x p ≠ x p'` — we build `φ = ψ ∘ h` with `h v = Σ_i (√(1 + v_i²) − 1)` (strictly
convex, 1-Lipschitz in `ℓ¹`) and `ψ` the supremum of the affine maps of slope in `[0, L]` that stay
below the slack (a convex minorant: convex, `L`-Lipschitz, `ψ 0 = 0`, `ψ > 0` on `(0, ∞)`). -/

def g1 (t : ℝ) : ℝ := Real.sqrt (1 + t ^ 2) - 1

theorem g1_nonneg (t : ℝ) : 0 ≤ g1 t := by
  unfold g1
  have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + t ^ 2 by nlinarith [sq_nonneg t])
  rw [Real.sqrt_one] at this
  linarith

theorem g1_pos {t : ℝ} (ht : t ≠ 0) : 0 < g1 t := by
  unfold g1
  have h2 : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg t) (Ne.symm (pow_ne_zero 2 ht))
  have := Real.sqrt_lt_sqrt zero_le_one (show (1 : ℝ) < 1 + t ^ 2 by linarith)
  rw [Real.sqrt_one] at this
  linarith

theorem g1_zero : g1 0 = 0 := by simp [g1]

theorem g1_lip (s t : ℝ) : |g1 s - g1 t| ≤ |s - t| := by
  unfold g1
  have hA2 : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hsA : |s| ≤ Real.sqrt (1 + s ^ 2) := Real.abs_le_sqrt (by nlinarith)
  have htB : |t| ≤ Real.sqrt (1 + t ^ 2) := Real.abs_le_sqrt (by nlinarith)
  set A := Real.sqrt (1 + s ^ 2)
  set B := Real.sqrt (1 + t ^ 2)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  rw [show A - 1 - (B - 1) = A - B by ring]
  have hpos : 0 < A + B := by nlinarith
  have e : (A - B) * (A + B) = (s - t) * (s + t) := by linear_combination hA2 - hB2
  have key : |A - B| * (A + B) ≤ |s - t| * (A + B) :=
    calc |A - B| * (A + B) = |(A - B) * (A + B)| := by rw [abs_mul, abs_of_pos hpos]
      _ = |s - t| * |s + t| := by rw [e, abs_mul]
      _ ≤ |s - t| * (A + B) :=
          mul_le_mul_of_nonneg_left (by linarith [abs_add_le s t]) (abs_nonneg _)
  exact le_of_mul_le_mul_right key hpos

theorem g1_strict {x y a b : ℝ} (hxy : x ≠ y) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    g1 (a * x + b * y) < a * g1 x + b * g1 y := by
  unfold g1
  have hA2 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hC2 : Real.sqrt (1 + (a * x + b * y) ^ 2) ^ 2 = 1 + (a * x + b * y) ^ 2 :=
    Real.sq_sqrt (by positivity)
  set A := Real.sqrt (1 + x ^ 2)
  set B := Real.sqrt (1 + y ^ 2)
  set C := Real.sqrt (1 + (a * x + b * y) ^ 2)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hd : 0 < (x - y) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hxy)))
  have hAB : 1 + x * y < A * B := by
    have h1 : (1 + x * y) ^ 2 < (A * B) ^ 2 := by rw [mul_pow, hA2, hB2]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hA0 hB0) h1
  have hab2 : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
  have e : (a * A + b * B) ^ 2 - C ^ 2 = 2 * a * b * (A * B - (1 + x * y)) := by
    rw [hC2]; linear_combination a ^ 2 * hA2 + b ^ 2 * hB2 + hab2
  have h2 : C ^ 2 < (a * A + b * B) ^ 2 := by
    have := mul_pos (mul_pos (mul_pos two_pos ha) hb) (sub_pos.2 hAB)
    linarith
  have h3 : C < a * A + b * B := lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
  have : a * (A - 1) + b * (B - 1) = a * A + b * B - 1 := by
    linear_combination (-1 : ℝ) * hab
  linarith

theorem g1_comb {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    g1 (a * x + b * y) ≤ a * g1 x + b * g1 y := by
  rcases eq_or_ne x y with h | h
  · subst h
    rw [show a * x + b * x = x by linear_combination x * hab,
      show a * g1 x + b * g1 x = g1 x by linear_combination g1 x * hab]
  · exact (g1_strict h ha hb hab).le

/-- `h v = Σ_i g1 (v i)`: strictly convex, nonnegative, zero only at `0`, `ℓ¹`-Lipschitz. -/
def hh (v : Fin n → ℝ) : ℝ := ∑ i, g1 (v i)

theorem hh_zero : hh (0 : Fin n → ℝ) = 0 := by simp [hh, g1_zero]

theorem hh_nonneg (v : Fin n → ℝ) : 0 ≤ hh v :=
  Finset.sum_nonneg fun i _ => g1_nonneg (v i)

theorem hh_pos {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < hh v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ => g1_nonneg (v j)) ⟨i, Finset.mem_univ _, g1_pos hi⟩

theorem hh_lip (v w : Fin n → ℝ) : |hh v - hh w| ≤ ∑ i, |v i - w i| := by
  unfold hh
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => g1_lip _ _)

theorem hh_strict {v w : Fin n → ℝ} (hvw : v ≠ w) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) : hh (a • v + b • w) < a * hh v + b * hh w := by
  unfold hh
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hvw
  apply Finset.sum_lt_sum
  · intro i _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact g1_comb ha hb hab
  · refine ⟨i0, Finset.mem_univ _, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact g1_strict hi0 ha hb hab

/-- Affine maps `s ↦ b s + c` with slope in `[0, L]`, `c ≤ 0`, below the slack `S` at `H`. -/
def Fam {Z : Type*} (S H : Z → ℝ) (L : ℝ) : Set (ℝ × ℝ) :=
  {bc | 0 ≤ bc.1 ∧ bc.1 ≤ L ∧ bc.2 ≤ 0 ∧ ∀ z, bc.1 * H z + bc.2 ≤ S z}

theorem mem_Fam {Z : Type*} {S H : Z → ℝ} {L : ℝ} {bc : ℝ × ℝ} :
    bc ∈ Fam S H L ↔ 0 ≤ bc.1 ∧ bc.1 ≤ L ∧ bc.2 ≤ 0 ∧ ∀ z, bc.1 * H z + bc.2 ≤ S z := Iff.rfl

/-- The convex minorant. -/
def psi {Z : Type*} (S H : Z → ℝ) (L s : ℝ) : ℝ :=
  ⨆ t : Fam S H L, (t : ℝ × ℝ).1 * s + (t : ℝ × ℝ).2

section Psi
variable {Z : Type*} {S H : Z → ℝ} {L : ℝ}

theorem fam_ne (hS0 : ∀ z, 0 ≤ S z) (hL : 0 ≤ L) : Nonempty (Fam S H L) :=
  ⟨⟨(0, 0), mem_Fam.2 ⟨le_rfl, hL, le_rfl, fun z => by simpa using hS0 z⟩⟩⟩

theorem psi_bdd (s : ℝ) :
    BddAbove (Set.range fun t : Fam S H L => (t : ℝ × ℝ).1 * s + (t : ℝ × ℝ).2) := by
  refine ⟨L * |s|, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨h0, hL', hc, -⟩ := mem_Fam.1 t.2
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self s) h0
  have h2 := mul_le_mul_of_nonneg_right hL' (abs_nonneg s)
  simp only
  linarith

theorem le_psi (t : Fam S H L) (s : ℝ) : (t : ℝ × ℝ).1 * s + (t : ℝ × ℝ).2 ≤ psi S H L s :=
  le_ciSup (psi_bdd s) t

theorem psi_zero (hS0 : ∀ z, 0 ≤ S z) (hL : 0 ≤ L) : psi S H L 0 = 0 := by
  have := fam_ne (H := H) hS0 hL
  apply le_antisymm
  · exact ciSup_le fun t => by
      obtain ⟨-, -, hc, -⟩ := mem_Fam.1 t.2
      simp only [mul_zero, zero_add]; exact hc
  · have := le_psi (S := S) (H := H) (L := L)
      ⟨(0, 0), mem_Fam.2 ⟨le_rfl, hL, le_rfl, fun z => by simpa using hS0 z⟩⟩ 0
    simpa using this

theorem psi_lip (hS0 : ∀ z, 0 ≤ S z) (hL : 0 ≤ L) (s s' : ℝ) :
    psi S H L s ≤ psi S H L s' + L * |s - s'| := by
  have := fam_ne (H := H) hS0 hL
  apply ciSup_le
  intro t
  obtain ⟨h0, hL', -, -⟩ := mem_Fam.1 t.2
  have h1 := le_psi t s'
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self (s - s')) h0
  have h3 := mul_le_mul_of_nonneg_right hL' (abs_nonneg (s - s'))
  have e : (t : ℝ × ℝ).1 * s + (t : ℝ × ℝ).2 =
      ((t : ℝ × ℝ).1 * s' + (t : ℝ × ℝ).2) + (t : ℝ × ℝ).1 * (s - s') := by ring
  rw [e]; linarith

theorem psi_conv (hS0 : ∀ z, 0 ≤ S z) (hL : 0 ≤ L) : ConvexOn ℝ univ (psi S H L) := by
  have := fam_ne (H := H) hS0 hL
  refine ⟨convex_univ, fun s _ s' _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  apply ciSup_le
  intro t
  have h1 := mul_le_mul_of_nonneg_left (le_psi t s) ha
  have h2 := mul_le_mul_of_nonneg_left (le_psi t s') hb
  have e : (t : ℝ × ℝ).1 * (a * s + b * s') + (t : ℝ × ℝ).2 =
      a * ((t : ℝ × ℝ).1 * s + (t : ℝ × ℝ).2) + b * ((t : ℝ × ℝ).1 * s' + (t : ℝ × ℝ).2) := by
    linear_combination (-(t : ℝ × ℝ).2) * hab
  rw [e]; linarith

theorem psi_at (hS0 : ∀ z, 0 ≤ S z) (hL : 0 ≤ L) (z : Z) : psi S H L (H z) ≤ S z := by
  have := fam_ne (H := H) hS0 hL
  exact ciSup_le fun t => (mem_Fam.1 t.2).2.2.2 z

theorem psi_pos (hS0 : ∀ z, 0 ≤ S z) (hL : 0 < L) (Hb : ℝ) (hHb0 : 0 ≤ Hb)
    (hHb : ∀ z, H z ≤ Hb)
    (hκ : ∀ σ, 0 < σ → ∃ κ, 0 < κ ∧ ∀ z, σ ≤ H z → κ ≤ S z) {s : ℝ} (hs : 0 < s) :
    0 < psi S H L s := by
  obtain ⟨κ, hκ0, hκS⟩ := hκ (s / 2) (by linarith)
  obtain ⟨bb, hbb⟩ : ∃ bb : ℝ, bb = min L (κ / (Hb + 1)) := ⟨_, rfl⟩
  have hb0 : 0 < bb := by rw [hbb]; exact lt_min hL (div_pos hκ0 (by linarith))
  have hbL : bb ≤ L := by rw [hbb]; exact min_le_left _ _
  have hbk : bb ≤ κ / (Hb + 1) := by rw [hbb]; exact min_le_right _ _
  have hkb : κ / (Hb + 1) * Hb ≤ κ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  have hmem : (bb, -(bb * s / 2)) ∈ Fam S H L := by
    refine mem_Fam.2 ⟨hb0.le, hbL, by simp only; nlinarith, fun z => ?_⟩
    simp only
    by_cases hz : s / 2 ≤ H z
    · have h1 := hκS z hz
      have h2 : bb * H z ≤ κ / (Hb + 1) * Hb :=
        mul_le_mul hbk (hHb z) (by linarith) (by positivity)
      nlinarith
    · push Not at hz
      have := mul_le_mul_of_nonneg_left hz.le hb0.le
      have := hS0 z
      nlinarith
  have := le_psi ⟨_, hmem⟩ s
  simp only at this
  nlinarith

theorem psi_strictMono (hS0 : ∀ z, 0 ≤ S z) (hL : 0 < L) (Hb : ℝ) (hHb0 : 0 ≤ Hb)
    (hHb : ∀ z, H z ≤ Hb)
    (hκ : ∀ σ, 0 < σ → ∃ κ, 0 < κ ∧ ∀ z, σ ≤ H z → κ ≤ S z) {s s' : ℝ} (hs : 0 ≤ s)
    (hss : s < s') : psi S H L s < psi S H L s' := by
  have hs'0 : 0 < s' := by linarith
  have hp' := psi_pos hS0 hL Hb hHb0 hHb hκ hs'0
  rcases eq_or_lt_of_le hs with h | h
  · rw [← h, psi_zero hS0 hL.le]; exact hp'
  · have ht0 : 0 ≤ s / s' := (div_pos h hs'0).le
    have ht1 : s / s' < 1 := (div_lt_one hs'0).2 hss
    have hc := (psi_conv (H := H) hS0 hL.le).2 (Set.mem_univ s') (Set.mem_univ 0) ht0
      (by linarith : (0 : ℝ) ≤ 1 - s / s') (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, psi_zero hS0 hL.le] at hc
    rw [div_mul_cancel₀ s (ne_of_gt hs'0)] at hc
    calc psi S H L s ≤ s / s' * psi S H L s' := hc
      _ < psi S H L s' := mul_lt_of_lt_one_left hp' ht1

theorem psi_cont (hS0 : ∀ z, 0 ≤ S z) (hL : 0 ≤ L) : Continuous (psi S H L) := by
  refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun s s' => ?_).continuous
  rw [Real.coe_toNNReal _ hL, Real.dist_eq, Real.dist_eq]
  have h1 := psi_lip (H := H) hS0 hL s s'
  have h2 := psi_lip (H := H) hS0 hL s' s
  rw [abs_sub_comm s' s] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end Psi

theorem hh_cont : Continuous (hh (n := n)) := by
  unfold hh g1
  exact continuous_finsetSum _ fun i _ =>
    (Real.continuous_sqrt.comp (continuous_const.add ((continuous_apply i).pow 2))).sub
      continuous_const

/-- A uniform positive lower bound for `lam p · pr p i` (compactness). -/
theorem exists_L (hl : Continuous lam) (hpr : Continuous pr) (hlam : ∀ p, 0 < lam p)
    (hpr0 : ∀ p i, 0 < pr p i) :
    ∃ L, 0 < L ∧ ∀ p i, L < lam p * pr p i := by
  have hmin : ∀ i : Fin n, ∃ m, 0 < m ∧ ∀ p, m ≤ lam p * pr p i := by
    intro i
    obtain ⟨p0, -, hp0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (hl.mul ((continuous_apply i).comp hpr)).continuousOn
    exact ⟨lam p0 * pr p0 i, mul_pos (hlam p0) (hpr0 p0 i),
      fun p => isMinOn_iff.mp hp0 p (Set.mem_univ p)⟩
  choose m hm0 hm using hmin
  have hsum : 0 ≤ ∑ i, 1 / m i := Finset.sum_nonneg fun i _ => (one_div_pos.2 (hm0 i)).le
  refine ⟨1 / (1 + ∑ i, 1 / m i), one_div_pos.2 (by linarith), fun p i => ?_⟩
  have h1 : 1 / m i < 1 + ∑ k, 1 / m k := by
    have := Finset.single_le_sum (f := fun k => 1 / m k)
      (fun k _ => (one_div_pos.2 (hm0 k)).le) (Finset.mem_univ i)
    linarith
  have h2 := one_div_lt_one_div_of_lt (one_div_pos.2 (hm0 i)) h1
  rw [one_div_one_div] at h2
  linarith [hm i p]

/-- **Limit (ii) closed: `φ` from a strict slack.** If the potentials are continuous, `lam > 0`,
prices are positive, and the slack `U p' + lam p' ⟨pr p', x p − x p'⟩ − U p` is `≥ 0`, and `> 0`
whenever `x p ≠ x p'`, then there is a continuous, strictly convex `φ` with `φ 0 = 0`, `φ > 0` off
`0`, the margin condition, and every term strictly increasing. -/
theorem exists_phi (hU : Continuous U) (hl : Continuous lam) (hpr : Continuous pr)
    (hx : Continuous x) (hlam : ∀ p, 0 < lam p) (hpr0 : ∀ p i, 0 < pr p i)
    (hs0 : ∀ p p', U p ≤ U p' + lam p' * ∑ i, pr p' i * (x p i - x p' i))
    (hs : ∀ p p', x p ≠ x p' → U p < U p' + lam p' * ∑ i, pr p' i * (x p i - x p' i)) :
    ∃ φ : (Fin n → ℝ) → ℝ, Continuous φ ∧ φ 0 = 0 ∧ (∀ v, v ≠ 0 → 0 < φ v) ∧
      StrictConvexOn ℝ univ φ ∧ (∀ p p', U p ≤ term U lam pr x φ p' (x p)) ∧
      ∀ p, StrictMono (term U lam pr x φ p) := by
  obtain ⟨L, hL, hLb⟩ := exists_L hl hpr hlam hpr0
  obtain ⟨S, hSdef⟩ : ∃ S : P × P → ℝ, S = fun z =>
      U z.2 + lam z.2 * ∑ i, pr z.2 i * (x z.1 i - x z.2 i) - U z.1 := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H : P × P → ℝ, H = fun z => hh (x z.1 - x z.2) := ⟨_, rfl⟩
  have hS0 : ∀ z, 0 ≤ S z := fun z => by rw [hSdef]; simp only; linarith [hs0 z.1 z.2]
  have hSc : Continuous S := by
    rw [hSdef]
    have h1 : ∀ i, Continuous fun z : P × P => pr z.2 i :=
      fun i => (continuous_apply i).comp (hpr.comp continuous_snd)
    have h2 : ∀ i, Continuous fun z : P × P => x z.1 i - x z.2 i := fun i =>
      ((continuous_apply i).comp (hx.comp continuous_fst)).sub
        ((continuous_apply i).comp (hx.comp continuous_snd))
    exact ((hU.comp continuous_snd).add ((hl.comp continuous_snd).mul
      (continuous_finsetSum _ fun i _ => (h1 i).mul (h2 i)))).sub (hU.comp continuous_fst)
  have hHc : Continuous H := by
    rw [hHdef]; exact hh_cont.comp ((hx.comp continuous_fst).sub (hx.comp continuous_snd))
  obtain ⟨z1, -, hz1⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hHc.continuousOn
  have hHb : ∀ z, H z ≤ H z1 := fun z => isMaxOn_iff.mp hz1 z (Set.mem_univ z)
  have hHb0 : 0 ≤ H z1 := by rw [hHdef]; exact hh_nonneg _
  have hκ : ∀ σ, 0 < σ → ∃ κ, 0 < κ ∧ ∀ z, σ ≤ H z → κ ≤ S z := by
    intro σ hσ
    rcases Set.eq_empty_or_nonempty {z : P × P | σ ≤ H z} with he | hne
    · refine ⟨1, one_pos, fun z hz => ?_⟩
      have : z ∈ {z : P × P | σ ≤ H z} := hz
      rw [he] at this; exact absurd this (Set.notMem_empty z)
    · obtain ⟨z0, hz0, hmin⟩ := (isClosed_le continuous_const hHc).isCompact.exists_isMinOn hne
        hSc.continuousOn
      refine ⟨S z0, ?_, fun z hz => isMinOn_iff.mp hmin z hz⟩
      have hne' : x z0.1 ≠ x z0.2 := by
        intro h
        have : H z0 = 0 := by rw [hHdef]; simp only; rw [h, sub_self, hh_zero]
        have h0 : σ ≤ H z0 := hz0
        linarith
      rw [hSdef]; simp only; linarith [hs z0.1 z0.2 hne']
  refine ⟨fun v => psi S H L (hh v), (psi_cont hS0 hL.le).comp hh_cont, ?_, fun v hv => ?_,
    ⟨convex_univ, fun v _ w _ hvw a b ha hb hab => ?_⟩, fun p p' => ?_, fun p => ?_⟩
  · simp only [hh_zero, psi_zero hS0 hL.le]
  · exact psi_pos hS0 hL _ hHb0 hHb hκ (hh_pos hv)
  · simp only [smul_eq_mul]
    have h1 := hh_strict hvw ha hb hab
    have h2 := psi_strictMono hS0 hL _ hHb0 hHb hκ (hh_nonneg _) h1
    have h3 := (psi_conv (H := H) hS0 hL.le).2 (Set.mem_univ (hh v)) (Set.mem_univ (hh w))
      ha.le hb.le hab
    simp only [smul_eq_mul] at h3
    linarith
  · have h := psi_at (H := H) hS0 hL.le (p, p')
    have eH : H (p, p') = hh (x p - x p') := by rw [hHdef]
    have eS : S (p, p') = U p' + lam p' * ∑ i, pr p' i * (x p i - x p' i) - U p := by rw [hSdef]
    rw [eH, eS] at h
    show U p ≤ U p' + lam p' * ∑ i, pr p' i * (x p i - x p' i) - psi S H L (hh (x p - x p'))
    linarith
  · intro y y' hyy
    obtain ⟨hle, i0, hi0⟩ := Pi.lt_def.1 hyy
    have h1 := psi_lip (H := H) hS0 hL.le (hh (y' - x p)) (hh (y - x p))
    have h2 := hh_lip (y' - x p) (y - x p)
    have h3 : ∑ i, |(y' - x p) i - (y - x p) i| = ∑ i, (y' i - y i) :=
      Finset.sum_congr rfl fun i _ => by
        simp only [Pi.sub_apply]
        rw [show y' i - x p i - (y i - x p i) = y' i - y i by ring,
          abs_of_nonneg (by linarith [hle i])]
    rw [h3] at h2
    have h4 : 0 < ∑ i, (lam p * pr p i - L) * (y' i - y i) :=
      Finset.sum_pos' (fun i _ => mul_nonneg (by linarith [hLb p i]) (by linarith [hle i]))
        ⟨i0, Finset.mem_univ _, mul_pos (by linarith [hLb p i0]) (by linarith)⟩
    have h5 : lam p * ∑ i, pr p i * (y' i - x p i) - lam p * ∑ i, pr p i * (y i - x p i) =
        ∑ i, (lam p * pr p i - L) * (y' i - y i) + L * ∑ i, (y' i - y i) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h6 := mul_le_mul_of_nonneg_left h2 hL.le
    unfold term
    linarith

/-- **Strict rationalisation from strict-slack potentials.** Under the hypotheses of
`exists_phi`, there is `φ` such that the utility `u` is strictly concave and strictly increasing,
`u (x p) = U p`, and each `x p` is the unique maximiser on its budget. -/
theorem strict_rationalisation (hU : Continuous U) (hl : Continuous lam) (hpr : Continuous pr)
    (hx : Continuous x) (hlam : ∀ p, 0 < lam p) (hpr0 : ∀ p i, 0 < pr p i)
    (hs0 : ∀ p p', U p ≤ U p' + lam p' * ∑ i, pr p' i * (x p i - x p' i))
    (hs : ∀ p p', x p ≠ x p' → U p < U p' + lam p' * ∑ i, pr p' i * (x p i - x p' i)) :
    ∃ φ : (Fin n → ℝ) → ℝ, StrictConcaveOn ℝ univ (u U lam pr x φ) ∧
      StrictMono (u U lam pr x φ) ∧ (∀ p, u U lam pr x φ (x p) = U p) ∧
      ∀ p y, ∑ i, pr p i * (y i - x p i) ≤ 0 → y ≠ x p →
        u U lam pr x φ y < u U lam pr x φ (x p) := by
  obtain ⟨φ, hφc, hφ0, hφpos, hφs, hmargin, hmono⟩ :=
    exists_phi hU hl hpr hx hlam hpr0 hs0 hs
  exact ⟨φ, strictConcave_u hU hl hpr hx hφc fun p => term_strictConcave hφs p,
    strictMono_u hU hl hpr hx hφc hmono, u_at hU hl hpr hx hφc hφ0 hmargin,
    fun p y hy hne => unique_max hU hl hpr hx hφc hφ0 hφpos (fun p => (hlam p).le) hmargin p y
      hy hne⟩

/-- Non-vacuity witness for `strict_rationalisation`: two observations
(`P = Fin 2`, `n = 2`) with potentials `U = 0`, multipliers `lam = 1`,
prices `![![1, 2], ![2, 1]]` and observed bundles `![![2, 1], ![1, 2]]`.
The slack is `0` on the diagonal and `1` off it, so it is strict
whenever the bundles differ. Every hypothesis is checked and the
headline is applied. -/
theorem witness_strict_rationalisation :
    Continuous (fun _ : Fin 2 => (0 : ℝ)) ∧
    Continuous (fun _ : Fin 2 => (1 : ℝ)) ∧
    Continuous (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) ∧
    Continuous (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) ∧
    (∀ p : Fin 2, 0 < (fun _ : Fin 2 => (1 : ℝ)) p) ∧
    (∀ (p : Fin 2) (i : Fin 2),
      0 < (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) p i) ∧
    (∀ p p' : Fin 2, (fun _ : Fin 2 => (0 : ℝ)) p ≤
      (fun _ : Fin 2 => (0 : ℝ)) p' + (fun _ : Fin 2 => (1 : ℝ)) p' *
        ∑ i : Fin 2, (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) p' i *
          ((![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) p i -
            (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) p' i)) ∧
    (∀ p p' : Fin 2,
      (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) p ≠
        (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) p' →
      (fun _ : Fin 2 => (0 : ℝ)) p <
        (fun _ : Fin 2 => (0 : ℝ)) p' + (fun _ : Fin 2 => (1 : ℝ)) p' *
          ∑ i : Fin 2, (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) p' i *
            ((![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) p i -
              (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) p' i)) ∧
    ∃ φ : (Fin 2 → ℝ) → ℝ,
      StrictConcaveOn ℝ univ
        (u (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
          (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ)
          (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) φ) ∧
      StrictMono
        (u (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
          (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ)
          (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) φ) ∧
      (∀ p : Fin 2,
        u (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
            (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ)
            (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) φ
            ((![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) p) =
          (fun _ : Fin 2 => (0 : ℝ)) p) ∧
      ∀ (p : Fin 2) (y : Fin 2 → ℝ),
        (∑ i : Fin 2, (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) p i *
          (y i - (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) p i)) ≤ 0 →
        y ≠ (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) p →
        u (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
            (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ)
            (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) φ y <
          u (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
            (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ)
            (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) φ
            ((![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) p) := by
  have hU : Continuous (fun _ : Fin 2 => (0 : ℝ)) :=
    continuous_of_discreteTopology
  have hl : Continuous (fun _ : Fin 2 => (1 : ℝ)) :=
    continuous_of_discreteTopology
  have hpr : Continuous (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) :=
    continuous_of_discreteTopology
  have hx : Continuous (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) :=
    continuous_of_discreteTopology
  have hlam : ∀ p : Fin 2, 0 < (fun _ : Fin 2 => (1 : ℝ)) p :=
    fun _ => by norm_num
  have hpr0 : ∀ (p : Fin 2) (i : Fin 2),
      0 < (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) p i :=
    fun p i => by fin_cases p <;> fin_cases i <;> norm_num
  have hs0 : ∀ p p' : Fin 2, (fun _ : Fin 2 => (0 : ℝ)) p ≤
      (fun _ : Fin 2 => (0 : ℝ)) p' + (fun _ : Fin 2 => (1 : ℝ)) p' *
        ∑ i : Fin 2, (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) p' i *
          ((![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) p i -
            (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) p' i) :=
    fun p p' => by
      fin_cases p <;> fin_cases p' <;> norm_num [Fin.sum_univ_two]
  have hs : ∀ p p' : Fin 2,
      (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) p ≠
        (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) p' →
      (fun _ : Fin 2 => (0 : ℝ)) p <
        (fun _ : Fin 2 => (0 : ℝ)) p' + (fun _ : Fin 2 => (1 : ℝ)) p' *
          ∑ i : Fin 2, (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ) p' i *
            ((![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) p i -
              (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ) p' i) := by
    intro p p' hne
    fin_cases p <;> fin_cases p'
    · exact absurd rfl hne
    · norm_num [Fin.sum_univ_two]
    · norm_num [Fin.sum_univ_two]
    · exact absurd rfl hne
  refine ⟨hU, hl, hpr, hx, hlam, hpr0, hs0, hs, ?_⟩
  exact strict_rationalisation (n := 2) (P := Fin 2)
    (U := fun _ : Fin 2 => (0 : ℝ)) (lam := fun _ : Fin 2 => (1 : ℝ))
    (pr := (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℝ))
    (x := (![![2, 1], ![1, 2]] : Fin 2 → Fin 2 → ℝ))
    hU hl hpr hx hlam hpr0 hs0 hs

/-- NEGATIVE for `strict_rationalisation`, dropping the named
hypothesis `hpr0 : ∀ p i, 0 < pr p i`. With zero prices, constant
observed bundle `![1, 2]`, `U = 0` and `lam = 1`, every other
hypothesis holds (the strict slack is vacuous), but the conclusion
fails: the budget constraint is vacuous at zero prices, so unique
maximality at `![1, 2]` contradicts strict monotonicity at the larger
bundle `![2, 3]`. -/
theorem strict_rationalisation_NEGATIVE :
    Continuous (fun _ : Fin 2 => (0 : ℝ)) ∧
    Continuous (fun _ : Fin 2 => (1 : ℝ)) ∧
    Continuous (fun (_ : Fin 2) (_ : Fin 2) => (0 : ℝ)) ∧
    Continuous (fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) ∧
    (∀ p : Fin 2, 0 < (fun _ : Fin 2 => (1 : ℝ)) p) ∧
    ¬ (∀ (p : Fin 2) (i : Fin 2),
      0 < (fun (_ : Fin 2) (_ : Fin 2) => (0 : ℝ)) p i) ∧
    (∀ p p' : Fin 2, (fun _ : Fin 2 => (0 : ℝ)) p ≤
      (fun _ : Fin 2 => (0 : ℝ)) p' + (fun _ : Fin 2 => (1 : ℝ)) p' *
        ∑ i : Fin 2, (fun (_ : Fin 2) (_ : Fin 2) => (0 : ℝ)) p' i *
          ((fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) p i -
            (fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) p' i)) ∧
    (∀ p p' : Fin 2,
      (fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) p ≠
        (fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) p' →
      (fun _ : Fin 2 => (0 : ℝ)) p <
        (fun _ : Fin 2 => (0 : ℝ)) p' + (fun _ : Fin 2 => (1 : ℝ)) p' *
          ∑ i : Fin 2, (fun (_ : Fin 2) (_ : Fin 2) => (0 : ℝ)) p' i *
            ((fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) p i -
              (fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) p' i)) ∧
    ¬ ∃ φ : (Fin 2 → ℝ) → ℝ,
      StrictConcaveOn ℝ univ
        (u (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
          (fun (_ : Fin 2) (_ : Fin 2) => (0 : ℝ))
          (fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) φ) ∧
      StrictMono
        (u (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
          (fun (_ : Fin 2) (_ : Fin 2) => (0 : ℝ))
          (fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) φ) ∧
      (∀ p : Fin 2,
        u (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
            (fun (_ : Fin 2) (_ : Fin 2) => (0 : ℝ))
            (fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) φ
            ((fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) p) =
          (fun _ : Fin 2 => (0 : ℝ)) p) ∧
      ∀ (p : Fin 2) (y : Fin 2 → ℝ),
        (∑ i : Fin 2, (fun (_ : Fin 2) (_ : Fin 2) => (0 : ℝ)) p i *
          (y i - (fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) p i)) ≤ 0 →
        y ≠ (fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) p →
        u (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
            (fun (_ : Fin 2) (_ : Fin 2) => (0 : ℝ))
            (fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) φ y <
          u (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
            (fun (_ : Fin 2) (_ : Fin 2) => (0 : ℝ))
            (fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) φ
            ((fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) p) := by
  refine ⟨continuous_of_discreteTopology, continuous_of_discreteTopology,
    continuous_of_discreteTopology, continuous_of_discreteTopology,
    fun _ => by norm_num, ?_, fun p p' => by norm_num [Fin.sum_univ_two],
    fun p p' hne => absurd rfl hne, ?_⟩
  · intro h
    have h00 := h 0 0
    norm_num at h00
  · rintro ⟨φ, -, hmono, -, hmax⟩
    have hlt : u (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
        (fun (_ : Fin 2) (_ : Fin 2) => (0 : ℝ))
        (fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) φ
        (![2, 3] : Fin 2 → ℝ) <
      u (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
        (fun (_ : Fin 2) (_ : Fin 2) => (0 : ℝ))
        (fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) φ
        (![1, 2] : Fin 2 → ℝ) :=
      hmax 0 (![2, 3] : Fin 2 → ℝ) (by norm_num [Fin.sum_univ_two])
        (by
          intro h
          have h0 := congrFun h 0
          norm_num at h0)
    have hlt2 : u (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
        (fun (_ : Fin 2) (_ : Fin 2) => (0 : ℝ))
        (fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) φ
        (![1, 2] : Fin 2 → ℝ) <
      u (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 : ℝ))
        (fun (_ : Fin 2) (_ : Fin 2) => (0 : ℝ))
        (fun _ : Fin 2 => (![1, 2] : Fin 2 → ℝ)) φ
        (![2, 3] : Fin 2 → ℝ) :=
      hmono (by
        rw [Pi.lt_def]
        exact ⟨fun i => by fin_cases i <;> norm_num, 0, by norm_num⟩)
    linarith

end StrictRationalisation

#print axioms StrictRationalisation.attain
#print axioms StrictRationalisation.u_at
#print axioms StrictRationalisation.unique_max
#print axioms StrictRationalisation.strictMono_u
#print axioms StrictRationalisation.strictConcave_u
#print axioms StrictRationalisation.term_strictConcave
#print axioms StrictRationalisation.g1_lip
#print axioms StrictRationalisation.g1_strict
#print axioms StrictRationalisation.hh_strict
#print axioms StrictRationalisation.psi_conv
#print axioms StrictRationalisation.psi_pos
#print axioms StrictRationalisation.psi_strictMono
#print axioms StrictRationalisation.psi_cont
#print axioms StrictRationalisation.exists_L
#print axioms StrictRationalisation.exists_phi
#print axioms StrictRationalisation.strict_rationalisation
#print axioms StrictRationalisation.witness_strict_rationalisation
#print axioms StrictRationalisation.strict_rationalisation_NEGATIVE
