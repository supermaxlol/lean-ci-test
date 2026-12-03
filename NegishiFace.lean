import NegishiPrice

/-! Stage 747 (draft): D1 with a top-face condition in place of 742's uniform floor on spending shares.

742 `a3_equilibrium` needed `phimin ≤ Φ_h` at EVERY weight profile, which can fail (a household with large reserve
income may hold nothing at low weight, `Φ_h = 0`). Here only the top face of a weight box is used.
(i)   `weights_face`: on the box `Π_h [S_h, w̄_h]` (`0 < S_h ≤ w̄_h`), if each `Φ_h` is continuous, `Φ_h ≤ 1`, and on the
      top face `w_h = w̄_h` the spending `w̄_h Φ_h(w) ≥ S_h`, then a profile with `w_h Φ_h(w) = S_h` for every `h`
      exists. Proof: Brouwer for the clamped update `w_h ↦ max S_h (min w̄_h (w_h + S_h − w_h Φ_h(w)))`. At a fixed
      point the lower clamp would force `Φ_h > 1`, the upper clamp plus the face condition force equality, and in
      the interior the update is the budget equation. No lower bound on `Φ_h` is used.
(ii)  `floor_face`: 742's floor `phimin ≤ Φ_h` implies the face condition with `w̄_h = S_h/phimin`, so (i) is
      strictly more general.
(iii) `a3_face`: the A3 equilibrium of 742 (weights, positive prices, holdings, feasibility, first-order conditions,
      clearing, every budget `Σ_j q_j u_hj = S_h`) under the face condition on planner maximisers only.
Still OPEN: deriving the face condition from primitives. It says a household at its top weight spends at least its
savings whatever the others' weights in the box; with bounded capacity this can fail for some primitives.
Status: PROVED (REPL-clean 2026-12-02); the face condition of (iii) is OPEN. 
Update 2026-12-02: closed by later stages: face condition derived from primitives (748, 749).
Update 2026-12-02: the face condition is derived from primitives in 748 (common beliefs) and 749 (different beliefs).
-/
noncomputable section
open scoped BigOperators
open Set
open scoped Classical

namespace NegishiFace
open MaximumTheorem OverlapUniqueness OverlapHeteroExistence IncomeMultiplier NegishiContinuity NegishiIncome
  NegishiPrice

def fbox {Hh : Type*} (S wb : Hh → ℝ) : Set (Hh → ℝ) := Set.pi Set.univ fun h => Icc (S h) (wb h)

/-- (i) Negishi weights from the top-face condition. -/
theorem weights_face {Hh : Type*} [Fintype Hh] {S wb : Hh → ℝ} {Φ : Hh → (Hh → ℝ) → ℝ}
    (hS : ∀ h, 0 < S h) (hSw : ∀ h, S h ≤ wb h) (hc : ∀ h, ContinuousOn (Φ h) (fbox S wb))
    (hhi : ∀ h, ∀ w ∈ fbox S wb, Φ h w ≤ 1)
    (hface : ∀ h, ∀ w ∈ fbox S wb, w h = wb h → S h ≤ wb h * Φ h w) :
    ∃ w ∈ fbox S wb, ∀ h, w h * Φ h w = S h := by
  set B := fbox S wb
  have hcvx : Convex ℝ B := convex_pi fun h _ => convex_Icc _ _
  have hcpt : IsCompact B := isCompact_univ_pi fun h => isCompact_Icc
  have hne : B.Nonempty := ⟨S, fun h _ => ⟨le_rfl, hSw h⟩⟩
  let T : (Hh → ℝ) → (Hh → ℝ) := fun w h => max (S h) (min (wb h) (w h + S h - w h * Φ h w))
  have hT : ∀ w ∈ B, T w ∈ B := fun w _ h _ =>
    ⟨le_max_left _ _, max_le (hSw h) (min_le_left _ _)⟩
  have hTc : ContinuousOn T B := continuousOn_pi.2 fun h =>
    ContinuousOn.sup continuousOn_const (ContinuousOn.inf continuousOn_const
      (((continuous_apply h).continuousOn.add continuousOn_const).sub
        ((continuous_apply h).continuousOn.mul (hc h))))
  let f : C(B, B) := ⟨fun x => ⟨T x, hT x x.2⟩,
    (hTc.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point B hcvx hcpt hne f
  refine ⟨x, x.2, fun h => ?_⟩
  have h1 : T x.1 h = x.1 h := congrFun (congrArg Subtype.val hx) h
  have hmem := x.2 h (mem_univ h)
  have hΦ1 := hhi h x.1 x.2
  set w := x.1
  set a := w h + S h - w h * Φ h w
  simp only [T] at h1
  rcases le_or_gt (wb h) a with ha | ha
  · -- upper clamp
    rw [min_eq_left ha, max_eq_right (hSw h)] at h1
    have e : w h = wb h := h1.symm
    have hf := hface h w x.2 e
    have h2 : wb h ≤ w h + S h - w h * Φ h w := ha
    rw [e] at h2 ⊢
    linarith
  · rw [min_eq_right ha.le] at h1
    rcases le_or_gt (S h) a with hb | hb
    · rw [max_eq_right hb] at h1; simp only [a] at h1; linarith
    · rw [max_eq_left hb.le] at h1
      -- lower clamp: `w h = S h` and `S h (1 - Φ) < 0`, impossible since `S h > 0`, `Φ ≤ 1`
      exfalso
      have h2 : w h + S h - w h * Φ h w < S h := hb
      rw [← h1] at h2
      nlinarith [hS h]

/-- (ii) 742's uniform floor implies the face condition. -/
theorem floor_face {Hh : Type*} {S : Hh → ℝ} {phimin : ℝ} (hS : ∀ h, 0 < S h) (hm : 0 < phimin)
    {Φ : Hh → (Hh → ℝ) → ℝ} (hlo : ∀ h w, phimin ≤ Φ h w) (h : Hh) (w : Hh → ℝ) :
    S h ≤ S h / phimin * Φ h w := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (hlo h w) (hS h).le

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- (iii) The A3 equilibrium with reserve income under the top-face condition. -/
theorem a3_face [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j) {y : Hh → ℝ} (hy : ∀ h, 0 < y h)
    {S wb : Hh → ℝ} (hS : ∀ h, 0 < S h) (hSw : ∀ h, S h ≤ wb h)
    (hface : ∀ (w : Pos Hh) (u : Hh → J → ℝ), u ∈ argmax (F θ c π R y) (fun _ => {v | Feas K v}) w →
      (∀ k, S k ≤ w.1 k ∧ w.1 k ≤ wb k) → ∀ h, w.1 h = wb h → S h ≤ wb h * phi (π h) R (y h) (u h)) :
    ∃ (w : Hh → ℝ) (q : J → ℝ) (u : Hh → J → ℝ), (∀ h, 0 < w h) ∧ Feas K u ∧ (∀ j, 0 < q j) ∧
      (∀ h j, resvY (π h) R (w h) (y h) (u h) j ≤ q j) ∧
      (∀ h j, 0 < u h j → resvY (π h) R (w h) (y h) (u h) j = q j) ∧
      (∀ j, ∑ h, u h j = supplyC (θ j) (K j) (c j) (q j)) ∧
      ∀ h, ∑ j, q j * u h j = S h := by
  obtain ⟨sel, hsel, -, hsh⟩ := negishi_shares_continuous (c := c) hθ (fun j => (hK j).le) hπ hR hy
  let ext : (Hh → ℝ) → Pos Hh := fun v => ⟨fun h => max (v h) (S h), fun h => (hS h).trans_le (le_max_right _ _)⟩
  have hext : Continuous ext :=
    Continuous.subtype_mk (continuous_pi fun h => (continuous_apply h).max continuous_const) _
  have hextB : ∀ v ∈ fbox S wb, (ext v).1 = v := fun v hv =>
    funext fun h => max_eq_left (hv h (mem_univ h)).1
  let Φ : Hh → (Hh → ℝ) → ℝ := fun h v => share π y (prof R (sel (ext v))) h
  have hΦ1 : ∀ h v, Φ h v ≤ 1 := fun h v =>
    phi_le_one (fun s => (hπ h s).le) (hπ1 h) hR (hy h) ((hsel (ext v)).1.1 h)
  have hΦf : ∀ h, ∀ v ∈ fbox S wb, v h = wb h → S h ≤ wb h * Φ h v := fun h v hv hvh => by
    have hb : ∀ k, S k ≤ (ext v).1 k ∧ (ext v).1 k ≤ wb k := fun k => by
      rw [hextB v hv]; exact hv k (mem_univ k)
    have := hface (ext v) _ (hsel (ext v)) hb h (by rw [hextB v hv]; exact hvh)
    simpa only [Φ, share_eq] using this
  obtain ⟨w, hw, hwS⟩ := weights_face (Φ := Φ) hS hSw
    (fun h => ((hsh h).comp hext).continuousOn) (fun h v _ => hΦ1 h v) hΦf
  have hwpos : ∀ h, 0 < w h := fun h => (hS h).trans_le (hw h (mem_univ h)).1
  have hextw : ext w = ⟨w, hwpos⟩ := Subtype.ext (hextB w hw)
  set u := sel ⟨w, hwpos⟩ with hudef
  have hu := hsel ⟨w, hwpos⟩
  obtain ⟨q, hq0, hqle, hqeq, hqcl⟩ := price_step hθ hK hπ hR hpay hy ⟨w, hwpos⟩ hu
  refine ⟨w, q, u, hwpos, hu.1, hq0, hqle, hqeq, hqcl, fun h => ?_⟩
  have hphi : w h * phi (π h) R (y h) (u h) = S h := by
    have := hwS h
    simp only [Φ, hextw, share_eq] at this
    exact this
  exact negishi_budget (hqeq h) (hu.1.1 h) hphi

end NegishiFace

end

#print axioms NegishiFace.weights_face
#print axioms NegishiFace.a3_face
