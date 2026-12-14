import ConcaveRevealed

/-! Stage 783 (draft): concave utilities for continuous excess demand, up to any precision (Gap D, concave variant).

Stage 763 (`ConcaveRevealed`) decomposes an excess demand `z` on the `ε`-interior `P` of the price cap into trades
of consumers with continuous, monotone, CONCAVE utilities when `z` is Lipschitz on `P`. Here `z` is only continuous.

(i)   `Pε_compact`: `P` is compact.
(ii)  `infc_le`, `infc_ge`, `infc_lip`: the inf-convolution `g(p) = inf_{q ∈ P} (f q + L‖p − q‖∞)` of a continuous
      `f` is `L`-Lipschitz and within `δ` of `f` on `P` once `L = 2M/η`, where `M` bounds `f` and `η` is a modulus
      of uniform continuity for `δ`.
(iii) `approx`: for every `δ > 0` there is `z̃` with `|z̃ − z| ≤ δ` on `P` that satisfies Walras' law on `P`, is bounded
      and is Lipschitz on `P`. Walras' law is restored by the projection `z̃ = g − (p·g) p`.
(iv)  `approx_decomposition`: so `z̃` is the excess demand of `|S|` consumers with continuous, monotone, concave
      utilities (763): every continuous excess demand on `P` is, uniformly within any `δ`, the excess demand of an
      economy with concave utilities.

Not claimed: an exact concave decomposition of a continuous, non-Lipschitz `z` (finding 89; OPEN). -/

open scoped BigOperators
open Finset

noncomputable section

namespace ConcaveApprox
open ContinuousMantel ConcaveRevealed

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The `ε`-interior of the price cap. -/
def Pε (ε : ℝ) : Set (S → ℝ) := {p | p ∈ (Cap : Set (S → ℝ)) ∧ ∀ s, ε ≤ p s}

omit [DecidableEq S] in
/-- (i) The `ε`-interior is compact. -/
theorem Pε_compact {ε : ℝ} (hε : 0 < ε) : IsCompact (Pε (S := S) ε) := by
  have hcl : IsClosed (Pε (S := S) ε) := by
    have e : Pε (S := S) ε = {p | dot p p = 1} ∩ ⋂ s, {p | ε ≤ p s} := by
      ext p
      simp only [Pε, Cap, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun s => lt_of_lt_of_le hε (h2 s)⟩, h2⟩
    rw [e]
    refine IsClosed.inter (isClosed_eq (by unfold dot; fun_prop) continuous_const)
      (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s))
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : S → ℝ)]
  refine ⟨1, fun p hp => ?_⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
  intro s
  rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_pos (hp.1.2 s)]
  exact RevealedUtility.coord_le_one hp.1 s

/-- The inf-convolution. -/
def infc (P : Set (S → ℝ)) (f : (S → ℝ) → ℝ) (L : ℝ) (p : S → ℝ) : ℝ :=
  ⨅ q : P, (f q + L * dist p (q : S → ℝ))

omit [DecidableEq S] in
theorem infc_bdd {P : Set (S → ℝ)} {f : (S → ℝ) → ℝ} {L M : ℝ} (hL : 0 ≤ L) (hf : ∀ q ∈ P, -M ≤ f q)
    (p : S → ℝ) : BddBelow (Set.range fun q : P => f q + L * dist p (q : S → ℝ)) := by
  refine ⟨-M, ?_⟩
  rintro _ ⟨q, rfl⟩
  have h1 := hf q q.2
  have h2 : 0 ≤ L * dist p (q : S → ℝ) := mul_nonneg hL dist_nonneg
  show -M ≤ f q + L * dist p (q : S → ℝ)
  linarith

omit [DecidableEq S] in
theorem infc_le {P : Set (S → ℝ)} {f : (S → ℝ) → ℝ} {L M : ℝ} (hL : 0 ≤ L) (hf : ∀ q ∈ P, -M ≤ f q)
    {p : S → ℝ} (hp : p ∈ P) : infc P f L p ≤ f p := by
  have h := ciInf_le (infc_bdd hL hf p) ⟨p, hp⟩
  have e : f (⟨p, hp⟩ : P) + L * dist p ((⟨p, hp⟩ : P) : S → ℝ) = f p := by simp
  unfold infc
  exact h.trans_eq e

omit [DecidableEq S] in
theorem infc_ge_neg {P : Set (S → ℝ)} [Nonempty P] {f : (S → ℝ) → ℝ} {L M : ℝ} (hL : 0 ≤ L)
    (hf : ∀ q ∈ P, -M ≤ f q) (p : S → ℝ) : -M ≤ infc P f L p :=
  le_ciInf fun q => by
    have h1 := hf q q.2
    have h2 : 0 ≤ L * dist p (q : S → ℝ) := mul_nonneg hL dist_nonneg
    linarith

omit [DecidableEq S] in
theorem infc_ge {P : Set (S → ℝ)} {f : (S → ℝ) → ℝ} {M η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hM : ∀ q ∈ P, |f q| ≤ M) (hu : ∀ p ∈ P, ∀ q ∈ P, dist p q < η → |f p - f q| < δ)
    {p : S → ℝ} (hp : p ∈ P) : f p - δ ≤ infc P f (2 * M / η) p := by
  have : Nonempty P := ⟨⟨p, hp⟩⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM p hp)
  refine le_ciInf fun q => ?_
  have hq := hM q q.2
  have hpM := hM p hp
  rcases lt_or_ge (dist p (q : S → ℝ)) η with h | h
  · have h1 := hu p hp q q.2 h
    have h2 : 0 ≤ 2 * M / η * dist p (q : S → ℝ) := mul_nonneg (by positivity) dist_nonneg
    rw [abs_lt] at h1
    linarith
  · have h2 : 2 * M ≤ 2 * M / η * dist p (q : S → ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      nlinarith
    rw [abs_le] at hq hpM
    linarith

omit [DecidableEq S] in
theorem infc_lip {P : Set (S → ℝ)} [Nonempty P] {f : (S → ℝ) → ℝ} {L M : ℝ} (hL : 0 ≤ L)
    (hf : ∀ q ∈ P, -M ≤ f q) (p p' : S → ℝ) : infc P f L p ≤ infc P f L p' + L * dist p p' := by
  have h : infc P f L p - L * dist p p' ≤ infc P f L p' := le_ciInf fun q => by
    have h1 : infc P f L p ≤ f q + L * dist p (q : S → ℝ) := ciInf_le (infc_bdd hL hf p) q
    have h2 := mul_le_mul_of_nonneg_left (dist_triangle p p' (q : S → ℝ)) hL
    linarith
  linarith

omit [DecidableEq S] in
theorem infc_abs_lip {P : Set (S → ℝ)} [Nonempty P] {f : (S → ℝ) → ℝ} {L M : ℝ} (hL : 0 ≤ L)
    (hf : ∀ q ∈ P, -M ≤ f q) (p p' : S → ℝ) : |infc P f L p - infc P f L p'| ≤ L * dist p p' := by
  have h1 := infc_lip hL hf p p'
  have h2 := infc_lip hL hf p' p
  rw [dist_comm p' p] at h2
  rw [abs_le]; constructor <;> linarith

omit [DecidableEq S] in
theorem dist_le_sqrt (p q : S → ℝ) : dist p q ≤ √(dist2 p q) := by
  refine (dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun s => ?_
  rw [Real.dist_eq]
  apply Real.abs_le_sqrt
  have := single_le_sum (f := fun s => (p s - q s) ^ 2) (fun s _ => sq_nonneg _) (mem_univ s)
  unfold dist2
  nlinarith [this]

omit [DecidableEq S] in
theorem coord_dist (p q : S → ℝ) (s : S) : |p s - q s| ≤ dist p q := by
  have := dist_le_pi_dist p q s
  rwa [Real.dist_eq] at this

/-- The corrected approximant. -/
def corr (g : (S → ℝ) → S → ℝ) (p : S → ℝ) (k : S) : ℝ := g p k - dot p (g p) * p k

omit [DecidableEq S] in
theorem corr_walras {g : (S → ℝ) → S → ℝ} {p : S → ℝ} (hp : dot p p = 1) : dot p (corr g p) = 0 := by
  have e : dot p (corr g p) = dot p (g p) - dot p (g p) * dot p p := by
    simp only [dot, corr, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e, hp]; ring

omit [DecidableEq S] in
theorem dot_abs_le {p y : S → ℝ} (hp : ∀ s, 0 ≤ p s ∧ p s ≤ 1) {B : ℝ} (hy : ∀ s, |y s| ≤ B) :
    |dot p y| ≤ (Fintype.card S : ℝ) * B := by
  unfold dot
  calc |∑ s, p s * y s| ≤ ∑ s, |p s * y s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : S, B := Finset.sum_le_sum fun s _ => by
        rw [abs_mul, abs_of_nonneg (hp s).1]
        have := hy s
        have := abs_nonneg (y s)
        nlinarith [(hp s).2, (hp s).1]
    _ = (Fintype.card S : ℝ) * B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [DecidableEq S] in
theorem dot_lip {p q a b : S → ℝ} (hp : ∀ s, 0 ≤ p s ∧ p s ≤ 1) {M L d : ℝ}
    (hb : ∀ s, |b s| ≤ M) (hab : ∀ s, |a s - b s| ≤ L * d) (hpq : ∀ s, |p s - q s| ≤ d) :
    |dot p a - dot q b| ≤ (Fintype.card S : ℝ) * ((L + M) * d) := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  calc |∑ s, (p s * a s - q s * b s)| ≤ ∑ s, |p s * a s - q s * b s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : S, (L + M) * d := Finset.sum_le_sum fun s _ => by
        have e : p s * a s - q s * b s = p s * (a s - b s) + b s * (p s - q s) := by ring
        rw [e]
        have h1 : |p s * (a s - b s)| ≤ L * d := by
          rw [abs_mul, abs_of_nonneg (hp s).1]
          have := hab s
          have := abs_nonneg (a s - b s)
          nlinarith [(hp s).2]
        have h2 : |b s * (p s - q s)| ≤ M * d := by
          rw [abs_mul]
          exact mul_le_mul (hb s) (hpq s) (abs_nonneg _) ((abs_nonneg _).trans (hb s))
        calc _ ≤ |p s * (a s - b s)| + |b s * (p s - q s)| := abs_add_le _ _
          _ ≤ (L + M) * d := by linarith
    _ = (Fintype.card S : ℝ) * ((L + M) * d) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [DecidableEq S] in
theorem P_coord {ε : ℝ} {p : S → ℝ} (hp : p ∈ Pε (S := S) ε) (s : S) : 0 ≤ p s ∧ p s ≤ 1 :=
  ⟨(hp.1.2 s).le, RevealedUtility.coord_le_one hp.1 s⟩

omit [DecidableEq S] in
/-- (iii) A Lipschitz approximant satisfying Walras' law. -/
theorem approx (z : (S → ℝ) → S → ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hne : (Pε (S := S) ε).Nonempty)
    (hW : ∀ p ∈ Pε (S := S) ε, dot p (z p) = 0)
    (hz : ∀ k, ContinuousOn (fun p => z p k) (Pε (S := S) ε)) :
    ∃ zt : (S → ℝ) → S → ℝ, ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ k, ∀ p ∈ Pε (S := S) ε, |zt p k - z p k| ≤ δ) ∧
      (∀ p ∈ Pε (S := S) ε, dot p (zt p) = 0) ∧ (∀ k, ∀ q ∈ Pε (S := S) ε, |zt q k| ≤ M) ∧
      (∀ k, ∀ p ∈ Pε (S := S) ε, ∀ q ∈ Pε (S := S) ε, |zt q k - zt p k| ≤ L * √(dist2 p q)) := by
  set P := Pε (S := S) ε with hPdef
  set n : ℝ := (Fintype.card S : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set δ0 := δ / (n + 1) with hδ0
  have hδ0p : 0 < δ0 := div_pos hδ (by linarith)
  have hcomp := Pε_compact (S := S) hε
  have hzc : ContinuousOn (fun p => fun k => z p k) P := continuousOn_pi.2 hz
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hzc
  set M := max C 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hzM : ∀ k, ∀ q ∈ P, |z q k| ≤ M := fun k q hq => by
    have h1 := norm_le_pi_norm (fun k => z q k) k
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((hC q hq).trans (le_max_left _ _))
  have huc := hcomp.uniformContinuousOn_of_continuous hzc
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hη'⟩ := huc δ0 hδ0p
  have hu : ∀ k, ∀ p ∈ P, ∀ q ∈ P, dist p q < η → |z p k - z q k| < δ0 := fun k p hp q hq h => by
    have h1 := lt_of_le_of_lt (dist_le_pi_dist _ _ k) (hη' p hp q hq h)
    rwa [Real.dist_eq] at h1
  obtain ⟨p0, hp0⟩ := hne
  have : Nonempty P := ⟨⟨p0, hp0⟩⟩
  set L0 := 2 * M / η with hL0
  have hL00 : 0 ≤ L0 := by positivity
  have hfM : ∀ k, ∀ q ∈ P, -M ≤ z q k := fun k q hq => (abs_le.1 (hzM k q hq)).1
  set g : (S → ℝ) → S → ℝ := fun p k => infc P (fun q => z q k) L0 p with hg
  -- properties of g
  have hgz : ∀ k, ∀ p ∈ P, |g p k - z p k| ≤ δ0 := fun k p hp => by
    have h1 : g p k ≤ z p k := infc_le hL00 (hfM k) hp
    have h2 : z p k - δ0 ≤ g p k := infc_ge hη hδ0p (hzM k) (hu k) hp
    rw [abs_le]; constructor <;> linarith
  have hgM : ∀ k, ∀ p ∈ P, |g p k| ≤ M := fun k p hp => by
    have h1 : g p k ≤ z p k := infc_le hL00 (hfM k) hp
    have h2 : -M ≤ g p k := infc_ge_neg hL00 (hfM k) p
    have h3 := (abs_le.1 (hzM k p hp)).2
    rw [abs_le]; constructor <;> linarith
  have hgL : ∀ k, ∀ p q : S → ℝ, |g q k - g p k| ≤ L0 * dist q p := fun k p q =>
    infc_abs_lip hL00 (hfM k) q p
  -- the corrected approximant
  refine ⟨corr g, M + n * M, L0 + n * ((L0 + M) * 1) + n * M, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · intro k p hp
    have hpc := P_coord hp
    have hd : |dot p (g p) - dot p (z p)| ≤ n * δ0 := by
      have e : dot p (g p) - dot p (z p) = dot p (fun s => g p s - z p s) := by
        simp only [dot, ← Finset.sum_sub_distrib, mul_sub]
      rw [e]; exact dot_abs_le hpc fun s => hgz s p hp
    rw [hW p hp, sub_zero] at hd
    have e : corr g p k - z p k = (g p k - z p k) - dot p (g p) * p k := by unfold corr; ring
    rw [e]
    have h1 : |dot p (g p) * p k| ≤ n * δ0 := by
      rw [abs_mul, abs_of_nonneg (hpc k).1]
      have := abs_nonneg (dot p (g p))
      nlinarith [(hpc k).2]
    have h2 := abs_sub (g p k - z p k) (dot p (g p) * p k)
    have h3 : δ0 + n * δ0 = δ := by rw [hδ0]; field_simp; ring
    linarith [hgz k p hp]
  · intro p hp; exact corr_walras hp.1.1
  · intro k q hq
    have hqc := P_coord hq
    have hd := dot_abs_le hqc fun s => hgM s q hq
    unfold corr
    have h1 : |dot q (g q) * q k| ≤ n * M := by
      rw [abs_mul, abs_of_nonneg (hqc k).1]
      have := abs_nonneg (dot q (g q))
      nlinarith [(hqc k).2]
    calc |g q k - dot q (g q) * q k| ≤ |g q k| + |dot q (g q) * q k| := abs_sub _ _
      _ ≤ M + n * M := by linarith [hgM k q hq]
  · intro k p hp q hq
    have hpc := P_coord hp
    have hqc := P_coord hq
    set d := dist q p with hd
    have hd0 : 0 ≤ d := dist_nonneg
    have hdq : d ≤ √(dist2 p q) := by rw [hd, dist_comm]; exact dist_le_sqrt p q
    have hpq : ∀ s, |q s - p s| ≤ d := fun s => coord_dist q p s
    have ha : |dot q (g q) - dot p (g p)| ≤ n * ((L0 + M) * d) :=
      dot_lip hqc (fun s => hgM s p hp) (fun s => hgL s p q) hpq
    have hap := dot_abs_le hpc fun s => hgM s p hp
    have e : corr g q k - corr g p k = (g q k - g p k) - ((dot q (g q) - dot p (g p)) * q k
        + dot p (g p) * (q k - p k)) := by unfold corr; ring
    rw [e]
    have h1 : |(dot q (g q) - dot p (g p)) * q k| ≤ n * ((L0 + M) * d) := by
      rw [abs_mul, abs_of_nonneg (hqc k).1]
      have := abs_nonneg (dot q (g q) - dot p (g p))
      nlinarith [(hqc k).2]
    have h2 : |dot p (g p) * (q k - p k)| ≤ n * M * d := by
      rw [abs_mul]
      exact mul_le_mul hap (hpq k) (abs_nonneg _) (by positivity)
    have h3 := hgL k p q
    have h4 := abs_sub (g q k - g p k) ((dot q (g q) - dot p (g p)) * q k + dot p (g p) * (q k - p k))
    have h5 := abs_add_le ((dot q (g q) - dot p (g p)) * q k) (dot p (g p) * (q k - p k))
    have hL1 : 0 ≤ L0 + n * ((L0 + M) * 1) + n * M := by positivity
    have h6 : (L0 + n * ((L0 + M) * 1) + n * M) * d ≤ (L0 + n * ((L0 + M) * 1) + n * M) * √(dist2 p q) :=
      mul_le_mul_of_nonneg_left hdq hL1
    nlinarith

/-- (iv) Every continuous excess demand on the `ε`-interior is, within any `δ`, the excess demand of an economy with
continuous, monotone, concave utilities. -/
theorem approx_decomposition (z : (S → ℝ) → S → ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hne : (Pε (S := S) ε).Nonempty) (hW : ∀ p ∈ Pε (S := S) ε, dot p (z p) = 0)
    (hz : ∀ k, ContinuousOn (fun p => z p k) (Pε (S := S) ε)) :
    ∃ zt : (S → ℝ) → S → ℝ, ∃ M K : ℝ, 0 < K ∧
      (∀ k, ∀ p ∈ Pε (S := S) ε, |zt p k - z p k| ≤ δ) ∧
      let w : S → (S → ℝ) → ℝ := fun k q => (M / ε + 1) * q k + zt q k
      let x : S → (S → ℝ) → S → ℝ := fun k => trade (w k) k
      (∀ p ∈ Pε (S := S) ε, ∀ s, zt p s = ∑ k, x k p s) ∧
      (∀ k, ∀ p ∈ Pε (S := S) ε, dot p (x k p) = 0) ∧
      (∀ k, ∀ p ∈ Pε (S := S) ε, ∀ y, dot p y ≤ 0 →
        U (Pε (S := S) ε) K (w k) k y ≤ U (Pε (S := S) ε) K (w k) k (x k p)) ∧
      (∀ k, Continuous (U (Pε (S := S) ε) K (w k) k)) ∧
      (∀ k y y', (∀ s, y s ≤ y' s) → U (Pε (S := S) ε) K (w k) k y ≤ U (Pε (S := S) ε) K (w k) k y') ∧
      (∀ k, ConcaveOn ℝ Set.univ (U (Pε (S := S) ε) K (w k) k)) := by
  obtain ⟨zt, M, L, hM, hL, hclose, hWt, hzt, hLip⟩ := approx z hε hδ hne hW hz
  set A := 8 * ((M / ε + 1 + L) / ε) ^ 2 * (M / ε + 1 + M) with hA
  have hA0 : 0 ≤ A := by positivity
  set K := A / ε ^ 2 + 1 with hK
  have hK0 : 0 < K := by positivity
  have hKA : A ≤ K * ε ^ 2 := by
    rw [hK, add_mul, div_mul_cancel₀ _ (by positivity)]
    nlinarith [sq_nonneg ε]
  exact ⟨zt, M, K, hK0, hclose,
    ConcaveRevealed.decomposition zt ε M L K hε hM hL hK0 hKA hne hWt hzt hLip⟩

end ConcaveApprox

end

#print axioms ConcaveApprox.Pε_compact
#print axioms ConcaveApprox.infc_ge
#print axioms ConcaveApprox.infc_abs_lip
#print axioms ConcaveApprox.approx
#print axioms ConcaveApprox.approx_decomposition
