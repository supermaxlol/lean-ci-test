import FullCycle
import MixedCycle
import HonestClaims

/-! Stage 524 (draft): the full cycle of stage 507 with any constant relative risk aversion, votes cast with the
voters' own risk aversion, and honest claims.

Household `h` has relative risk aversion `1 + δ_h`, `δ_h > −1`. The events are those of stage 507. Portfolios are the
stage-516 equilibrium; both votes use the utility `ut δ_h` of the same risk aversion instead of the logarithm; and
members file claims on the claims pool, which are audited.

(i) `ut_concave`, `ut_mono`, `cundef_exists`: the utility is concave and increasing, so undefeated choices exist.
(ii) `settled_sum`, `final_sum`, `accounts`: the pools and the resource accounts balance for every tilt, every pooling
     rate and every filing, honest or not.
(iii) `xvotes_undefeated`: both votes of the period end at undefeated choices.
(iv) `xstep_exists`, `xstep_pos`, `xstep_unique`, `xpath_exists_unique`: exactly one path.
(v) `xaccounts`, `xtotal_step`: accounts against output, and a bound on total savings.
(vi) `xsaving_optimal`: consumption, saving and portfolio are jointly optimal at next period's prices.
(vii) `exaggerate_final`, `xhonest`: exaggerating by `d` raises resources after both pools by at most `d`, whatever
      the others file, so with audit probability `α` and penalty `F` per unit, `1 ≤ α F`, honesty is best at any
      risk aversion.

Limits: those of stage 507 other than log utility. The control votes and the income pool are not foreseen when
households buy; stages 510 and 514 treat foresight under common beliefs and do not extend to the different
beliefs and risk aversions used here. Filing takes the pooling rate as given. Votes and filing use expected
utility of resources. Penalties are paid out of equilibrium only. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace CombinedCycle
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle ControlCycle ClaimsCycle FullCycle

section utility

/-- Utility with relative risk aversion `1 + δ`. -/
def ut (δ x : ℝ) : ℝ := if δ = 0 then Real.log x else -(1 / δ) * CrraOverlap.pw δ x

theorem ut_zero (x : ℝ) : ut 0 x = Real.log x := by
  unfold ut; simp only [↓reduceIte]

theorem ut_ne {δ : ℝ} (h : δ ≠ 0) (x : ℝ) : ut δ x = -(1 / δ) * CrraOverlap.pw δ x := by
  unfold ut; simp only [h, ↓reduceIte]

/-- (i) Utility is increasing. -/
theorem ut_mono (δ : ℝ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : ut δ x ≤ ut δ y := by
  have hl := Real.log_le_log hx hxy
  rcases lt_trichotomy δ 0 with h | h | h
  · rw [ut_ne h.ne, ut_ne h.ne]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (neg_pos.2 (one_div_neg.2 h)).le
    exact mul_le_mul_of_nonneg_left hl (neg_pos.2 h).le
  · rw [h, ut_zero, ut_zero]; exact hl
  · rw [ut_ne h.ne', ut_ne h.ne']
    have h1 : CrraOverlap.pw δ y ≤ CrraOverlap.pw δ x := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hl h.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (one_div_pos.2 h).le
    linarith

/-- (i) Utility is concave. -/
theorem ut_concave {δ : ℝ} (hδ : -1 < δ) {x z a b : ℝ} (hx : 0 < x) (hz : 0 < z) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : a * ut δ x + b * ut δ z ≤ ut δ (a * x + b * z) := by
  have hlog : a * Real.log x + b * Real.log z ≤ Real.log (a * x + b * z) := by
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hz) ha hb hab
    simpa only [smul_eq_mul] using h
  have hp : 0 < a * x + b * z := by
    rcases eq_or_lt_of_le ha with h | h
    · rw [← h, zero_add] at hab
      rw [← h, hab]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hz.le)
  rcases lt_trichotomy δ 0 with h | h | h
  · rw [ut_ne h.ne, ut_ne h.ne, ut_ne h.ne, CrraOverlap.pw_rpow δ hx, CrraOverlap.pw_rpow δ hz,
      CrraOverlap.pw_rpow δ hp]
    have h1 := (Real.concaveOn_rpow (p := -δ) (by linarith) (by linarith)).2
      (Set.mem_Ici.2 hx.le) (Set.mem_Ici.2 hz.le) ha hb hab
    simp only [smul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (neg_pos.2 (one_div_neg.2 h)).le
    linarith
  · rw [h, ut_zero, ut_zero, ut_zero]; exact hlog
  · rw [ut_ne h.ne', ut_ne h.ne', ut_ne h.ne']
    have h1 : CrraOverlap.pw δ (a * x + b * z)
        ≤ a * CrraOverlap.pw δ x + b * CrraOverlap.pw δ z := by
      have hE := convexOn_exp.2 (Set.mem_univ (-δ * Real.log x))
        (Set.mem_univ (-δ * Real.log z)) ha hb hab
      simp only [smul_eq_mul] at hE
      refine le_trans (Real.exp_le_exp.2 ?_) hE
      have := mul_le_mul_of_nonneg_left hlog h.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (one_div_pos.2 h).le
    linarith

theorem ut_continuousOn (δ : ℝ) {D : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f D)
    (hpos : ∀ x ∈ D, 0 < f x) : ContinuousOn (fun x => ut δ (f x)) D := by
  have hl : ContinuousOn (fun x => Real.log (f x)) D := hf.log fun x hx => (hpos x hx).ne'
  by_cases h : δ = 0
  · subst h; simp only [ut_zero]; exact hl
  · simp only [ut_ne h]
    unfold CrraOverlap.pw
    exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hl))

/-- (vii) Honest filing at any risk aversion, when a claim raises resources one for one at most. -/
theorem honest {δ : ℝ} (hδ : -1 < δ) {α F d x X : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hF : 1 ≤ α * F)
    (hd : 0 ≤ d) (hX : X ≤ x + d) (hXp : 0 < X) (hpos : 0 < X - F * d) :
    (1 - α) * ut δ X + α * ut δ (X - F * d) ≤ ut δ x := by
  have h1 := ut_concave hδ hXp hpos (sub_nonneg.2 hα1) hα0 (by ring)
  have e : (1 - α) * X + α * (X - F * d) = X - α * F * d := by ring
  rw [e] at h1
  have h2 : d ≤ α * F * d := by
    have := mul_le_mul_of_nonneg_right hF hd
    linarith
  have h3 : 0 < X - α * F * d := by
    rw [← e]
    rcases eq_or_lt_of_le hα0 with h | h
    · rw [← h]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hα1) hXp.le) (mul_pos h hpos)
  exact le_trans h1 (ut_mono δ h3 (by linarith))

end utility

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

section votes

/-- Expected utility after pooling `a` with `Y` at rate `t`. -/
def VC (δ : ℝ) (p a Y : Sx → ℝ) (t : ℝ) : ℝ := ∑ s, p s * ut δ (PoolVote.after a Y t s)

theorem VC_concave {δ : ℝ} (hδ : -1 < δ) {p a Y : Sx → ℝ} (hp : ∀ s, 0 ≤ p s)
    (ha : ∀ s, 0 < a s) (hY : ∀ s, 0 < Y s) : ConcaveOn ℝ (Icc (0 : ℝ) 1) (VC δ p a Y) := by
  refine ⟨convex_Icc 0 1, fun x hx z hz α β hα hβ hαβ => ?_⟩
  unfold VC
  simp only [smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have h := ut_concave hδ (PoolVote.after_pos ha hY hx s) (PoolVote.after_pos ha hY hz s) hα hβ hαβ
  have e : α * PoolVote.after a Y x s + β * PoolVote.after a Y z s
      = PoolVote.after a Y (α * x + β * z) s := by
    unfold PoolVote.after
    linear_combination a s * hαβ
  rw [e] at h
  have := mul_le_mul_of_nonneg_left h (hp s)
  linarith

theorem VC_continuousOn (δ : ℝ) {p a Y : Sx → ℝ} (ha : ∀ s, 0 < a s) (hY : ∀ s, 0 < Y s) :
    ContinuousOn (VC δ p a Y) (Icc (0 : ℝ) 1) := by
  unfold VC
  refine continuousOn_finsetSum _ fun s _ => ContinuousOn.mul continuousOn_const ?_
  refine ut_continuousOn δ ?_ fun x hx => PoolVote.after_pos ha hY hx s
  unfold PoolVote.after
  fun_prop

/-- A choice that no rival defeats under weights `w`. -/
def CUndef (δ : Hh → ℝ) (π y y' : Hh → Sx → ℝ) (w : Hh → ℝ) (m : ℝ) : Prop :=
  m ∈ Icc (0 : ℝ) 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
    (fun k => VC (δ k) (π k) (y k) (y' k) x ≤ VC (δ k) (π k) (y k) (y' k) m), w k

/-- (i) Undefeated choices exist. -/
theorem cundef_exists [Nonempty Hh] {δ : Hh → ℝ} (hδ : ∀ h, -1 < δ h) {π y y' : Hh → Sx → ℝ}
    (hπ : ∀ h s, 0 ≤ π h s) (hy : ∀ h s, 0 < y h s) (hy' : ∀ h s, 0 < y' h s) {w : Hh → ℝ}
    (hw : ∀ h, 0 ≤ w h) : ∃ m, CUndef δ π y y' w m := by
  have hpeak : ∀ h, ∃ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      VC (δ h) (π h) (y h) (y' h) x ≤ VC (δ h) (π h) (y h) (y' h) t := fun h => by
    obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      (VC_continuousOn (δ h) (p := π h) (hy h) (hy' h))
    exact ⟨t, ht, fun x hx => hm hx⟩
  choose t ht hpk using hpeak
  obtain ⟨m, hm, hc, _⟩ := PoolVote.condorcet w t hw
    (fun h => VC (δ h) (π h) (y h) (y' h))
    (fun h => VC_concave (hδ h) (hπ h) (hy h) (hy' h)) ht hpk
  exact ⟨m, hm, hc⟩

/-- A fixed selection of an undefeated choice. -/
def csel (δ : Hh → ℝ) (π y y' : Hh → Sx → ℝ) (w : Hh → ℝ) : ℝ :=
  if h : ∃ m, CUndef δ π y y' w m then h.choose else 0

theorem csel_spec {δ : Hh → ℝ} {π y y' : Hh → Sx → ℝ} {w : Hh → ℝ}
    (h : ∃ m, CUndef δ π y y' w m) : CUndef δ π y y' w (csel δ π y y' w) := by
  unfold csel
  rw [dite_eq_left h]
  exact h.choose_spec

theorem csel_mem (δ : Hh → ℝ) (π y y' : Hh → Sx → ℝ) (w : Hh → ℝ) :
    csel δ π y y' w ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ∃ m, CUndef δ π y y' w m
  · exact (csel_spec h).1
  · unfold csel; rw [dite_eq_right h]; simp

end votes

variable (P : Setup Sx J Hh)

/-- Owners' net payoffs under the tilts `a`. -/
def netA (a : J → ℝ) : Sx → J → ℝ := tilt (eco P).R (altNet P) a

/-- Owners' gross payoffs under the tilts `a`. -/
def grossA (a : J → ℝ) : Sx → J → ℝ := tilt (owners P.κ P.m P.E.R) (owners P.κ P.m P.B) a

/-- Payments to claimants on projects under the tilts `a`. -/
def paidA (a : J → ℝ) : Sx → J → ℝ :=
  tilt (paid P.C (owners P.κ P.m P.E.R)) (paid P.C (owners P.κ P.m P.B)) a

/-- Output per unit under the tilts `a`. -/
def outA (a : J → ℝ) (s : Sx) (j : J) : ℝ :=
  EffortContract.effort (P.κ j) (P.m j) (1 / 2) * tilt P.E.R P.B a s j

/-- Income before the pools. -/
def fincA (a : J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (h : Hh) (s : Sx) : ℝ :=
  P.C.z h s * W (netA P a) (u h) s + (eco P).ς h * surplus (eco P) q u
    + P.C.ρ h * ∑ j, paidA P a s j * (∑ k, u k j)

/-- Allowed claims on the claims pool. -/
def allowA (a : J → ℝ) (u : Hh → J → ℝ) (h : Hh) (s : Sx) : ℝ :=
  P.C.d h s * ((1 - P.C.z h s) * W (netA P a) (u h) s)

/-- The claims pool. -/
def fundA (a : J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (s : Sx) : ℝ :=
  P.C.τ * ∑ h, fincA P a q u h s

/-- Resources after the claims pool when claims `f` are filed. -/
def settledF (a : J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (f : Hh → Sx → ℝ) (h : Hh) (s : Sx) : ℝ :=
  (1 - P.C.τ) * fincA P a q u h s + frac (fundA P a q u s) (∑ k, f k s) * f h s
    + (fundA P a q u s - frac (fundA P a q u s) (∑ k, f k s) * ∑ k, f k s) / Fintype.card Hh

/-- Resources after the income pool at rate `t`. -/
def finalF (a : J → ℝ) (t : ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (f : Hh → Sx → ℝ) (h : Hh) (s : Sx) :
    ℝ :=
  PoolVote.after (settledF P a q u f h) (PoolVote.mean (settledF P a q u f)) t s

/-- The tilts voted by unit holders. -/
def xvotes (δ : Hh → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (j : J) : ℝ :=
  csel δ (eco P).π (VotedCycle.inc (eco P) P.C.z q u) (alt (eco P) (altNet P) P.C.z q u j)
    (fun h => u h j)

/-- Resources after the claims pool in the cycle. -/
def xsettled (δ : Hh → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) : Hh → Sx → ℝ :=
  settledF P (xvotes P δ q u) q u (allowA P (xvotes P δ q u) u)

/-- The voted pooling rate. -/
def xrate (δ : Hh → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) : ℝ :=
  csel δ (eco P).π (xsettled P δ q u) (fun _ => PoolVote.mean (xsettled P δ q u)) (fun _ => 1)

/-- Resources at the end of the period. -/
def xfinal (δ : Hh → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) : Hh → Sx → ℝ :=
  finalF P (xvotes P δ q u) (xrate P δ q u) q u (allowA P (xvotes P δ q u) u)

/-- The equilibrium of the period. -/
abbrev XEq (δ : Hh → ℝ) (S : Hh → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) : Prop :=
  CrraOverlap.CEq (eco P).θ (eco P).K (eco P).c (eco P).π δ (eco P).R S q u

/-- One period. -/
def XStep (δ : Hh → ℝ) (S : Hh → ℝ) (s : Sx) (S' : Hh → ℝ) : Prop :=
  ∃ q u, XEq P δ S q u ∧ ∀ h, S' h = P.γ h * xfinal P δ q u h s / (1 + P.γ h)

theorem xvotes_mem (δ : Hh → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (j : J) :
    xvotes P δ q u j ∈ Icc (0 : ℝ) 1 := csel_mem _ _ _ _ _

theorem xrate_mem (δ : Hh → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) :
    xrate P δ q u ∈ Icc (0 : ℝ) 1 := csel_mem _ _ _ _ _

theorem paidA_nonneg {a : J → ℝ} (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (s : Sx) (j : J) :
    0 ≤ paidA P a s j :=
  tilt_nonneg (fun s j => (net_split P.C (owners_nonneg P.hκ P.hm P.E.hR) s j).2.2.1)
    (fun s j => (net_split P.C (owners_nonneg P.hκ P.hm P.hB) s j).2.2.1) ha s j

theorem splitA (a : J → ℝ) (s : Sx) (j : J) : netA P a s j + paidA P a s j = grossA P a s j := by
  have h1 := (net_split P.C (owners_nonneg P.hκ P.hm P.E.hR) s j).1
  have h2 := (net_split P.C (owners_nonneg P.hκ P.hm P.hB) s j).1
  have e : (eco P).R s j = net P.C (owners P.κ P.m P.E.R) s j := rfl
  unfold netA paidA grossA tilt altNet
  rw [e, ← h1, ← h2]
  ring

theorem gross_halfA (a : J → ℝ) (s : Sx) (j : J) : grossA P a s j = 1 / 2 * outA P a s j := by
  unfold grossA outA tilt
  rw [owners_half, owners_half]
  ring

/-- (ii) The claims pool pays out what it collects, whatever is filed. -/
theorem settled_sum [Nonempty Hh] (a : J → ℝ) (q : J → ℝ) (u : Hh → J → ℝ) (f : Hh → Sx → ℝ)
    (s : Sx) : ∑ h, settledF P a q u f h s = ∑ h, fincA P a q u h s := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold settledF
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN]
  unfold fundA
  ring

/-- (ii) Both pools pay out what they collect. -/
theorem final_sum [Nonempty Hh] (a : J → ℝ) (t : ℝ) (q : J → ℝ) (u : Hh → J → ℝ)
    (f : Hh → Sx → ℝ) (s : Sx) : ∑ h, finalF P a t q u f h s = ∑ h, fincA P a q u h s := by
  have hN : (Fintype.card Hh : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← settled_sum P a q u f s]
  unfold finalF PoolVote.after PoolVote.mean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

variable {P}

section equilibrium
variable {δ S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}

/-- (ii) Accounts before the pools, for every tilt. -/
theorem accounts (e : XEq P δ S q u) (a : J → ℝ) (s : Sx) :
    ∑ h, fincA P a q u h s + ∑ h, (1 - P.C.z h s) * W (netA P a) (u h) s
        + ∑ j, realCost (eco P) u j
      = ∑ j, grossA P a s j * (∑ h, u h j) + ∑ h, S h := by
  have h1 : ∑ h, fincA P a q u h s + ∑ h, (1 - P.C.z h s) * W (netA P a) (u h) s
      = ∑ h, W (netA P a) (u h) s + surplus (eco P) q u
        + ∑ j, paidA P a s j * (∑ k, u k j) := by
    rw [← Finset.sum_add_distrib]
    have e1 : ∀ h, fincA P a q u h s + (1 - P.C.z h s) * W (netA P a) (u h) s
        = W (netA P a) (u h) s + (eco P).ς h * surplus (eco P) q u
          + P.C.ρ h * ∑ j, paidA P a s j * (∑ k, u k j) := fun h => by
      unfold fincA; ring
    simp only [e1, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [(eco P).hς1, P.C.hρ1, one_mul, one_mul]
  have h2 : surplus (eco P) q u + ∑ j, realCost (eco P) u j = ∑ h, S h := by
    rw [← CrraCycle.cspending e]
    unfold surplus
    rw [Finset.sum_sub_distrib]
    ring
  have h3 : ∑ j, grossA P a s j * (∑ h, u h j)
      = ∑ j, netA P a s j * (∑ h, u h j) + ∑ j, paidA P a s j * (∑ k, u k j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← splitA P a s j, add_mul]
  rw [h1, wealth_sum, h3]
  linarith

theorem netA_pos (e : XEq P δ S q u) {a : J → ℝ} (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (h : Hh) (s : Sx) :
    0 < W (netA P a) (u h) s :=
  tilt_wealth_pos (eco P).hR (altNet_nonneg P) (altNet_pos P) ha (e.kkt h).nonneg
    ((e.kkt h).wpos s)

theorem fincA_pos (e : XEq P δ S q u) {a : J → ℝ} (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (h : Hh)
    (s : Sx) : 0 < fincA P a q u h s :=
  add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos (P.C.hz h s) (netA_pos e ha h s))
      (mul_nonneg ((eco P).hς h) (CrraCycle.csurplus_nonneg (E := eco P) e)))
    (mul_nonneg (P.C.hρ h) (Finset.sum_nonneg fun j _ => mul_nonneg (paidA_nonneg P ha s j)
      (Finset.sum_nonneg fun k _ => (e.kkt k).nonneg j)))

theorem fundA_nonneg (e : XEq P δ S q u) {a : J → ℝ} (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (s : Sx) :
    0 ≤ fundA P a q u s :=
  mul_nonneg P.C.hτ0 (Finset.sum_nonneg fun h _ => (fincA_pos e ha h s).le)

theorem allowA_nonneg (e : XEq P δ S q u) {a : J → ℝ} (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (h : Hh)
    (s : Sx) : 0 ≤ allowA P a u h s :=
  mul_nonneg (P.C.hd h s) (mul_nonneg (sub_nonneg.2 (P.C.hz1 h s)) (netA_pos e ha h s).le)

theorem settledF_pos (e : XEq P δ S q u) {a : J → ℝ} (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1)
    {f : Hh → Sx → ℝ} (hf : ∀ h s, 0 ≤ f h s) (h : Hh) (s : Sx) : 0 < settledF P a q u f h s := by
  have h1 := mul_pos (sub_pos.2 P.C.hτ1) (fincA_pos e ha h s)
  have hP := fundA_nonneg e ha s
  have h2 : 0 ≤ frac (fundA P a q u s) (∑ k, f k s) * f h s :=
    mul_nonneg (frac_nonneg hP) (hf h s)
  have h3 : 0 ≤ (fundA P a q u s - frac (fundA P a q u s) (∑ k, f k s) * ∑ k, f k s)
      / (Fintype.card Hh : ℝ) := div_nonneg (sub_nonneg.2 (pay_le_pool hP)) (Nat.cast_nonneg _)
  unfold settledF
  linarith

theorem finalF_pos [Nonempty Hh] (e : XEq P δ S q u) {a : J → ℝ} (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {f : Hh → Sx → ℝ} (hf : ∀ h s, 0 ≤ f h s) (h : Hh) (s : Sx) :
    0 < finalF P a t q u f h s :=
  PoolVote.after_pos (settledF_pos e ha hf h) (PoolVote.mean_pos (settledF_pos e ha hf)) ht s

theorem xsettled_pos (e : XEq P δ S q u) (h : Hh) (s : Sx) : 0 < xsettled P δ q u h s :=
  settledF_pos e (xvotes_mem P δ q u) (allowA_nonneg e (xvotes_mem P δ q u)) h s

theorem xfinal_pos [Nonempty Hh] (e : XEq P δ S q u) (h : Hh) (s : Sx) : 0 < xfinal P δ q u h s :=
  finalF_pos e (xvotes_mem P δ q u) (xrate_mem P δ q u)
    (allowA_nonneg e (xvotes_mem P δ q u)) h s

theorem xinc_pos (e : XEq P δ S q u) (h : Hh) (s : Sx) :
    0 < VotedCycle.inc (eco P) P.C.z q u h s :=
  add_pos_of_pos_of_nonneg (mul_pos (P.C.hz h s) ((e.kkt h).wpos s))
    (mul_nonneg ((eco P).hς h) (CrraCycle.csurplus_nonneg (E := eco P) e))

theorem xalt_pos (e : XEq P δ S q u) (j : J) (h : Hh) (s : Sx) :
    0 < alt (eco P) (altNet P) P.C.z q u j h s := by
  have h1 := tilt_wealth_pos (a := fun k => if k = j then 1 else 0) (eco P).hR (altNet_nonneg P)
    (altNet_pos P) (fun k => by by_cases hk : k = j <;> simp [hk]) (e.kkt h).nonneg
    ((e.kkt h).wpos s)
  rw [single_tilt, one_mul] at h1
  exact add_pos_of_pos_of_nonneg (mul_pos (P.C.hz h s) h1)
    (mul_nonneg ((eco P).hς h) (CrraCycle.csurplus_nonneg (E := eco P) e))

/-- (iii) The votes of a period end at undefeated choices. -/
theorem xvotes_undefeated [Nonempty Hh] (hδ : ∀ h, -1 < δ h) (e : XEq P δ S q u) :
    (∀ j, CUndef δ (eco P).π (VotedCycle.inc (eco P) P.C.z q u)
      (alt (eco P) (altNet P) P.C.z q u j) (fun h => u h j) (xvotes P δ q u j)) ∧
    CUndef δ (eco P).π (xsettled P δ q u) (fun _ => PoolVote.mean (xsettled P δ q u))
      (fun _ => 1) (xrate P δ q u) :=
  ⟨fun j => csel_spec (cundef_exists hδ (fun h s => ((eco P).hπ h s).le) (xinc_pos e)
      (xalt_pos e j) fun h => (e.kkt h).nonneg j),
    csel_spec (cundef_exists hδ (fun h s => ((eco P).hπ h s).le) (xsettled_pos e)
      (fun _ => PoolVote.mean_pos (xsettled_pos e)) fun _ => zero_le_one)⟩

/-- (vii) Exaggerating by `d` raises final resources by at most `d`, whatever the others file. -/
theorem exaggerate_final [Nonempty Hh] (e : XEq P δ S q u) {a : J → ℝ}
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {f f' : Hh → Sx → ℝ} {h : Hh}
    {s : Sx} {d : ℝ} (hfh : 0 ≤ f h s) (hd : 0 ≤ d) (hoff : ∀ k, k ≠ h → f' k s = f k s)
    (hown : f' h s = f h s + d) : finalF P a t q u f' h s ≤ finalF P a t q u f h s + d := by
  set O := ∑ k ∈ Finset.univ.erase h, f k s with hO
  have e1 : ∑ k, f k s = O + f h s := (Finset.sum_erase_add _ _ (Finset.mem_univ h)).symm
  have e2 : ∑ k, f' k s = O + f h s + d := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ h), hown, hO, add_assoc]
    congr 1
    exact Finset.sum_congr rfl fun k hk => hoff k (Finset.ne_of_mem_erase hk)
  have r1 : settledF P a q u f h s = HonestClaims.res (fundA P a q u s) O
      ((1 - P.C.τ) * fincA P a q u h s) (Fintype.card Hh) (f h s) 0 := by
    unfold settledF HonestClaims.res
    rw [e1, add_zero, add_zero]
  have r2 : settledF P a q u f' h s = HonestClaims.res (fundA P a q u s) O
      ((1 - P.C.τ) * fincA P a q u h s) (Fintype.card Hh) (f h s) d := by
    unfold settledF HonestClaims.res
    rw [e2, hown]
  have h1 : settledF P a q u f' h s ≤ settledF P a q u f h s + d := by
    rw [r1, r2]
    exact HonestClaims.exaggerate_le (fundA_nonneg e ha s) (Nat.cast_nonneg _) hfh hd
  have hm : PoolVote.mean (settledF P a q u f') s = PoolVote.mean (settledF P a q u f) s := by
    unfold PoolVote.mean
    rw [settled_sum, settled_sum]
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht.2)
  have h3 := mul_nonneg ht.1 hd
  unfold finalF PoolVote.after
  rw [hm]
  linarith

/-- (vii) Honest filing is best in expectation, whatever the others file, at any risk aversion. -/
theorem xhonest [Nonempty Hh] (hδ : ∀ h, -1 < δ h) (e : XEq P δ S q u) {a : J → ℝ}
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {f f' : Hh → Sx → ℝ}
    (hf : ∀ h s, 0 ≤ f h s) {h : Hh} {d : Sx → ℝ} (hd : ∀ s, 0 ≤ d s)
    (hoff : ∀ k s, k ≠ h → f' k s = f k s) (hown : ∀ s, f' h s = f h s + d s) {α F : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hF : 1 ≤ α * F)
    (hpos : ∀ s, 0 < finalF P a t q u f' h s - F * d s) :
    ∑ s, (eco P).π h s * ((1 - α) * ut (δ h) (finalF P a t q u f' h s)
        + α * ut (δ h) (finalF P a t q u f' h s - F * d s))
      ≤ ∑ s, (eco P).π h s * ut (δ h) (finalF P a t q u f h s) := by
  have hf' : ∀ k s, 0 ≤ f' k s := fun k s => by
    by_cases hk : k = h
    · rw [hk, hown]; exact add_nonneg (hf h s) (hd s)
    · rw [hoff k s hk]; exact hf k s
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (honest (hδ h) hα0 hα1 hF (hd s)
      (exaggerate_final e ha ht (hf h s) (hd s) (fun k hk => hoff k s hk) (hown s))
      (finalF_pos e ha ht hf' h s) (hpos s)) ((eco P).hπ h s).le

end equilibrium

variable (P)

/-- (iv) A next state exists. -/
theorem xstep_exists [Nonempty Hh] {δ : Hh → ℝ} (hδ : ∀ h, -1 < δ h) {S : Hh → ℝ}
    (hS : ∀ h, 0 < S h) (s : Sx) : ∃ S', XStep P δ S s S' := by
  obtain ⟨q, u, e⟩ := MixedCrra.mixed_exists (eco P).hθ (eco P).hc (eco P).hK hS (eco P).hπ
    (eco P).hπ1 hδ (eco P).hR (eco P).hcov (eco P).hpay
  exact ⟨_, q, u, e, fun _ => rfl⟩

variable {P}

theorem xstep_pos [Nonempty Hh] {δ S S' : Hh → ℝ} {s : Sx} (h : XStep P δ S s S') (k : Hh) :
    0 < S' k := by
  obtain ⟨q, u, e, hn⟩ := h
  rw [hn]
  exact div_pos (mul_pos (P.hγ k) (xfinal_pos e k s)) (by linarith [P.hγ k])

/-- Surplus is unique. -/
theorem xsurplus_unique {δ : Hh → ℝ} (hδ : ∀ h, -1 < δ h) {S : Hh → ℝ} (hS : ∀ h, 0 < S h)
    {q q' : J → ℝ} {u u' : Hh → J → ℝ} (e : XEq P δ S q u) (e' : XEq P δ S q' u') :
    surplus (eco P) q u = surplus (eco P) q' u' := by
  obtain ⟨_, hX, hq⟩ := MixedCrra.mixed_unique (eco P).hθ hS (eco P).hπ (eco P).hπ1 hδ e e'
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold realCost
  rw [← hX j]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun h (_ : h ∈ Finset.univ) =>
    (e.kkt h).nonneg j) with h0 | h0
  · rw [← h0]; ring
  · rw [hq j h0]

/-- (iv) The next state is unique. -/
theorem xstep_unique {δ : Hh → ℝ} (hδ : ∀ h, -1 < δ h) {S : Hh → ℝ} (hS : ∀ h, 0 < S h) {s : Sx}
    {S1 S2 : Hh → ℝ} (h1 : XStep P δ S s S1) (h2 : XStep P δ S s S2) : S1 = S2 := by
  obtain ⟨q, u, e, hn⟩ := h1
  obtain ⟨q', u', e', hn'⟩ := h2
  have hu : u = u' := funext fun h => P.hinj _ _
    ((MixedCrra.mixed_unique (eco P).hθ hS (eco P).hπ (eco P).hπ1 hδ e e').1 h)
  subst hu
  have hsur := xsurplus_unique hδ hS e e'
  have hinc : VotedCycle.inc (eco P) P.C.z q u = VotedCycle.inc (eco P) P.C.z q' u := by
    funext h t; unfold VotedCycle.inc; rw [hsur]
  have halt : alt (eco P) (altNet P) P.C.z q u = alt (eco P) (altNet P) P.C.z q' u := by
    funext j h t; unfold alt; rw [hsur]
  have hv : xvotes P δ q u = xvotes P δ q' u := by
    funext j; unfold xvotes; rw [hinc, halt]
  have hf : ∀ a, fincA P a q u = fincA P a q' u := fun a => by
    funext h t; unfold fincA; rw [hsur]
  have hst : ∀ a f, settledF P a q u f = settledF P a q' u f := fun a f => by
    funext h t; unfold settledF fundA; rw [hf a]
  have hs : xsettled P δ q u = xsettled P δ q' u := by
    unfold xsettled; rw [hv, hst]
  have hr : xrate P δ q u = xrate P δ q' u := by
    unfold xrate; rw [hs]
  have hfin : xfinal P δ q u = xfinal P δ q' u := by
    funext h t
    unfold xfinal finalF
    rw [hv, hr, hst]
  funext h
  rw [hn h, hn' h, hfin]

variable (P)

/-- (iv) Exactly one path for each sequence of states. -/
theorem xpath_exists_unique [Nonempty Hh] {δ : Hh → ℝ} (hδ : ∀ h, -1 < δ h) {S0 : Hh → ℝ}
    (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, XStep P δ (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, XStep P δ (T t) (ω t) (T (t + 1))) → T = S :=
  CrraCycle.path_of (Good := fun S : Hh → ℝ => ∀ h, 0 < S h)
    (fun _ hS s => xstep_exists P hδ hS s) (fun _ _ _ _ h => xstep_pos h)
    (fun _ _ _ _ hS h1 h2 => xstep_unique hδ hS h1 h2) hS0 ω

variable {P}

/-- (v) The accounts of a period: uses on the left, output and savings on the right. -/
theorem xaccounts [Nonempty Hh] {δ S : Hh → ℝ} {q : J → ℝ} {u : Hh → J → ℝ}
    (e : XEq P δ S q u) {S' : Hh → ℝ} {s : Sx}
    (hS' : ∀ h, S' h = P.γ h * xfinal P δ q u h s / (1 + P.γ h)) :
    ∑ h, xfinal P δ q u h s / (1 + P.γ h) + ∑ h, S' h
        + ∑ h, (1 - P.C.z h s) * W (netA P (xvotes P δ q u)) (u h) s
        + ∑ j, 1 / 2 * outA P (xvotes P δ q u) s j * (∑ h, u h j) + ∑ j, realCost (eco P) u j
      = ∑ j, outA P (xvotes P δ q u) s j * (∑ h, u h j) + ∑ h, S h := by
  have h1 := accounts e (xvotes P δ q u) s
  have h2 : ∑ h, xfinal P δ q u h s = ∑ h, fincA P (xvotes P δ q u) q u h s :=
    final_sum P _ _ _ _ _ s
  have h3 : ∑ h, xfinal P δ q u h s / (1 + P.γ h) + ∑ h, S' h = ∑ h, xfinal P δ q u h s := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    have : 1 + P.γ h ≠ 0 := by have := P.hγ h; linarith
    rw [hS']; field_simp
  have h4 : ∑ j, grossA P (xvotes P δ q u) s j * (∑ h, u h j)
      = ∑ j, 1 / 2 * outA P (xvotes P δ q u) s j * (∑ h, u h j) :=
    Finset.sum_congr rfl fun j _ => by rw [gross_halfA]
  have h5 : ∑ j, outA P (xvotes P δ q u) s j * (∑ h, u h j)
      = ∑ j, 1 / 2 * outA P (xvotes P δ q u) s j * (∑ h, u h j)
        + ∑ j, 1 / 2 * outA P (xvotes P δ q u) s j * (∑ h, u h j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- (v) Bound on total savings. -/
theorem xtotal_step [Nonempty Hh] {δ : Hh → ℝ} {b M : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ h, P.γ h / (1 + P.γ h) ≤ b)
    (hM : ∀ s, ∑ j, max (owners P.κ P.m P.E.R s j) (owners P.κ P.m P.B s j) * P.E.K j ≤ M)
    {S S' : Hh → ℝ} {s : Sx} (h : XStep P δ S s S') : ∑ h, S' h ≤ b * (M + ∑ h, S h) := by
  obtain ⟨q, u, e, hn⟩ := h
  simp only [hn]
  have h1 : ∑ h, P.γ h * xfinal P δ q u h s / (1 + P.γ h) ≤ b * ∑ h, xfinal P δ q u h s := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (hb h) (xfinal_pos e h s).le
  refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hb0)
  have h2 := accounts e (xvotes P δ q u) s
  have h2' : ∑ h, xfinal P δ q u h s = ∑ h, fincA P (xvotes P δ q u) q u h s :=
    final_sum P _ _ _ _ _ s
  have h3 : 0 ≤ ∑ h, (1 - P.C.z h s) * W (netA P (xvotes P δ q u)) (u h) s :=
    Finset.sum_nonneg fun h _ => mul_nonneg (sub_nonneg.2 (P.C.hz1 h s))
      (netA_pos e (xvotes_mem P δ q u) h s).le
  have h4 : 0 ≤ ∑ j, realCost (eco P) u j := Finset.sum_nonneg fun j _ => by
    have h5 : 0 ≤ ∑ h, u h j := Finset.sum_nonneg fun h _ => (e.kkt h).nonneg j
    exact add_nonneg (mul_nonneg ((eco P).hc j) h5)
      (div_nonneg (sq_nonneg _) (by have := (eco P).hθ j; linarith))
  have h6 : ∑ j, grossA P (xvotes P δ q u) s j * (∑ h, u h j)
      ≤ ∑ j, max (owners P.κ P.m P.E.R s j) (owners P.κ P.m P.B s j) * P.E.K j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hX : ∑ h, u h j ≤ P.E.K j := by rw [e.clears j]; exact min_le_right _ _
    have hX0 : 0 ≤ ∑ h, u h j := Finset.sum_nonneg fun h _ => (e.kkt h).nonneg j
    have hmem := xvotes_mem P δ q u j
    have ht : grossA P (xvotes P δ q u) s j
        ≤ max (owners P.κ P.m P.E.R s j) (owners P.κ P.m P.B s j) := by
      unfold grossA tilt
      have a1 := mul_le_mul_of_nonneg_left
        (le_max_left (owners P.κ P.m P.E.R s j) (owners P.κ P.m P.B s j)) (sub_nonneg.2 hmem.2)
      have a2 := mul_le_mul_of_nonneg_left
        (le_max_right (owners P.κ P.m P.E.R s j) (owners P.κ P.m P.B s j)) hmem.1
      linarith
    exact mul_le_mul ht hX hX0
      (le_trans (owners_nonneg P.hκ P.hm P.E.hR s j) (le_max_left _ _))
  linarith [hM s]

/-- (vi) Consumption, saving and portfolio are jointly optimal at next period's prices. -/
theorem xsaving_optimal [Nonempty Hh] {δ : Hh → ℝ} (hδ : ∀ h, -1 < δ h) {S S' : Hh → ℝ} {s : Sx}
    {q : J → ℝ} {u : Hh → J → ℝ} (e : XEq P δ S q u)
    (hS' : ∀ h, S' h = P.γ h * xfinal P δ q u h s / (1 + P.γ h)) {q' : J → ℝ} {u' : Hh → J → ℝ}
    (e' : XEq P δ S' q' u') (h : Hh) {c : ℝ} {v : J → ℝ} (hc : 0 < c) (hv : ∀ j, 0 ≤ v j)
    (hd : MixedCrra.Dom ((eco P).π h) (δ h) (eco P).R v)
    (hb : c + ∑ j, q' j * v j ≤ xfinal P δ q u h s) :
    Real.log c + P.γ h * MixedCrra.Val ((eco P).π h) (δ h) (eco P).R v
      ≤ Real.log (xfinal P δ q u h s / (1 + P.γ h))
        + P.γ h * MixedCrra.Val ((eco P).π h) (δ h) (eco P).R (u' h) :=
  MixedCycle.joint_optimal (P.hγ h) (xfinal_pos e h s) (eco P).hR ((eco P).hπ h) ((eco P).hπ1 h)
    (hδ h) (by rw [← hS' h]; exact e'.kkt h) hc hv hd hb

end CombinedCycle

end

#print axioms CombinedCycle.ut_concave
#print axioms CombinedCycle.cundef_exists
#print axioms CombinedCycle.settled_sum
#print axioms CombinedCycle.final_sum
#print axioms CombinedCycle.accounts
#print axioms CombinedCycle.xvotes_undefeated
#print axioms CombinedCycle.xstep_exists
#print axioms CombinedCycle.xstep_pos
#print axioms CombinedCycle.xstep_unique
#print axioms CombinedCycle.xpath_exists_unique
#print axioms CombinedCycle.xaccounts
#print axioms CombinedCycle.xtotal_step
#print axioms CombinedCycle.xsaving_optimal
#print axioms CombinedCycle.exaggerate_final
#print axioms CombinedCycle.xhonest
