import ProductiveOwnershipGE
import ClaimsIncentive

/-!
# Stage 846: an integrated ownership-based financial economy

Stages 840 and 841 placed enterprises and the energy fund inside a sequential economy with
date-by-date budgets, but ownership shares were fixed, capital calls were paid pro rata, and
neither protection reserves nor evidence-determined payouts were part of the equilibrium.

Here one simultaneous fixed-point equilibrium couples all six mechanisms under a single
endogenous price system `(p, v)`, where `p (d, g)` is the spot price of physical good `g` at
date-event `d` and `v j` is the date-`d₀` acquisition price of enterprise `j`'s ownership:

1. **Households choose consumption and fund contributions jointly.** Each household `i`
   maximises its own utility `U i` over all unbounded consumption paths `x i ≥ 0` and
   voluntary fund holdings `h i ≥ 0` (contributions `b i f = q f * h i f`), subject to a
   separate budget at every date `d ∈ D` (no borrowing, no forward sales, no fixed-interest
   claims).
2. **Enterprises produce.** Each enterprise `j` chooses a production plan `y j ∈ Y j` that
   maximises total value `val p (y j)` at the equilibrium prices `p`. Under operating-date
   shutdown (`Y_op`), operating-date value `vd p d (y j)` is non-negative at every `d ≠ d₀`,
   and every enterprise calling capital satisfies the Stage 832/841 return equation with
   `R_j ≥ 1`.
3. **Funds acquire ownership.** Each fund `f` chooses its unit enterprise-ownership portfolio
   `α f`, physical reserve schedule `r f`, and evidence test strictness `σ f`. Scaled by total
   household subscriptions `H f = ∑ i, h i f`, fund `f` acquires ownership `A f j = H f * α f j`
   in enterprise `j` and sets aside physical reserve `R f d g = H f * r f d g`, financed with
   exact equality by total household contributions `B f = ∑ i, b i f`.
4. **Reserves protect claims.** Fund `f` purchases physical reserve goods at date `d₀` and
   releases them at each later date `d ≠ d₀`, clearing in the same physical goods markets as
   households and enterprises. At equilibrium prices `p`, the reserve value `vd p d (R f d)`
   covers all evidence-certified honest claims and false-claim leakage at every `d ≠ d₀`,
   keeping owner dividends non-negative (limited liability, no default).
5. **Evidence determines payouts.** Each fund's test strictness `σ f ∈ [0, 1]` is chosen
   jointly at equilibrium prices `p`: false claims are unprofitable (`ClaimsIncentive.gain ≤ 0`)
   when claims and stakes are valued at `p`; accepted honest claims `(1 - βe f (σ f))` of the
   loss basket are paid to claimants `γ i f d` inside their date-`d` budgets; and residual
   dividends net of claims and false-claim leakage are paid pro rata to contributors `h i f`
   inside their date-`d` budgets.
6. **All date-by-date budgets and markets clear under `(p, v)`.** Date-`d₀` goods (including
   reserve purchases), enterprise ownership shares (`∑ f, A f j ≤ 1`), and every later date-`d`
   goods market (including reserve releases) clear simultaneously, and every household is
   strictly solvent at every date.

Additional theorems in this module:
* `integrated_energy_ownership_equilibrium`: instantiates an enterprise as the Stage 815
  energy-to-compute fund (`fundSet`), deriving its optimal energy allocation at equilibrium
  prices jointly with households, funds, reserves and evidence.
* `strict_monotone_clearing`: under strictly monotone utility, every goods price is strictly
  positive, every household exhausts every date budget, date-`d₀` goods clear with exact
  equality, enterprise ownership satisfies complementary slackness (`v j * (1 - ∑ f, A f j) = 0`),
  and later-date goods clear with exact equality when enterprise ownership clears and leakage is 0.
* `active_economy_witness`: a concrete 2-household, 2-date economy proved to have strictly
  positive household contributions, 100% enterprise ownership acquired at a strictly positive
  price `v > 0`, a strictly positive physical reserve protecting strictly positive certified
  claims paid to the claimant household, active incentive-compatible evidence, and exact
  clearing in every goods and ownership market.

Supplied primitives (not derived): household preferences `U`, endowments `ω`, initial founding
shares `θ₀`, enterprise technologies `Y`, fund unit scale `K`, evidence error curves `αe, βe`,
real claim/stake baskets `Lhon, Lfal, Kstk`, claim incidence `γ`, and enterprise/fund objectives.
Not claimed: uniqueness, stability, convergence of price adjustment, Pareto efficiency of the
sequential equilibrium, or an infinite horizon.
-/

noncomputable section
open scoped BigOperators
open Filter Topology GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy ProductiveOwnershipGE

namespace IntegratedOwnershipEconomy

/-! ### Elementary Slater and finite-extremum helpers -/

section Helpers

/-- Scaling factor moving a convex constraint value `a` toward a strict Slater value `b < 0`. -/
def slaterT (a b : ℝ) : ℝ := max a 0 / (max a 0 - b)

theorem slaterT_nonneg (a b : ℝ) (hb : b < 0) : 0 ≤ slaterT a b :=
  div_nonneg (le_max_right a 0) (by linarith [le_max_right a 0])

theorem slaterT_lt_one (a b : ℝ) (hb : b < 0) : slaterT a b < 1 := by
  unfold slaterT
  have hden : 0 < max a 0 - b := by linarith [le_max_right a 0]
  rw [div_lt_one hden]
  linarith

theorem slaterT_comb_nonpos {a b t : ℝ} (hb : b < 0) (ht : slaterT a b ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * a + t * b ≤ 0 := by
  have ht0 : 0 ≤ t := (slaterT_nonneg a b hb).trans ht
  by_cases ha : a ≤ 0
  · have h1 : (1 - t) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) ha
    have h2 : t * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hb.le
    linarith
  · push Not at ha
    unfold slaterT at ht
    rw [max_eq_left ha.le] at ht
    have hden : 0 < a - b := by linarith
    rw [div_le_iff₀ hden] at ht
    nlinarith

theorem tendsto_slaterT {a b : ℕ → ℝ} {a0 b0 : ℝ} (ha : Tendsto a atTop (𝓝 a0))
    (hb : Tendsto b atTop (𝓝 b0)) (ha0 : a0 ≤ 0) (hb0 : b0 < 0) :
    Tendsto (fun n => slaterT (a n) (b n)) atTop (𝓝 0) := by
  have hmax : Tendsto (fun n => max (a n) 0) atTop (𝓝 0) := by
    have h := ha.max (tendsto_const_nhds (x := (0 : ℝ)))
    rwa [max_eq_right ha0] at h
  have hden : Tendsto (fun n => max (a n) 0 - b n) atTop (𝓝 (-b0)) := by
    have h := hmax.sub hb
    rwa [zero_sub] at h
  have hdiv := hmax.div hden (by linarith : -b0 ≠ 0)
  rwa [zero_div] at hdiv

theorem tendsto_finset_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ℕ → ι → ℝ)
    {L : ℝ} (hf : ∀ i ∈ s, Tendsto (fun n => f n i) atTop (𝓝 L)) :
    Tendsto (fun n => s.inf' hs (f n)) atTop (𝓝 L) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hfa := hf a (Finset.mem_cons_self a t)
    have hft := ih (fun i hi => hf i (Finset.mem_cons.2 (Or.inr hi)))
    have heq : (fun n => (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) (f n))
        = (fun n => min (f n a) (t.inf' ht (f n))) := by
      funext n
      exact Finset.inf'_cons ht (f n)
    rw [heq]
    have h := hfa.min hft
    rwa [min_self] at h

theorem tendsto_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ℕ → ι → ℝ)
    {L : ℝ} (hf : ∀ i ∈ s, Tendsto (fun n => f n i) atTop (𝓝 L)) :
    Tendsto (fun n => s.sup' hs (f n)) atTop (𝓝 L) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hfa := hf a (Finset.mem_cons_self a t)
    have hft := ih (fun i hi => hf i (Finset.mem_cons.2 (Or.inr hi)))
    have heq : (fun n => (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) (f n))
        = (fun n => max (f n a) (t.sup' ht (f n))) := by
      funext n
      exact Finset.sup'_cons ht (f n)
    rw [heq]
    have h := hfa.max hft
    rwa [max_self] at h

end Helpers

/-! ### Joint price space: dated goods and date-`d₀` enterprise ownership -/

section PriceSpace
variable {D G J : Type*} [Fintype D] [Fintype G] [Fintype J] [DecidableEq D]

/-- Spot goods prices `p (d, g)` extracted from a joint price vector `pv`. -/
def pg (pv : ((D × G) ⊕ J) → ℝ) : D × G → ℝ := fun s => pv (Sum.inl s)

/-- Date-`d₀` enterprise ownership prices `v j` extracted from `pv`. -/
def ve (pv : ((D × G) ⊕ J) → ℝ) : J → ℝ := fun j => pv (Sum.inr j)

/-- Joint date-`d₀` price block: date-`d₀` goods together with enterprise ownership shares. -/
def block0 (d₀ : D) (pv : ((D × G) ⊕ J) → ℝ) : G ⊕ J → ℝ :=
  fun u => match u with
    | Sum.inl g => pv (Sum.inl (d₀, g))
    | Sum.inr j => pv (Sum.inr j)

/-- Spot price block at date `d`. -/
def blockD (pv : ((D × G) ⊕ J) → ℝ) (d : D) : G → ℝ := fun g => pv (Sum.inl (d, g))

/-- Combined date-`d₀` inner product (goods at `d₀` plus enterprise shares). -/
def vd0 (d₀ : D) (pv z : ((D × G) ⊕ J) → ℝ) : ℝ :=
  (∑ g, pv (Sum.inl (d₀, g)) * z (Sum.inl (d₀, g))) + ∑ j, pv (Sum.inr j) * z (Sum.inr j)

/-- Date-`d` goods inner product. -/
def vdD (pv z : ((D × G) ⊕ J) → ℝ) (d : D) : ℝ :=
  ∑ g, pv (Sum.inl (d, g)) * z (Sum.inl (d, g))

/-- Joint price set: `(p(d₀, ·), v)` lies in `priceSimplex (G ⊕ J)` and each later date's
spot prices `p(d, ·)` lie in `priceSimplex G`. -/
def PFin (D G J : Type*) [Fintype G] [Fintype J] (d₀ : D) : Set (((D × G) ⊕ J) → ℝ) :=
  {pv | block0 d₀ pv ∈ priceSimplex (G ⊕ J) ∧ ∀ d, d ≠ d₀ → blockD pv d ∈ priceSimplex G}

omit [Fintype D] [Fintype G] [Fintype J] [DecidableEq D] in
theorem continuous_pg : Continuous (pg : (((D × G) ⊕ J) → ℝ) → D × G → ℝ) :=
  continuous_pi (fun s => continuous_apply (Sum.inl s))

omit [Fintype D] [Fintype G] [Fintype J] [DecidableEq D] in
theorem continuous_ve : Continuous (ve : (((D × G) ⊕ J) → ℝ) → J → ℝ) :=
  continuous_pi (fun j => continuous_apply (Sum.inr j))

omit [Fintype D] [Fintype G] [Fintype J] [DecidableEq D] in
theorem continuous_block0 (d₀ : D) : Continuous (block0 (G := G) (J := J) d₀) :=
  continuous_pi (fun u => by
    cases u with
    | inl g => exact continuous_apply (Sum.inl (d₀, g))
    | inr j => exact continuous_apply (Sum.inr j))

omit [Fintype D] [Fintype G] [Fintype J] [DecidableEq D] in
theorem continuous_blockD (d : D) : Continuous (fun pv : ((D × G) ⊕ J) → ℝ => blockD pv d) :=
  continuous_pi (fun g => continuous_apply (Sum.inl (d, g)))

omit [Fintype D] [DecidableEq D] in
theorem PFin_nonneg {d₀ : D} {pv : ((D × G) ⊕ J) → ℝ} (hpv : pv ∈ PFin D G J d₀) :
    (∀ s, 0 ≤ pg pv s) ∧ (∀ j, 0 ≤ ve pv j) := by
  classical
  refine ⟨fun ⟨d, g⟩ => ?_, fun j => hpv.1.1 (Sum.inr j)⟩
  by_cases h : d = d₀
  · subst h; exact hpv.1.1 (Sum.inl g)
  · exact (hpv.2 d h).1 g

omit [Fintype D] [DecidableEq D] in
theorem PFin_closed (d₀ : D) : IsClosed (PFin D G J d₀) := by
  have h1 : IsClosed {pv : ((D × G) ⊕ J) → ℝ | block0 d₀ pv ∈ priceSimplex (G ⊕ J)} :=
    priceSimplex_compact.isClosed.preimage (continuous_block0 d₀)
  have h2 : IsClosed {pv : ((D × G) ⊕ J) → ℝ | ∀ d, d ≠ d₀ → blockD pv d ∈ priceSimplex G} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun d => isClosed_iInter (fun _ =>
      priceSimplex_compact.isClosed.preimage (continuous_blockD d)))
  exact h1.inter h2

omit [Fintype D] [DecidableEq D] in
theorem PFin_compact (d₀ : D) : IsCompact (PFin D G J d₀) := by
  classical
  refine (isCompact_univ_pi (fun _ : (D × G) ⊕ J => isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    (PFin_closed d₀) (fun pv hpv s _ => ?_)
  cases s with
  | inl dg =>
    obtain ⟨d, g⟩ := dg
    by_cases h : d = d₀
    · subst h
      refine ⟨hpv.1.1 (Sum.inl g), ?_⟩
      have hle := Finset.single_le_sum (f := block0 d pv) (fun u _ => hpv.1.1 u)
        (Finset.mem_univ (Sum.inl g))
      rw [hpv.1.2] at hle
      exact hle
    · refine ⟨(hpv.2 d h).1 g, ?_⟩
      have hle := Finset.single_le_sum (f := blockD pv d) (fun g' _ => (hpv.2 d h).1 g')
        (Finset.mem_univ g)
      rw [(hpv.2 d h).2] at hle
      exact hle
  | inr j =>
    refine ⟨hpv.1.1 (Sum.inr j), ?_⟩
    have hle := Finset.single_le_sum (f := block0 d₀ pv) (fun u _ => hpv.1.1 u)
      (Finset.mem_univ (Sum.inr j))
    rw [hpv.1.2] at hle
    exact hle

omit [Fintype D] [DecidableEq D] in
theorem PFin_convex (d₀ : D) : Convex ℝ (PFin D G J d₀) := by
  intro a ha b hb α β hα hβ hαβ
  refine ⟨?_, fun d hd => ?_⟩
  · have e : block0 d₀ (α • a + β • b) = α • block0 d₀ a + β • block0 d₀ b := by
      funext u; cases u <;> rfl
    rw [e]
    exact priceSimplex_convex ha.1 hb.1 hα hβ hαβ
  · have e : blockD (α • a + β • b) d = α • blockD a d + β • blockD b d := by
      funext g; rfl
    rw [e]
    exact priceSimplex_convex (ha.2 d hd) (hb.2 d hd) hα hβ hαβ

omit [Fintype D] in
theorem PFin_nonempty [Nonempty G] (d₀ : D) : (PFin D G J d₀).Nonempty := by
  have : Nonempty (G ⊕ J) := ⟨Sum.inl (Classical.arbitrary G)⟩
  obtain ⟨q0, hq0⟩ := priceSimplex_nonempty (S := G ⊕ J)
  obtain ⟨qd, hqd⟩ := priceSimplex_nonempty (S := G)
  let pv0 : ((D × G) ⊕ J) → ℝ := fun s => match s with
    | Sum.inl (d, g) => if d = d₀ then q0 (Sum.inl g) else qd g
    | Sum.inr j => q0 (Sum.inr j)
  refine ⟨pv0, ?_, ?_⟩
  · have e : block0 d₀ pv0 = q0 := by
      funext u; cases u <;> simp [block0, pv0]
    rwa [e]
  · intro d hd
    have e : blockD pv0 d = qd := by
      funext g; simp [blockD, pv0, hd]
    rwa [e]

/-- Continuous retraction onto `PFin D G J d₀`. -/
def retrFin [Nonempty G] (d₀ : D) (pv : ((D × G) ⊕ J) → ℝ) : ((D × G) ⊕ J) → ℝ :=
  let _ : Nonempty (G ⊕ J) := ⟨Sum.inl (Classical.arbitrary G)⟩
  fun s => match s with
    | Sum.inl (d, g) => if d = d₀ then retr (block0 d₀ pv) (Sum.inl g) else retr (blockD pv d) g
    | Sum.inr j => retr (block0 d₀ pv) (Sum.inr j)

omit [Fintype D] in
theorem retrFin_mem [Nonempty G] (d₀ : D) (pv : ((D × G) ⊕ J) → ℝ) :
    retrFin d₀ pv ∈ PFin D G J d₀ := by
  have : Nonempty (G ⊕ J) := ⟨Sum.inl (Classical.arbitrary G)⟩
  refine ⟨?_, fun d hd => ?_⟩
  · have e : block0 d₀ (retrFin d₀ pv) = retr (block0 d₀ pv) := by
      funext u; cases u <;> simp [block0, retrFin]
    rw [e]; exact retr_mem _
  · have e : blockD (retrFin d₀ pv) d = retr (blockD pv d) := by
      funext g; simp [blockD, retrFin, hd]
    rw [e]; exact retr_mem _

omit [Fintype D] in
theorem retrFin_fix [Nonempty G] (d₀ : D) (pv : ((D × G) ⊕ J) → ℝ)
    (hpv : pv ∈ PFin D G J d₀) : retrFin d₀ pv = pv := by
  have : Nonempty (G ⊕ J) := ⟨Sum.inl (Classical.arbitrary G)⟩
  funext s
  cases s with
  | inl dg =>
    obtain ⟨d, g⟩ := dg
    by_cases h : d = d₀
    · subst h
      simp only [retrFin, ite_true]
      rw [retr_fix _ hpv.1]; rfl
    · simp only [retrFin, h, ite_false]
      rw [retr_fix _ (hpv.2 d h)]; rfl
  | inr j =>
    simp only [retrFin]
    rw [retr_fix _ hpv.1]; rfl

omit [Fintype D] in
theorem retrFin_continuous [Nonempty G] (d₀ : D) :
    Continuous (retrFin (D := D) (G := G) (J := J) d₀) := by
  have : Nonempty (G ⊕ J) := ⟨Sum.inl (Classical.arbitrary G)⟩
  refine continuous_pi (fun s => ?_)
  cases s with
  | inl dg =>
    obtain ⟨d, g⟩ := dg
    by_cases h : d = d₀
    · subst h
      have h1 : Continuous (fun a : ((D × G) ⊕ J) → ℝ => retr (block0 d a) (Sum.inl g)) :=
        (continuous_apply (Sum.inl g)).comp
          (retr_continuous.comp (continuous_block0 (G := G) (J := J) d))
      simpa [retrFin] using h1
    · have h1 : Continuous (fun a : ((D × G) ⊕ J) → ℝ => retr (blockD a d) g) :=
        (continuous_apply g).comp
          (retr_continuous.comp (continuous_blockD (D := D) (G := G) (J := J) d))
      simpa [retrFin, h] using h1
  | inr j =>
    have h1 : Continuous (fun a : ((D × G) ⊕ J) → ℝ => retr (block0 d₀ a) (Sum.inr j)) :=
      (continuous_apply (Sum.inr j)).comp
        (retr_continuous.comp (continuous_block0 (G := G) (J := J) d₀))
    simpa [retrFin] using h1

variable [DecidableEq G] [DecidableEq J]

/-- Move all date-`d₀` weight onto good `t`. -/
def bump0G (d₀ : D) (pv : ((D × G) ⊕ J) → ℝ) (t : G) : ((D × G) ⊕ J) → ℝ :=
  fun s => match s with
    | Sum.inl (d, g) => if d = d₀ then (if g = t then 1 else 0) else pv (Sum.inl (d, g))
    | Sum.inr _ => 0

omit [Fintype D] [DecidableEq J] in
theorem bump0G_mem (d₀ : D) (pv : ((D × G) ⊕ J) → ℝ) (hpv : pv ∈ PFin D G J d₀) (t : G) :
    bump0G d₀ pv t ∈ PFin D G J d₀ := by
  refine ⟨⟨fun u => ?_, ?_⟩, fun d hd => ?_⟩
  · cases u with
    | inl g => simp only [block0, bump0G, ite_true]; split_ifs <;> norm_num
    | inr j => simp [block0, bump0G]
  · rw [Fintype.sum_sum_type]
    simp [block0, bump0G]
  · have e : blockD (bump0G d₀ pv t) d = blockD pv d := by
      funext g; simp [blockD, bump0G, hd]
    rw [e]; exact hpv.2 d hd

omit [DecidableEq J] in
theorem bump0G_sum (d₀ : D) (pv z : ((D × G) ⊕ J) → ℝ) (t : G) :
    ∑ s, bump0G d₀ pv t s * z s = ∑ s, pv s * z s + (z (Sum.inl (d₀, t)) - vd0 d₀ pv z) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 : ∑ d, ∑ g, bump0G d₀ pv t (Sum.inl (d, g)) * z (Sum.inl (d, g))
      = ∑ d, ∑ g, pv (Sum.inl (d, g)) * z (Sum.inl (d, g))
        + (z (Sum.inl (d₀, t)) - ∑ g, pv (Sum.inl (d₀, g)) * z (Sum.inl (d₀, g))) := by
    have hr : ∀ d, ∑ g, bump0G d₀ pv t (Sum.inl (d, g)) * z (Sum.inl (d, g))
        = (∑ g, pv (Sum.inl (d, g)) * z (Sum.inl (d, g)))
          + if d = d₀ then z (Sum.inl (d₀, t)) - ∑ g, pv (Sum.inl (d₀, g)) * z (Sum.inl (d₀, g))
            else 0 := by
      intro d
      by_cases hd : d = d₀
      · subst hd; simp [bump0G]
      · simp [bump0G, hd]
    rw [Finset.sum_congr rfl (fun d _ => hr d), Finset.sum_add_distrib]
    simp
  have h2 : ∑ j, bump0G d₀ pv t (Sum.inr j) * z (Sum.inr j) = 0 := by simp [bump0G]
  rw [h1, h2]
  unfold vd0
  ring

/-- Move all date-`d₀` weight onto enterprise `j₀`. -/
def bump0J (d₀ : D) (pv : ((D × G) ⊕ J) → ℝ) (j₀ : J) : ((D × G) ⊕ J) → ℝ :=
  fun s => match s with
    | Sum.inl (d, g) => if d = d₀ then 0 else pv (Sum.inl (d, g))
    | Sum.inr j => if j = j₀ then 1 else 0

omit [Fintype D] [DecidableEq G] in
theorem bump0J_mem (d₀ : D) (pv : ((D × G) ⊕ J) → ℝ) (hpv : pv ∈ PFin D G J d₀) (j₀ : J) :
    bump0J d₀ pv j₀ ∈ PFin D G J d₀ := by
  refine ⟨⟨fun u => ?_, ?_⟩, fun d hd => ?_⟩
  · cases u with
    | inl g => simp [block0, bump0J]
    | inr j => simp only [block0, bump0J]; split_ifs <;> norm_num
  · rw [Fintype.sum_sum_type]
    simp [block0, bump0J]
  · have e : blockD (bump0J d₀ pv j₀) d = blockD pv d := by
      funext g; simp [blockD, bump0J, hd]
    rw [e]; exact hpv.2 d hd

omit [DecidableEq G] in
theorem bump0J_sum (d₀ : D) (pv z : ((D × G) ⊕ J) → ℝ) (j₀ : J) :
    ∑ s, bump0J d₀ pv j₀ s * z s = ∑ s, pv s * z s + (z (Sum.inr j₀) - vd0 d₀ pv z) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 : ∑ d, ∑ g, bump0J d₀ pv j₀ (Sum.inl (d, g)) * z (Sum.inl (d, g))
      = ∑ d, ∑ g, pv (Sum.inl (d, g)) * z (Sum.inl (d, g))
        - ∑ g, pv (Sum.inl (d₀, g)) * z (Sum.inl (d₀, g)) := by
    have hr : ∀ d, ∑ g, bump0J d₀ pv j₀ (Sum.inl (d, g)) * z (Sum.inl (d, g))
        = (∑ g, pv (Sum.inl (d, g)) * z (Sum.inl (d, g)))
          - if d = d₀ then ∑ g, pv (Sum.inl (d₀, g)) * z (Sum.inl (d₀, g)) else 0 := by
      intro d
      by_cases hd : d = d₀
      · subst hd; simp [bump0J]
      · simp [bump0J, hd]
    rw [Finset.sum_congr rfl (fun d _ => hr d), Finset.sum_sub_distrib]
    simp
  have h2 : ∑ j, bump0J d₀ pv j₀ (Sum.inr j) * z (Sum.inr j) = z (Sum.inr j₀) := by
    simp [bump0J]
  rw [h1, h2]
  unfold vd0
  ring

/-- Move date `d ≠ d₀` prices entirely onto good `t`. -/
def bumpD (pv : ((D × G) ⊕ J) → ℝ) (d : D) (t : G) : ((D × G) ⊕ J) → ℝ :=
  fun s => match s with
    | Sum.inl (d', g) => if d' = d then (if g = t then 1 else 0) else pv (Sum.inl (d', g))
    | Sum.inr j => pv (Sum.inr j)

omit [Fintype D] [DecidableEq J] in
theorem bumpD_mem (d₀ : D) (pv : ((D × G) ⊕ J) → ℝ) (hpv : pv ∈ PFin D G J d₀)
    {d : D} (hd : d ≠ d₀) (t : G) : bumpD pv d t ∈ PFin D G J d₀ := by
  refine ⟨?_, fun d' hd' => ?_⟩
  · have e : block0 d₀ (bumpD pv d t) = block0 d₀ pv := by
      funext u
      cases u with
      | inl g => simp [block0, bumpD, hd.symm]
      | inr j => rfl
    rw [e]; exact hpv.1
  · by_cases h : d' = d
    · subst h
      refine ⟨fun g => ?_, ?_⟩
      · simp only [blockD, bumpD, ite_true]; split_ifs <;> norm_num
      · simp [blockD, bumpD]
    · have e : blockD (bumpD pv d t) d' = blockD pv d' := by
        funext g; simp [blockD, bumpD, h]
      rw [e]; exact hpv.2 d' hd'

omit [DecidableEq J] in
theorem bumpD_sum (pv z : ((D × G) ⊕ J) → ℝ) (d : D) (t : G) :
    ∑ s, bumpD pv d t s * z s = ∑ s, pv s * z s + (z (Sum.inl (d, t)) - vdD pv z d) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 : ∑ d', ∑ g, bumpD pv d t (Sum.inl (d', g)) * z (Sum.inl (d', g))
      = ∑ d', ∑ g, pv (Sum.inl (d', g)) * z (Sum.inl (d', g))
        + (z (Sum.inl (d, t)) - ∑ g, pv (Sum.inl (d, g)) * z (Sum.inl (d, g))) := by
    have hr : ∀ d', ∑ g, bumpD pv d t (Sum.inl (d', g)) * z (Sum.inl (d', g))
        = (∑ g, pv (Sum.inl (d', g)) * z (Sum.inl (d', g)))
          + if d' = d then z (Sum.inl (d, t)) - ∑ g, pv (Sum.inl (d, g)) * z (Sum.inl (d, g))
            else 0 := by
      intro d'
      by_cases h : d' = d
      · subst h; simp [bumpD]
      · simp [bumpD, h]
    rw [Finset.sum_congr rfl (fun d' _ => hr d'), Finset.sum_add_distrib]
    simp
  have h2 : ∑ j, bumpD pv d t (Sum.inr j) * z (Sum.inr j)
      = ∑ j, pv (Sum.inr j) * z (Sum.inr j) := rfl
  rw [h1, h2]
  unfold vdD
  ring

end PriceSpace

/-! ### The integrated ownership-based financial economy -/

/-- A fund's unit choice: enterprise ownership portfolio `α`, physical reserve schedule `r`,
and evidence test strictness `σ`. -/
abbrev FundPlan (J D G : Type*) := (J → ℝ) × (D → G → ℝ) × ℝ

/-- Joint allocation of all households, enterprises and funds. -/
abbrev Alloc (I J F D G : Type*) :=
  (I → D × G → ℝ) × (I → F → ℝ) × (J → D × G → ℝ) × (F → FundPlan J D G)

/-- An integrated ownership-based financial economy with households `I`, enterprises `J`,
ownership-and-protection funds `F`, dates/date-events `D`, and goods `G`. -/
structure OwnershipEconomy (I J F D G : Type*) [Fintype I] [Fintype J] [Fintype F]
    [Fintype D] [Fintype G] [DecidableEq D] where
  /-- Formation / funding date. -/
  d₀ : D
  /-- Household utility over dated consumption bundles. -/
  U : I → (D × G → ℝ) → ℝ
  U_cont : ∀ i, Continuous (U i)
  U_qc : ∀ i, QuasiconcaveOn ℝ Set.univ (U i)
  /-- Household physical endowments. -/
  ω : I → D × G → ℝ
  ω_pos : ∀ i s, 0 < ω i s
  /-- Initial founding ownership of enterprises at date `d₀`. -/
  θ₀ : I → J → ℝ
  θ₀_pos : ∀ i j, 0 < θ₀ i j
  θ₀_sum : ∀ j, ∑ i, θ₀ i j = 1
  /-- Enterprise production sets. -/
  Y : J → Set (D × G → ℝ)
  Y_compact : ∀ j, IsCompact (Y j)
  Y_convex : ∀ j, Convex ℝ (Y j)
  Y_zero : ∀ j, (0 : D × G → ℝ) ∈ Y j
  /-- Bound on enterprise date-`d₀` capital calls, funded by initial owners' endowments. -/
  c₀ : J → G → ℝ
  Y_call₀ : ∀ j, ∀ y ∈ Y j, ∀ g, -c₀ j g ≤ y (d₀, g)
  funded₀ : ∀ i g, ∑ j, θ₀ i j * c₀ j g < ω i (d₀, g)
  /-- Operating-date shutdown / non-negativity: unprofitable date-`d` operations can be shut down. -/
  Y_op : ∀ j, ∀ y ∈ Y j, ∀ d, d ≠ d₀ →
    ∃ y' ∈ Y j, (∀ d', d' ≠ d → block y' d' = block y d') ∧ (∀ g, 0 ≤ y' (d, g))
  /-- Unit asset scale of each fund. -/
  K : F → ℝ
  K_pos : ∀ f, 0 < K f
  /-- Evidence false-claim acceptance curve `αe f σ` and honest-claim rejection curve `βe f σ`. -/
  αe : F → ℝ → ℝ
  βe : F → ℝ → ℝ
  αe_cont : ∀ f, Continuous (αe f)
  βe_cont : ∀ f, Continuous (βe f)
  αe_cvx : ∀ f, ConvexOn ℝ (Set.Icc 0 1) (αe f)
  βe_cvx : ∀ f, ConvexOn ℝ (Set.Icc 0 1) (βe f)
  αe_bounds : ∀ f, ∀ σ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ αe f σ ∧ αe f σ ≤ 1
  βe_bounds : ∀ f, ∀ σ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ βe f σ ∧ βe f σ ≤ 1
  /-- Real honest claim, false claim, and claimant stake baskets per unit of fund `f`. -/
  Lhon : F → D → G → ℝ
  Lfal : F → D → G → ℝ
  Kstk : F → D → G → ℝ
  Lhon_nonneg : ∀ f d g, 0 ≤ Lhon f d g
  Lfal_nonneg : ∀ f d g, 0 ≤ Lfal f d g
  Kstk_nonneg : ∀ f d g, 0 ≤ Kstk f d g
  /-- The strictest test `σ = 1` strictly deters false claims in every good at every later date. -/
  ic_strict : ∀ f d, d ≠ d₀ → ∀ g, αe f 1 * (Lfal f d g + Kstk f d g) < Kstk f d g
  /-- Each fund's unit scale strictly exceeds its worst-case claim baskets across later dates. -/
  cap_covers : ∀ f,
    ∑ d ∈ Finset.univ.filter (· ≠ d₀), ∑ g, (Lhon f d g + Lfal f d g) < K f
  /-- Claim incidence across households at each date. -/
  γ : I → F → D → ℝ
  γ_nonneg : ∀ i f d, 0 ≤ γ i f d
  γ_sum : ∀ f d, ∑ i, γ i f d = 1
  /-- Auxiliary bounds used in the bounded fixed-point step, removed in the main theorem. -/
  M : ℝ
  M_nonneg : 0 ≤ M
  Mh : ℝ
  Mh_nonneg : 0 ≤ Mh

namespace OwnershipEconomy

variable {I J F D G : Type*} [Fintype I] [Fintype J] [Fintype F] [Fintype D] [Fintype G]
  [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G]
  [DecidableEq D] [DecidableEq G] [DecidableEq J]
  (E : OwnershipEconomy I J F D G)

/-- Dates strictly after the formation date `d₀`. -/
def laterDates : Finset D := Finset.univ.filter (· ≠ E.d₀)

omit [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq G] [DecidableEq J] in
theorem mem_laterDates {d : D} : d ∈ E.laterDates ↔ d ≠ E.d₀ := by
  simp [laterDates]

omit [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq G] [DecidableEq J] in
theorem c₀_nonneg (j : J) (g : G) : 0 ≤ E.c₀ j g := by
  have h := E.Y_call₀ j 0 (E.Y_zero j) g
  simp only [Pi.zero_apply, neg_nonpos] at h
  exact h

omit [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq G] [DecidableEq J] in
/-- At any value-maximising enterprise plan, operating-date value is non-negative. -/
theorem op_val_nonneg {pv : ((D × G) ⊕ J) → ℝ} (hpv : pv ∈ PFin D G J E.d₀)
    {j : J} {y : D × G → ℝ} (hy : y ∈ E.Y j)
    (hopt : ∀ y' ∈ E.Y j, val (pg pv) y' ≤ val (pg pv) y) {d : D} (hd : d ≠ E.d₀) :
    0 ≤ vd (pg pv) d y := by
  obtain ⟨y', hy', heq, hpos⟩ := E.Y_op j y hy d hd
  have hle := hopt y' hy'
  rw [← sum_vd, ← sum_vd] at hle
  have hdiff : (∑ d', vd (pg pv) d' y) - (∑ d', vd (pg pv) d' y')
      = vd (pg pv) d y - vd (pg pv) d y' := by
    rw [← Finset.sum_sub_distrib]
    have ht : ∀ d', vd (pg pv) d' y - vd (pg pv) d' y'
        = if d' = d then vd (pg pv) d y - vd (pg pv) d y' else 0 := by
      intro d'
      by_cases h : d' = d
      · subst h; simp
      · simp only [h, ite_false, vd_eq_val]
        rw [heq d' h, sub_self]
    rw [Finset.sum_congr rfl (fun d' _ => ht d')]
    simp
  have hy'0 : 0 ≤ vd (pg pv) d y' :=
    Finset.sum_nonneg (fun g _ => mul_nonneg ((hpv.2 d hd).1 g) (hpos g))
  linarith

/-- Clamped date-`d₀` enterprise net output. -/
def cl₀ (j : J) (y : D × G → ℝ) : G → ℝ := fun g => max (y (E.d₀, g)) (-E.c₀ j g)

omit [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq G] [DecidableEq J] in
theorem cl₀_eq (j : J) (y : D × G → ℝ) (hy : y ∈ E.Y j) :
    E.cl₀ j y = block y E.d₀ :=
  funext (fun g => max_eq_left (E.Y_call₀ j y hy g))

/-- Clamped value in `[0, 1]`. -/
def clamp01 (t : ℝ) : ℝ := min (max t 0) 1

theorem clamp01_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp01 t = t := by
  unfold clamp01; rw [max_eq_left h0, min_eq_left h1]

theorem clamp01_bounds (t : ℝ) : 0 ≤ clamp01 t ∧ clamp01 t ≤ 1 := by
  unfold clamp01
  exact ⟨le_min (le_max_right t 0) zero_le_one, min_le_right _ _⟩

theorem clamp01_continuous : Continuous clamp01 :=
  (continuous_id.max continuous_const).min continuous_const

/-- Unit acquisition + reserve cost (NAV) of fund `f` at date `d₀`. -/
def qFund (pv : ((D × G) ⊕ J) → ℝ) (u : FundPlan J D G) : ℝ :=
  (∑ j, ve (retrFin E.d₀ pv) j * max (u.1 j) 0) +
    ∑ d ∈ E.laterDates, val (blockD (retrFin E.d₀ pv) E.d₀) (fun g => max (u.2.1 d g) 0)

/-- Evidence-certified honest claim payout per unit of fund `f` at date `d`. -/
def honPay (f : F) (pv : ((D × G) ⊕ J) → ℝ) (σ : ℝ) (d : D) : ℝ :=
  (1 - clamp01 (E.βe f σ)) * val (blockD (retrFin E.d₀ pv) d) (E.Lhon f d)

/-- False-claim leakage per unit of fund `f` at date `d`. -/
def falseLeak (f : F) (pv : ((D × G) ⊕ J) → ℝ) (σ : ℝ) (d : D) : ℝ :=
  clamp01 (E.αe f σ) * val (blockD (retrFin E.d₀ pv) d) (E.Lfal f d)

/-- Unused reserve surplus returned to fund `f` owners at date `d`. -/
def resSurplus (f : F) (pv : ((D × G) ⊕ J) → ℝ) (u : FundPlan J D G) (d : D) : ℝ :=
  max (val (blockD (retrFin E.d₀ pv) d) (u.2.1 d) - E.honPay f pv u.2.2 d - E.falseLeak f pv u.2.2 d) 0

/-- Net owner dividend per unit of fund `f` at date `d` (enterprise dividends plus unused reserve). -/
def fundDiv (f : F) (pv : ((D × G) ⊕ J) → ℝ) (y : J → D × G → ℝ)
    (u : FundPlan J D G) (d : D) : ℝ :=
  (∑ j, max (u.1 j) 0 * max (vd (pg (retrFin E.d₀ pv)) d (y j)) 0) + E.resSurplus f pv u d

/-- Aggregate fund subscriptions `H f = ∑ i, max (h i f) 0`. -/
def fundScale (h : I → F → ℝ) (f : F) : ℝ := ∑ i, max (h i f) 0

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem honPay_nonneg (f : F) (pv : ((D × G) ⊕ J) → ℝ) (σ : ℝ) {d : D} (hd : d ≠ E.d₀) :
    0 ≤ E.honPay f pv σ d := by
  unfold honPay
  have hb := (clamp01_bounds (E.βe f σ)).2
  have hp := ((retrFin_mem E.d₀ pv).2 d hd).1
  exact mul_nonneg (by linarith) (Finset.sum_nonneg (fun g _ => mul_nonneg (hp g) (E.Lhon_nonneg f d g)))

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem falseLeak_nonneg (f : F) (pv : ((D × G) ⊕ J) → ℝ) (σ : ℝ) {d : D} (hd : d ≠ E.d₀) :
    0 ≤ E.falseLeak f pv σ d := by
  unfold falseLeak
  have hb := (clamp01_bounds (E.αe f σ)).1
  have hp := ((retrFin_mem E.d₀ pv).2 d hd).1
  exact mul_nonneg hb (Finset.sum_nonneg (fun g _ => mul_nonneg (hp g) (E.Lfal_nonneg f d g)))

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem fundDiv_nonneg (f : F) (pv : ((D × G) ⊕ J) → ℝ) (y : J → D × G → ℝ)
    (u : FundPlan J D G) (d : D) : 0 ≤ E.fundDiv f pv y u d := by
  unfold fundDiv resSurplus
  exact add_nonneg
    (Finset.sum_nonneg (fun j _ => mul_nonneg (le_max_right _ _) (le_max_right _ _)))
    (le_max_right _ _)

/-- Household `i` base wealth at date `d₀` (endowment plus founding enterprise equity and calls). -/
def W0 (i : I) (pv : ((D × G) ⊕ J) → ℝ) (y : J → D × G → ℝ) : ℝ :=
  val (blockD (retrFin E.d₀ pv) E.d₀) (block (E.ω i) E.d₀) +
    ∑ j, E.θ₀ i j * (ve (retrFin E.d₀ pv) j + val (blockD (retrFin E.d₀ pv) E.d₀) (E.cl₀ j (y j)))

/-- Household `i` base wealth at date `d ≠ d₀` (endowment plus evidence-certified claim payouts). -/
def Wd (i : I) (pv : ((D × G) ⊕ J) → ℝ) (h : I → F → ℝ) (u : F → FundPlan J D G) (d : D) : ℝ :=
  val (blockD (retrFin E.d₀ pv) d) (block (E.ω i) d) +
    ∑ f, fundScale h f * E.γ i f d * E.honPay f pv (u f).2.2 d

/-- Household `i` base wealth at arbitrary date `d`. -/
def Wbase (i : I) (pv : ((D × G) ⊕ J) → ℝ) (h : I → F → ℝ) (y : J → D × G → ℝ)
    (u : F → FundPlan J D G) (d : D) : ℝ :=
  if d = E.d₀ then E.W0 i pv y else E.Wd i pv h u d

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
/-- **Date-`d₀` solvency:** funded calls and positive founding shares keep base wealth positive
everywhere on the joint price simplex. -/
theorem W0_pos (i : I) (pv : ((D × G) ⊕ J) → ℝ) (y : J → D × G → ℝ) :
    0 < E.W0 i pv y := by
  unfold W0
  set pvb := retrFin E.d₀ pv
  have hpvb : pvb ∈ PFin D G J E.d₀ := retrFin_mem E.d₀ pv
  have hg0 : ∀ g, 0 ≤ pvb (Sum.inl (E.d₀, g)) := fun g => hpvb.1.1 (Sum.inl g)
  have hcl : ∀ j, -(∑ g, pvb (Sum.inl (E.d₀, g)) * E.c₀ j g)
      ≤ val (blockD pvb E.d₀) (E.cl₀ j (y j)) := by
    intro j
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun g _ => by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hg0 g))
  have hsum : ∑ j, E.θ₀ i j * (ve pvb j - ∑ g, pvb (Sum.inl (E.d₀, g)) * E.c₀ j g)
      ≤ ∑ j, E.θ₀ i j * (ve pvb j + val (blockD pvb E.d₀) (E.cl₀ j (y j))) :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (by linarith [hcl j]) (E.θ₀_pos i j).le)
  let w : G ⊕ J → ℝ := fun s => match s with
    | Sum.inl g => E.ω i (E.d₀, g) - ∑ j, E.θ₀ i j * E.c₀ j g
    | Sum.inr j => E.θ₀ i j
  have hw : ∀ s, 0 < w s := fun s => by
    cases s with
    | inl g => exact sub_pos.2 (E.funded₀ i g)
    | inr j => exact E.θ₀_pos i j
  have hpos : 0 < val (block0 E.d₀ pvb) w := val_pos (block0 E.d₀ pvb) hpvb.1 w hw
  have hrew : val (block0 E.d₀ pvb) w
      = val (blockD pvb E.d₀) (block (E.ω i) E.d₀) +
        ∑ j, E.θ₀ i j * (ve pvb j - ∑ g, pvb (Sum.inl (E.d₀, g)) * E.c₀ j g) := by
    unfold val
    rw [Fintype.sum_sum_type]
    simp only [block0, blockD, block, ve, w, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have e : ∑ g, ∑ j, pvb (Sum.inl (E.d₀, g)) * (E.θ₀ i j * E.c₀ j g)
        = ∑ j, ∑ g, E.θ₀ i j * (pvb (Sum.inl (E.d₀, g)) * E.c₀ j g) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun g _ => by ring))
    have e2 : ∑ j, pvb (Sum.inr j) * E.θ₀ i j = ∑ j, E.θ₀ i j * pvb (Sum.inr j) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [e, e2]
    ring
  linarith

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
/-- **Later-date solvency:** positive endowments and non-negative certified claims keep base wealth
strictly positive at every `d ≠ d₀`. -/
theorem Wd_pos (i : I) (pv : ((D × G) ⊕ J) → ℝ) (h : I → F → ℝ)
    (u : F → FundPlan J D G) {d : D} (hd : d ≠ E.d₀) :
    0 < E.Wd i pv h u d := by
  unfold Wd
  have h1 : 0 < val (blockD (retrFin E.d₀ pv) d) (block (E.ω i) d) :=
    val_pos _ ((retrFin_mem E.d₀ pv).2 d hd) _ (fun g => E.ω_pos i (d, g))
  have h2 : 0 ≤ ∑ f, fundScale h f * E.γ i f d * E.honPay f pv (u f).2.2 d :=
    Finset.sum_nonneg (fun f _ => mul_nonneg
      (mul_nonneg (Finset.sum_nonneg (fun k _ => le_max_right _ _)) (E.γ_nonneg i f d))
      (E.honPay_nonneg f pv (u f).2.2 hd))
  linarith

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem Wbase_pos (i : I) (pv : ((D × G) ⊕ J) → ℝ) (h : I → F → ℝ) (y : J → D × G → ℝ)
    (u : F → FundPlan J D G) (d : D) : 0 < E.Wbase i pv h y u d := by
  unfold Wbase
  split_ifs with hd
  · exact E.W0_pos i pv y
  · exact E.Wd_pos i pv h u hd

/-- Excess demand vector across all dated goods `(d, g)` and all enterprise ownership shares `j`. -/
def net (a : Alloc I J F D G) : ((D × G) ⊕ J) → ℝ :=
  fun s => match s with
    | Sum.inl (d, g) =>
      if d = E.d₀ then
        (∑ i, a.1 i (E.d₀, g))
          + (∑ f, (∑ i, a.2.1 i f) * ∑ d' ∈ E.laterDates, (a.2.2.2 f).2.1 d' g)
          - (∑ i, E.ω i (E.d₀, g)) - ∑ j, a.2.2.1 j (E.d₀, g)
      else
        (∑ i, a.1 i (d, g))
          - (∑ i, E.ω i (d, g)) - (∑ j, a.2.2.1 j (d, g))
          - ∑ f, (∑ i, a.2.1 i f) * (a.2.2.2 f).2.1 d g
    | Sum.inr j => (∑ f, (∑ i, a.2.1 i f) * (a.2.2.2 f).1 j) - 1

omit [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq G] [DecidableEq J] in
theorem net_continuous : Continuous E.net := by
  refine continuous_pi (fun s => ?_)
  cases s with
  | inl dg =>
    obtain ⟨d, g⟩ := dg
    by_cases hd : d = E.d₀
    · subst hd
      simp only [net, ite_true]
      have hx : Continuous (fun a : Alloc I J F D G => ∑ i, a.1 i (E.d₀, g)) :=
        continuous_finsetSum _ (fun i _ => (continuous_apply (E.d₀, g)).comp
          ((continuous_apply i).comp continuous_fst))
      have hr : Continuous (fun a : Alloc I J F D G =>
          ∑ f, (∑ i, a.2.1 i f) * ∑ d' ∈ E.laterDates, (a.2.2.2 f).2.1 d' g) :=
        continuous_finsetSum _ (fun f _ =>
          (continuous_finsetSum _ (fun i _ => (continuous_apply f).comp
            ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))).mul
          (continuous_finsetSum _ (fun d' _ => (continuous_apply g).comp
            ((continuous_apply d').comp (continuous_fst.comp (continuous_snd.comp
              ((continuous_apply f).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))))))
      have hy : Continuous (fun a : Alloc I J F D G => ∑ j, a.2.2.1 j (E.d₀, g)) :=
        continuous_finsetSum _ (fun j _ => (continuous_apply (E.d₀, g)).comp
          ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))
      exact ((hx.add hr).sub continuous_const).sub hy
    · simp only [net, hd, ite_false]
      have hx : Continuous (fun a : Alloc I J F D G => ∑ i, a.1 i (d, g)) :=
        continuous_finsetSum _ (fun i _ => (continuous_apply (d, g)).comp
          ((continuous_apply i).comp continuous_fst))
      have hy : Continuous (fun a : Alloc I J F D G => ∑ j, a.2.2.1 j (d, g)) :=
        continuous_finsetSum _ (fun j _ => (continuous_apply (d, g)).comp
          ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))
      have hr : Continuous (fun a : Alloc I J F D G =>
          ∑ f, (∑ i, a.2.1 i f) * (a.2.2.2 f).2.1 d g) :=
        continuous_finsetSum _ (fun f _ =>
          (continuous_finsetSum _ (fun i _ => (continuous_apply f).comp
            ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))).mul
          ((continuous_apply g).comp ((continuous_apply d).comp (continuous_fst.comp
            (continuous_snd.comp ((continuous_apply f).comp
              (continuous_snd.comp (continuous_snd.comp continuous_snd))))))))
      exact ((hx.sub continuous_const).sub hy).sub hr
  | inr j =>
    simp only [net]
    have ha : Continuous (fun a : Alloc I J F D G =>
        ∑ f, (∑ i, a.2.1 i f) * (a.2.2.2 f).1 j) :=
      continuous_finsetSum _ (fun f _ =>
        (continuous_finsetSum _ (fun i _ => (continuous_apply f).comp
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))).mul
        ((continuous_apply j).comp (continuous_fst.comp ((continuous_apply f).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
    exact ha.sub continuous_const

/-! ### Continuity helpers for fund and household wealth terms -/

section Continuity
variable {T : Type*} [TopologicalSpace T]

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem continuous_qFund (f : T → ((D × G) ⊕ J) → ℝ) (hf : Continuous f)
    (gu : T → FundPlan J D G) (hgu : Continuous gu) :
    Continuous (fun t => E.qFund (f t) (gu t)) := by
  have hr : Continuous (fun t => retrFin E.d₀ (f t)) := (retrFin_continuous E.d₀).comp hf
  have h1 : Continuous (fun t => ∑ j, ve (retrFin E.d₀ (f t)) j * max ((gu t).1 j) 0) :=
    continuous_finsetSum _ (fun j _ =>
      ((continuous_apply j).comp (continuous_ve.comp hr)).mul
        (((continuous_apply j).comp (continuous_fst.comp hgu)).max continuous_const))
  have h2 : Continuous (fun t =>
      ∑ d ∈ E.laterDates, val (blockD (retrFin E.d₀ (f t)) E.d₀) (fun g => max ((gu t).2.1 d g) 0)) :=
    continuous_finsetSum _ (fun d _ =>
      val_continuous_pair.comp (((continuous_blockD E.d₀).comp hr).prodMk
        (continuous_pi (fun g =>
          ((continuous_apply g).comp ((continuous_apply d).comp
            (continuous_fst.comp (continuous_snd.comp hgu)))).max continuous_const))))
  exact h1.add h2

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem continuous_honPay (f : F) (fpv : T → ((D × G) ⊕ J) → ℝ) (hfpv : Continuous fpv)
    (fσ : T → ℝ) (hfσ : Continuous fσ) (d : D) :
    Continuous (fun t => E.honPay f (fpv t) (fσ t) d) := by
  unfold honPay
  have h1 : Continuous (fun t => 1 - clamp01 (E.βe f (fσ t))) :=
    continuous_const.sub (clamp01_continuous.comp ((E.βe_cont f).comp hfσ))
  have h2 : Continuous (fun t => val (blockD (retrFin E.d₀ (fpv t)) d) (E.Lhon f d)) :=
    (val_continuous _).comp ((continuous_blockD d).comp ((retrFin_continuous E.d₀).comp hfpv))
  exact h1.mul h2

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem continuous_falseLeak (f : F) (fpv : T → ((D × G) ⊕ J) → ℝ) (hfpv : Continuous fpv)
    (fσ : T → ℝ) (hfσ : Continuous fσ) (d : D) :
    Continuous (fun t => E.falseLeak f (fpv t) (fσ t) d) := by
  unfold falseLeak
  have h1 : Continuous (fun t => clamp01 (E.αe f (fσ t))) :=
    clamp01_continuous.comp ((E.αe_cont f).comp hfσ)
  have h2 : Continuous (fun t => val (blockD (retrFin E.d₀ (fpv t)) d) (E.Lfal f d)) :=
    (val_continuous _).comp ((continuous_blockD d).comp ((retrFin_continuous E.d₀).comp hfpv))
  exact h1.mul h2

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem continuous_fundDiv (f : F) (fpv : T → ((D × G) ⊕ J) → ℝ) (hfpv : Continuous fpv)
    (fy : T → J → D × G → ℝ) (hfy : Continuous fy)
    (fu : T → FundPlan J D G) (hfu : Continuous fu) (d : D) :
    Continuous (fun t => E.fundDiv f (fpv t) (fy t) (fu t) d) := by
  unfold fundDiv resSurplus
  have hr : Continuous (fun t => retrFin E.d₀ (fpv t)) := (retrFin_continuous E.d₀).comp hfpv
  have h1 : Continuous (fun t =>
      ∑ j, max ((fu t).1 j) 0 * max (vd (pg (retrFin E.d₀ (fpv t))) d (fy t j)) 0) :=
    continuous_finsetSum _ (fun j _ =>
      (((continuous_apply j).comp (continuous_fst.comp hfu)).max continuous_const).mul
        (((vd_continuous d).comp ((continuous_pg.comp hr).prodMk
          ((continuous_apply j).comp hfy))).max continuous_const))
  have h2 : Continuous (fun t =>
      val (blockD (retrFin E.d₀ (fpv t)) d) ((fu t).2.1 d)) :=
    val_continuous_pair.comp (((continuous_blockD d).comp hr).prodMk
      ((continuous_apply d).comp (continuous_fst.comp (continuous_snd.comp hfu))))
  have hσ : Continuous (fun t => (fu t).2.2) := continuous_snd.comp (continuous_snd.comp hfu)
  exact h1.add (((h2.sub (E.continuous_honPay f fpv hfpv _ hσ d)).sub
    (E.continuous_falseLeak f fpv hfpv _ hσ d)).max continuous_const)

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem continuous_W0 (i : I) (fpv : T → ((D × G) ⊕ J) → ℝ) (hfpv : Continuous fpv)
    (fy : T → J → D × G → ℝ) (hfy : Continuous fy) :
    Continuous (fun t => E.W0 i (fpv t) (fy t)) := by
  unfold W0
  have hr : Continuous (fun t => retrFin E.d₀ (fpv t)) := (retrFin_continuous E.d₀).comp hfpv
  have h1 : Continuous (fun t => val (blockD (retrFin E.d₀ (fpv t)) E.d₀) (block (E.ω i) E.d₀)) :=
    (val_continuous _).comp ((continuous_blockD E.d₀).comp hr)
  have h2 : Continuous (fun t =>
      ∑ j, E.θ₀ i j * (ve (retrFin E.d₀ (fpv t)) j +
        val (blockD (retrFin E.d₀ (fpv t)) E.d₀) (E.cl₀ j (fy t j)))) :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul
      (((continuous_apply j).comp (continuous_ve.comp hr)).add
        (val_continuous_pair.comp (((continuous_blockD E.d₀).comp hr).prodMk
          (continuous_pi (fun g =>
            ((continuous_apply (E.d₀, g)).comp ((continuous_apply j).comp hfy)).max
              continuous_const))))))
  exact h1.add h2

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem continuous_Wd (i : I) (fpv : T → ((D × G) ⊕ J) → ℝ) (hfpv : Continuous fpv)
    (fh : T → I → F → ℝ) (hfh : Continuous fh)
    (fu : T → F → FundPlan J D G) (hfu : Continuous fu) (d : D) :
    Continuous (fun t => E.Wd i (fpv t) (fh t) (fu t) d) := by
  unfold Wd fundScale
  have hr : Continuous (fun t => retrFin E.d₀ (fpv t)) := (retrFin_continuous E.d₀).comp hfpv
  have h1 : Continuous (fun t => val (blockD (retrFin E.d₀ (fpv t)) d) (block (E.ω i) d)) :=
    (val_continuous _).comp ((continuous_blockD d).comp hr)
  have h2 : Continuous (fun t =>
      ∑ f, (∑ k, max (fh t k f) 0) * E.γ i f d * E.honPay f (fpv t) (fu t f).2.2 d) :=
    continuous_finsetSum _ (fun f _ =>
      ((continuous_finsetSum _ (fun k _ =>
        ((continuous_apply f).comp ((continuous_apply k).comp hfh)).max continuous_const)).mul
        continuous_const).mul
      (E.continuous_honPay f fpv hfpv (fun t => (fu t f).2.2)
        (continuous_snd.comp (continuous_snd.comp ((continuous_apply f).comp hfu))) d))
  exact h1.add h2

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem continuous_Wbase (i : I) (fpv : T → ((D × G) ⊕ J) → ℝ) (hfpv : Continuous fpv)
    (fh : T → I → F → ℝ) (hfh : Continuous fh)
    (fy : T → J → D × G → ℝ) (hfy : Continuous fy)
    (fu : T → F → FundPlan J D G) (hfu : Continuous fu) (d : D) :
    Continuous (fun t => E.Wbase i (fpv t) (fh t) (fy t) (fu t) d) := by
  unfold Wbase
  by_cases hd : d = E.d₀
  · simp only [hd, ite_true]
    exact E.continuous_W0 i fpv hfpv fy hfy
  · simp only [hd, ite_false]
    exact E.continuous_Wd i fpv hfpv fh hfh fu hfu d

end Continuity

/-! ### Fund optimisation: enterprise acquisition, physical reserve and evidence test -/

/-- Compact box containing every feasible plan of fund `f`. -/
def fundBox (f : F) : Set (FundPlan J D G) :=
  {u | (∀ j, 0 ≤ u.1 j ∧ u.1 j ≤ E.K f) ∧
       (∀ d g, 0 ≤ u.2.1 d g ∧ u.2.1 d g ≤ E.K f) ∧
       (0 ≤ u.2.2 ∧ u.2.2 ≤ 1)}

omit [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq G] [DecidableEq J] in
theorem fundBox_compact (f : F) : IsCompact (E.fundBox f) := by
  have h1 : IsCompact (Set.pi Set.univ (fun _ : J => Set.Icc (0 : ℝ) (E.K f))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have h2 : IsCompact (Set.pi Set.univ (fun _ : D =>
      Set.pi Set.univ (fun _ : G => Set.Icc (0 : ℝ) (E.K f)))) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  have h3 : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have heq : E.fundBox f =
      (Set.pi Set.univ (fun _ : J => Set.Icc (0 : ℝ) (E.K f))) ×ˢ
      ((Set.pi Set.univ (fun _ : D =>
          Set.pi Set.univ (fun _ : G => Set.Icc (0 : ℝ) (E.K f)))) ×ˢ
        Set.Icc (0 : ℝ) 1) := by
    ext u
    simp only [fundBox, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc]
  rw [heq]
  exact h1.prod (h2.prod h3)

omit [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq G] [DecidableEq J] in
theorem fundBox_convex (f : F) : Convex ℝ (E.fundBox f) := by
  intro a ha b hb α β hα hβ hαβ
  have hK : α * E.K f + β * E.K f = E.K f := by rw [← add_mul, hαβ, one_mul]
  refine ⟨fun j => ⟨?_, ?_⟩, fun d g => ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(ha.1 j).1, (hb.1 j).1]
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(ha.1 j).2, (hb.1 j).2]
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    nlinarith [(ha.2.1 d g).1, (hb.2.1 d g).1]
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    nlinarith [(ha.2.1 d g).2, (hb.2.1 d g).2]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith [ha.2.2.1, hb.2.2.1]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith [ha.2.2.2, hb.2.2.2]

/-- IC residual for fund `f` at date `d` (non-positive iff false claims do not pay). -/
def icRes (f : F) (pv : ((D × G) ⊕ J) → ℝ) (d : D) (σ : ℝ) : ℝ :=
  E.αe f σ * (val (blockD (retrFin E.d₀ pv) d) (E.Lfal f d) +
    val (blockD (retrFin E.d₀ pv) d) (E.Kstk f d))
  - val (blockD (retrFin E.d₀ pv) d) (E.Kstk f d)

/-- Reserve-protection residual for fund `f` at date `d` (non-positive iff the reserve covers
all honest claims and false-claim leakage at equilibrium prices). -/
def resRes (f : F) (pv : ((D × G) ⊕ J) → ℝ) (d : D) (u : FundPlan J D G) : ℝ :=
  val (blockD (retrFin E.d₀ pv) d) (E.Lhon f d)
    + E.αe f u.2.2 * val (blockD (retrFin E.d₀ pv) d) (E.Lfal f d)
    - val (blockD (retrFin E.d₀ pv) d) (u.2.1 d)

/-- Feasible plans of fund `f` at prices `pv`: unit scale `K f`, incentive-compatible evidence,
and reserve protection of claims at every later date. -/
def fundFeas (f : F) (pv : ((D × G) ⊕ J) → ℝ) : Set (FundPlan J D G) :=
  {u | (∀ j, 0 ≤ u.1 j) ∧ (∀ d g, 0 ≤ u.2.1 d g) ∧ (∀ g, u.2.1 E.d₀ g = 0) ∧
       u.2.2 ∈ Set.Icc (0 : ℝ) 1 ∧
       (∑ j, u.1 j) + (∑ d ∈ E.laterDates, ∑ g, u.2.1 d g) = E.K f ∧
       (∀ d ∈ E.laterDates, E.icRes f pv d u.2.2 ≤ 0) ∧
       (∀ d ∈ E.laterDates, E.resRes f pv d u ≤ 0)}

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem fundFeas_sub_box (f : F) (pv : ((D × G) ⊕ J) → ℝ) :
    E.fundFeas f pv ⊆ E.fundBox f := by
  intro u hu
  have hα0 : ∀ j, 0 ≤ u.1 j := hu.1
  have hr0 : ∀ d g, 0 ≤ u.2.1 d g := hu.2.1
  have hsum := hu.2.2.2.2.1
  have hrSum0 : 0 ≤ ∑ d ∈ E.laterDates, ∑ g, u.2.1 d g :=
    Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun g _ => hr0 d g))
  have hαSum0 : 0 ≤ ∑ j, u.1 j := Finset.sum_nonneg (fun j _ => hα0 j)
  refine ⟨fun j => ⟨hα0 j, ?_⟩, fun d g => ⟨hr0 d g, ?_⟩, hu.2.2.2.1⟩
  · have hle := Finset.single_le_sum (f := u.1) (fun j' _ => hα0 j') (Finset.mem_univ j)
    linarith
  · by_cases hd : d = E.d₀
    · subst hd; rw [hu.2.2.1 g]; exact (E.K_pos f).le
    · have hmem : d ∈ E.laterDates := E.mem_laterDates.2 hd
      have h1 : u.2.1 d g ≤ ∑ g', u.2.1 d g' :=
        Finset.single_le_sum (f := u.2.1 d) (fun g' _ => hr0 d g') (Finset.mem_univ g)
      have h2 : ∑ g', u.2.1 d g' ≤ ∑ d' ∈ E.laterDates, ∑ g', u.2.1 d' g' :=
        Finset.single_le_sum (f := fun d' => ∑ g', u.2.1 d' g')
          (fun d' _ => Finset.sum_nonneg (fun g' _ => hr0 d' g')) hmem
      linarith

/-- Strict Slater point for fund `f`: `σ = 1`, reserve strictly exceeding worst-case claims,
and the remaining unit scale placed uniformly in enterprise shares. -/
def slaterGap (f : F) : ℝ :=
  (E.K f - ∑ d ∈ E.laterDates, ∑ g, (E.Lhon f d g + E.Lfal f d g)) /
    (2 * ((E.laterDates.card : ℝ) * (Fintype.card G : ℝ) + 1))

omit [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq G] [DecidableEq J] in
theorem slaterGap_pos (f : F) : 0 < E.slaterGap f := by
  unfold slaterGap
  have hnum : 0 < E.K f - ∑ d ∈ E.laterDates, ∑ g, (E.Lhon f d g + E.Lfal f d g) :=
    sub_pos.2 (E.cap_covers f)
  have hden : 0 < 2 * ((E.laterDates.card : ℝ) * (Fintype.card G : ℝ) + 1) := by positivity
  exact div_pos hnum hden

def fundSlater (f : F) : FundPlan J D G :=
  let r : D → G → ℝ := fun d g =>
    if d = E.d₀ then 0 else E.Lhon f d g + E.Lfal f d g + E.slaterGap f
  let rem : ℝ := E.K f - ∑ d ∈ E.laterDates, ∑ g, r d g
  (fun _ => rem / (Fintype.card J : ℝ), r, 1)

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem fundSlater_rem_pos (f : F) :
    0 < E.K f - ∑ d ∈ E.laterDates, ∑ g, (E.fundSlater f).2.1 d g := by
  have hr : ∑ d ∈ E.laterDates, ∑ g, (E.fundSlater f).2.1 d g
      = (∑ d ∈ E.laterDates, ∑ g, (E.Lhon f d g + E.Lfal f d g))
        + (E.laterDates.card : ℝ) * (Fintype.card G : ℝ) * E.slaterGap f := by
    have h1 : ∀ d ∈ E.laterDates, ∑ g, (E.fundSlater f).2.1 d g
        = (∑ g, (E.Lhon f d g + E.Lfal f d g)) + (Fintype.card G : ℝ) * E.slaterGap f := by
      intro d hd
      have hne : d ≠ E.d₀ := E.mem_laterDates.1 hd
      simp only [fundSlater, hne, ite_false, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hr]
  unfold slaterGap
  set gap := E.K f - ∑ d ∈ E.laterDates, ∑ g, (E.Lhon f d g + E.Lfal f d g)
  set N := (E.laterDates.card : ℝ) * (Fintype.card G : ℝ)
  have hgap : 0 < gap := sub_pos.2 (E.cap_covers f)
  have hN0 : 0 ≤ N := by positivity
  have hden : 0 < 2 * (N + 1) := by linarith
  have hlt : N * (gap / (2 * (N + 1))) < gap / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ hden two_pos]
    nlinarith
  linarith

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem fundSlater_ic_neg (f : F) (pv : ((D × G) ⊕ J) → ℝ) {d : D} (hd : d ∈ E.laterDates) :
    E.icRes f pv d (E.fundSlater f).2.2 < 0 := by
  have hne : d ≠ E.d₀ := E.mem_laterDates.1 hd
  unfold icRes fundSlater
  simp only
  have hp := (retrFin_mem E.d₀ pv).2 d hne
  have hpos : 0 < val (blockD (retrFin E.d₀ pv) d)
      (fun g => E.Kstk f d g - E.αe f 1 * (E.Lfal f d g + E.Kstk f d g)) :=
    val_pos _ hp _ (fun g => sub_pos.2 (E.ic_strict f d hne g))
  have heq : val (blockD (retrFin E.d₀ pv) d)
      (fun g => E.Kstk f d g - E.αe f 1 * (E.Lfal f d g + E.Kstk f d g))
      = val (blockD (retrFin E.d₀ pv) d) (E.Kstk f d)
        - E.αe f 1 * (val (blockD (retrFin E.d₀ pv) d) (E.Lfal f d) +
            val (blockD (retrFin E.d₀ pv) d) (E.Kstk f d)) := by
    unfold val
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∀ g : G, blockD (retrFin E.d₀ pv) d g * (E.Kstk f d g - E.αe f 1 * (E.Lfal f d g + E.Kstk f d g))
        = blockD (retrFin E.d₀ pv) d g * E.Kstk f d g
          - (E.αe f 1 * (blockD (retrFin E.d₀ pv) d g * E.Lfal f d g)
            + E.αe f 1 * (blockD (retrFin E.d₀ pv) d g * E.Kstk f d g)) := fun g => by ring
    rw [Finset.sum_congr rfl (fun g _ => h1 g), Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem fundSlater_res_neg (f : F) (pv : ((D × G) ⊕ J) → ℝ) {d : D} (hd : d ∈ E.laterDates) :
    E.resRes f pv d (E.fundSlater f) < 0 := by
  have hne : d ≠ E.d₀ := E.mem_laterDates.1 hd
  unfold resRes fundSlater
  simp only [hne, ite_false]
  have hp := (retrFin_mem E.d₀ pv).2 d hne
  have hα1 : E.αe f 1 ≤ 1 := (E.αe_bounds f 1 ⟨zero_le_one, le_rfl⟩).2
  have hgap : 0 < E.slaterGap f := E.slaterGap_pos f
  have hpos : 0 < val (blockD (retrFin E.d₀ pv) d)
      (fun g => (1 - E.αe f 1) * E.Lfal f d g + E.slaterGap f) :=
    val_pos _ hp _ (fun g => by nlinarith [E.Lfal_nonneg f d g])
  have heq : val (blockD (retrFin E.d₀ pv) d)
        (fun g => E.Lhon f d g + E.Lfal f d g + E.slaterGap f)
      - val (blockD (retrFin E.d₀ pv) d) (E.Lhon f d)
      - E.αe f 1 * val (blockD (retrFin E.d₀ pv) d) (E.Lfal f d)
      = val (blockD (retrFin E.d₀ pv) d)
        (fun g => (1 - E.αe f 1) * E.Lfal f d g + E.slaterGap f) := by
    unfold val
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun g _ => by ring)
  linarith

omit [Nonempty I] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem fundSlater_mem (f : F) (pv : ((D × G) ⊕ J) → ℝ) :
    E.fundSlater f ∈ E.fundFeas f pv := by
  have hrem := E.fundSlater_rem_pos f
  have hJ : (0 : ℝ) < Fintype.card J := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun _ => div_nonneg hrem.le hJ.le, fun d g => ?_, fun g => by simp [fundSlater],
    ⟨zero_le_one, le_rfl⟩, ?_, fun d hd => (E.fundSlater_ic_neg f pv hd).le,
    fun d hd => (E.fundSlater_res_neg f pv hd).le⟩
  · unfold fundSlater
    simp only
    split_ifs
    · exact le_rfl
    · linarith [E.Lhon_nonneg f d g, E.Lfal_nonneg f d g, E.slaterGap_pos f]
  · have hα : ∑ _ : J, (E.fundSlater f).1 (Classical.arbitrary J)
        = E.K f - ∑ d ∈ E.laterDates, ∑ g, (E.fundSlater f).2.1 d g := by
      simp only [fundSlater, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hJ.ne'
    have hα' : ∑ j : J, (E.fundSlater f).1 j = ∑ _ : J, (E.fundSlater f).1 (Classical.arbitrary J) :=
      Finset.sum_congr rfl (fun _ _ => rfl)
    rw [hα', hα]
    ring

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem fundFeas_closed (f : F) :
    IsClosed {pr : (((D × G) ⊕ J) → ℝ) × FundPlan J D G | pr.2 ∈ E.fundFeas f pr.1} := by
  have hr : Continuous (fun pr : (((D × G) ⊕ J) → ℝ) × FundPlan J D G => retrFin E.d₀ pr.1) :=
    (retrFin_continuous E.d₀).comp continuous_fst
  have h1 : IsClosed {pr : (((D × G) ⊕ J) → ℝ) × FundPlan J D G | ∀ j, 0 ≤ pr.2.1 j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun j => isClosed_le continuous_const
      ((continuous_apply j).comp (continuous_fst.comp continuous_snd)))
  have h2 : IsClosed {pr : (((D × G) ⊕ J) → ℝ) × FundPlan J D G | ∀ d g, 0 ≤ pr.2.2.1 d g} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun d => isClosed_iInter (fun g => isClosed_le continuous_const
      ((continuous_apply g).comp ((continuous_apply d).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))))
  have h3 : IsClosed {pr : (((D × G) ⊕ J) → ℝ) × FundPlan J D G | ∀ g, pr.2.2.1 E.d₀ g = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun g => isClosed_eq
      ((continuous_apply g).comp ((continuous_apply E.d₀).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))) continuous_const)
  have h4 : IsClosed {pr : (((D × G) ⊕ J) → ℝ) × FundPlan J D G | pr.2.2.2 ∈ Set.Icc (0 : ℝ) 1} :=
    isClosed_Icc.preimage (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have h5 : IsClosed {pr : (((D × G) ⊕ J) → ℝ) × FundPlan J D G |
      (∑ j, pr.2.1 j) + (∑ d ∈ E.laterDates, ∑ g, pr.2.2.1 d g) = E.K f} :=
    isClosed_eq
      ((continuous_finsetSum _ (fun j _ =>
          (continuous_apply j).comp (continuous_fst.comp continuous_snd))).add
        (continuous_finsetSum _ (fun d _ => continuous_finsetSum _ (fun g _ =>
          (continuous_apply g).comp ((continuous_apply d).comp
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))))))
      continuous_const
  have h6 : IsClosed {pr : (((D × G) ⊕ J) → ℝ) × FundPlan J D G |
      ∀ d ∈ E.laterDates, E.icRes f pr.1 d pr.2.2.2 ≤ 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter (fun d => isClosed_iInter (fun _ => isClosed_le ?_ continuous_const))
    unfold icRes
    have hα : Continuous (fun pr : (((D × G) ⊕ J) → ℝ) × FundPlan J D G => E.αe f pr.2.2.2) :=
      (E.αe_cont f).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have hL : Continuous (fun pr : (((D × G) ⊕ J) → ℝ) × FundPlan J D G =>
        val (blockD (retrFin E.d₀ pr.1) d) (E.Lfal f d)) :=
      (val_continuous _).comp ((continuous_blockD d).comp hr)
    have hK : Continuous (fun pr : (((D × G) ⊕ J) → ℝ) × FundPlan J D G =>
        val (blockD (retrFin E.d₀ pr.1) d) (E.Kstk f d)) :=
      (val_continuous _).comp ((continuous_blockD d).comp hr)
    exact (hα.mul (hL.add hK)).sub hK
  have h7 : IsClosed {pr : (((D × G) ⊕ J) → ℝ) × FundPlan J D G |
      ∀ d ∈ E.laterDates, E.resRes f pr.1 d pr.2 ≤ 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter (fun d => isClosed_iInter (fun _ => isClosed_le ?_ continuous_const))
    unfold resRes
    have hLh : Continuous (fun pr : (((D × G) ⊕ J) → ℝ) × FundPlan J D G =>
        val (blockD (retrFin E.d₀ pr.1) d) (E.Lhon f d)) :=
      (val_continuous _).comp ((continuous_blockD d).comp hr)
    have hα : Continuous (fun pr : (((D × G) ⊕ J) → ℝ) × FundPlan J D G => E.αe f pr.2.2.2) :=
      (E.αe_cont f).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have hLf : Continuous (fun pr : (((D × G) ⊕ J) → ℝ) × FundPlan J D G =>
        val (blockD (retrFin E.d₀ pr.1) d) (E.Lfal f d)) :=
      (val_continuous _).comp ((continuous_blockD d).comp hr)
    have hrval : Continuous (fun pr : (((D × G) ⊕ J) → ℝ) × FundPlan J D G =>
        val (blockD (retrFin E.d₀ pr.1) d) (pr.2.2.1 d)) :=
      val_continuous_pair.comp (((continuous_blockD d).comp hr).prodMk
        ((continuous_apply d).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))
    exact (hLh.add (hα.mul hLf)).sub hrval
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7)))))

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem icRes_convex (f : F) (pv : ((D × G) ⊕ J) → ℝ) {d : D} (hd : d ∈ E.laterDates)
    {σ₁ σ₂ a b : ℝ} (h1 : σ₁ ∈ Set.Icc (0 : ℝ) 1) (h2 : σ₂ ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    E.icRes f pv d (a * σ₁ + b * σ₂) ≤ a * E.icRes f pv d σ₁ + b * E.icRes f pv d σ₂ := by
  have hne : d ≠ E.d₀ := E.mem_laterDates.1 hd
  have hp := ((retrFin_mem E.d₀ pv).2 d hne).1
  have hL : 0 ≤ val (blockD (retrFin E.d₀ pv) d) (E.Lfal f d) :=
    Finset.sum_nonneg (fun g _ => mul_nonneg (hp g) (E.Lfal_nonneg f d g))
  have hK : 0 ≤ val (blockD (retrFin E.d₀ pv) d) (E.Kstk f d) :=
    Finset.sum_nonneg (fun g _ => mul_nonneg (hp g) (E.Kstk_nonneg f d g))
  have hcvx := (E.αe_cvx f).2 h1 h2 ha hb hab
  simp only [smul_eq_mul] at hcvx
  unfold icRes
  have hmul := mul_le_mul_of_nonneg_right hcvx (by linarith : 0 ≤
    val (blockD (retrFin E.d₀ pv) d) (E.Lfal f d) + val (blockD (retrFin E.d₀ pv) d) (E.Kstk f d))
  have hKeq : (a + b) * val (blockD (retrFin E.d₀ pv) d) (E.Kstk f d)
      = val (blockD (retrFin E.d₀ pv) d) (E.Kstk f d) := by rw [hab, one_mul]
  linarith

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem resRes_convex (f : F) (pv : ((D × G) ⊕ J) → ℝ) {d : D} (hd : d ∈ E.laterDates)
    {u₁ u₂ : FundPlan J D G} {a b : ℝ} (h1 : u₁.2.2 ∈ Set.Icc (0 : ℝ) 1)
    (h2 : u₂.2.2 ∈ Set.Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    E.resRes f pv d (a • u₁ + b • u₂) ≤ a * E.resRes f pv d u₁ + b * E.resRes f pv d u₂ := by
  have hne : d ≠ E.d₀ := E.mem_laterDates.1 hd
  have hp := ((retrFin_mem E.d₀ pv).2 d hne).1
  have hLf : 0 ≤ val (blockD (retrFin E.d₀ pv) d) (E.Lfal f d) :=
    Finset.sum_nonneg (fun g _ => mul_nonneg (hp g) (E.Lfal_nonneg f d g))
  have hcvx := (E.αe_cvx f).2 h1 h2 ha hb hab
  simp only [smul_eq_mul] at hcvx
  unfold resRes
  have hrlin : val (blockD (retrFin E.d₀ pv) d) ((a • u₁ + b • u₂).2.1 d)
      = a * val (blockD (retrFin E.d₀ pv) d) (u₁.2.1 d)
        + b * val (blockD (retrFin E.d₀ pv) d) (u₂.2.1 d) :=
    val_lin _ (u₁.2.1 d) (u₂.2.1 d) a b
  rw [hrlin]
  have hσ : (a • u₁ + b • u₂).2.2 = a * u₁.2.2 + b * u₂.2.2 := rfl
  rw [hσ]
  have hmul := mul_le_mul_of_nonneg_right hcvx hLf
  have hLh : (a + b) * val (blockD (retrFin E.d₀ pv) d) (E.Lhon f d)
      = val (blockD (retrFin E.d₀ pv) d) (E.Lhon f d) := by rw [hab, one_mul]
  linarith

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem fundFeas_convex (f : F) (pv : ((D × G) ⊕ J) → ℝ) : Convex ℝ (E.fundFeas f pv) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  refine ⟨fun j => ?_, fun d g => ?_, fun g => ?_,
    convex_Icc (0 : ℝ) 1 hu₁.2.2.2.1 hu₂.2.2.2.1 ha hb hab, ?_,
    fun d hd => ?_, fun d hd => ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hu₁.1 j)) (mul_nonneg hb (hu₂.1 j))
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hu₁.2.1 d g)) (mul_nonneg hb (hu₂.2.1 d g))
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hu₁.2.2.1 g, hu₂.2.2.1 g, mul_zero, add_zero]
  · have hsum1 := hu₁.2.2.2.2.1
    have hsum2 := hu₂.2.2.2.2.1
    have hlin : (∑ j, (a • u₁ + b • u₂).1 j)
          + (∑ d ∈ E.laterDates, ∑ g, (a • u₁ + b • u₂).2.1 d g)
        = a * ((∑ j, u₁.1 j) + ∑ d ∈ E.laterDates, ∑ g, u₁.2.1 d g)
          + b * ((∑ j, u₂.1 j) + ∑ d ∈ E.laterDates, ∑ g, u₂.2.1 d g) := by
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hlin, hsum1, hsum2, ← add_mul, hab, one_mul]
  · have hc := E.icRes_convex f pv hd hu₁.2.2.2.1 hu₂.2.2.2.1 ha hb hab
    have h1 := mul_nonpos_of_nonneg_of_nonpos ha (hu₁.2.2.2.2.2.1 d hd)
    have h2 := mul_nonpos_of_nonneg_of_nonpos hb (hu₂.2.2.2.2.2.1 d hd)
    show E.icRes f pv d (a * u₁.2.2 + b * u₂.2.2) ≤ 0
    linarith
  · have hc := E.resRes_convex f pv hd hu₁.2.2.2.1 hu₂.2.2.2.1 ha hb hab
    have h1 := mul_nonpos_of_nonneg_of_nonpos ha (hu₁.2.2.2.2.2.2 d hd)
    have h2 := mul_nonpos_of_nonneg_of_nonpos hb (hu₂.2.2.2.2.2.2 d hd)
    linarith

omit [Nonempty I] [Nonempty F] [DecidableEq G] [DecidableEq J] in
/-- **Slater lower hemicontinuity** of fund `f`'s constraint set in `(pv, y)`. -/
theorem fundFeas_lhc (f : F) (z : (((D × G) ⊕ J) → ℝ) × (J → D × G → ℝ))
    (u : FundPlan J D G) (hu : u ∈ E.fundFeas f z.1)
    (q : ℕ → (((D × G) ⊕ J) → ℝ) × (J → D × G → ℝ)) (hq : Tendsto q atTop (𝓝 z)) :
    ∃ w : ℕ → FundPlan J D G, (∀ n, w n ∈ E.fundFeas f (q n).1) ∧ Tendsto w atTop (𝓝 u) := by
  have hq1 : Tendsto (fun n => (q n).1) atTop (𝓝 z.1) := (continuous_fst.tendsto z).comp hq
  by_cases hne : E.laterDates.Nonempty
  · let uS := E.fundSlater f
    let tD : ℕ → D → ℝ := fun n d =>
      max (slaterT (E.icRes f (q n).1 d u.2.2) (E.icRes f (q n).1 d uS.2.2))
          (slaterT (E.resRes f (q n).1 d u) (E.resRes f (q n).1 d uS))
    let t : ℕ → ℝ := fun n => E.laterDates.sup' hne (tD n)
    have ht_bounds : ∀ n, 0 ≤ t n ∧ t n ≤ 1 := by
      intro n
      have ⟨d0, hd0⟩ := hne
      refine ⟨(slaterT_nonneg _ _ (E.fundSlater_ic_neg f (q n).1 hd0)).trans
        ((le_max_left _ _).trans (Finset.le_sup' (tD n) hd0)),
        Finset.sup'_le hne (tD n) (fun d hd => max_le
          (slaterT_lt_one _ _ (E.fundSlater_ic_neg f (q n).1 hd)).le
          (slaterT_lt_one _ _ (E.fundSlater_res_neg f (q n).1 hd)).le)⟩
    have ht_tend : Tendsto t atTop (𝓝 0) := by
      refine tendsto_finset_sup' E.laterDates hne tD (fun d hd => ?_)
      have hrc : Continuous (fun pv : ((D × G) ⊕ J) → ℝ => retrFin E.d₀ pv) :=
        retrFin_continuous E.d₀
      have hic_cont : ∀ σ, Continuous (fun pv : ((D × G) ⊕ J) → ℝ => E.icRes f pv d σ) := fun σ => by
        unfold icRes
        exact (continuous_const.mul
          (((val_continuous _).comp ((continuous_blockD d).comp hrc)).add
           ((val_continuous _).comp ((continuous_blockD d).comp hrc)))).sub
          ((val_continuous _).comp ((continuous_blockD d).comp hrc))
      have hres_cont : ∀ v, Continuous (fun pv : ((D × G) ⊕ J) → ℝ => E.resRes f pv d v) := fun v => by
        unfold resRes
        exact (((val_continuous _).comp ((continuous_blockD d).comp hrc)).add
          (continuous_const.mul ((val_continuous _).comp ((continuous_blockD d).comp hrc)))).sub
          ((val_continuous _).comp ((continuous_blockD d).comp hrc))
      have h1 : Tendsto (fun n => slaterT (E.icRes f (q n).1 d u.2.2) (E.icRes f (q n).1 d uS.2.2))
          atTop (𝓝 0) :=
        tendsto_slaterT (((hic_cont u.2.2).tendsto z.1).comp hq1)
          (((hic_cont uS.2.2).tendsto z.1).comp hq1)
          (hu.2.2.2.2.2.1 d hd) (E.fundSlater_ic_neg f z.1 hd)
      have h2 : Tendsto (fun n => slaterT (E.resRes f (q n).1 d u) (E.resRes f (q n).1 d uS))
          atTop (𝓝 0) :=
        tendsto_slaterT (((hres_cont u).tendsto z.1).comp hq1)
          (((hres_cont uS).tendsto z.1).comp hq1)
          (hu.2.2.2.2.2.2 d hd) (E.fundSlater_res_neg f z.1 hd)
      have hm := h1.max h2
      rwa [max_self] at hm
    refine ⟨fun n => (1 - t n) • u + t n • uS, fun n => ?_, ?_⟩
    · have huS := E.fundSlater_mem f (q n).1
      have ht0 := (ht_bounds n).1
      have ht1 := (ht_bounds n).2
      have h1t : 0 ≤ 1 - t n := by linarith
      have hab : (1 - t n) + t n = 1 := by ring
      refine ⟨fun j => ?_, fun d g => ?_, fun g => ?_,
        convex_Icc (0 : ℝ) 1 hu.2.2.2.1 huS.2.2.2.1 h1t ht0 hab, ?_,
        fun d hd => ?_, fun d hd => ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg h1t (hu.1 j)) (mul_nonneg ht0 (huS.1 j))
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg h1t (hu.2.1 d g)) (mul_nonneg ht0 (huS.2.1 d g))
      · have huS0 : uS.2.1 E.d₀ g = 0 := huS.2.2.1 g
        simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, hu.2.2.1 g, huS0, mul_zero, add_zero]
      · have hlin : (∑ j, ((1 - t n) • u + t n • uS).1 j)
              + (∑ d ∈ E.laterDates, ∑ g, ((1 - t n) • u + t n • uS).2.1 d g)
            = (1 - t n) * ((∑ j, u.1 j) + ∑ d ∈ E.laterDates, ∑ g, u.2.1 d g)
              + t n * ((∑ j, uS.1 j) + ∑ d ∈ E.laterDates, ∑ g, uS.2.1 d g) := by
          simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
        rw [hlin, hu.2.2.2.2.1, huS.2.2.2.2.1]
        ring
      · have hc := E.icRes_convex f (q n).1 hd hu.2.2.2.1 huS.2.2.2.1 h1t ht0 hab
        have hle := slaterT_comb_nonpos (E.fundSlater_ic_neg f (q n).1 hd)
          ((le_max_left _ _).trans (Finset.le_sup' (tD n) hd)) ht1
        show E.icRes f (q n).1 d ((1 - t n) * u.2.2 + t n * uS.2.2) ≤ 0
        linarith
      · have hc := E.resRes_convex f (q n).1 hd hu.2.2.2.1 huS.2.2.2.1 h1t ht0 hab
        have hle := slaterT_comb_nonpos (E.fundSlater_res_neg f (q n).1 hd)
          ((le_max_right _ _).trans (Finset.le_sup' (tD n) hd)) ht1
        linarith
    · have h1 : Tendsto (fun n => (1 - t n) • u) atTop (𝓝 ((1 - (0 : ℝ)) • u)) :=
        (tendsto_const_nhds.sub ht_tend).smul tendsto_const_nhds
      have h2 : Tendsto (fun n => t n • uS) atTop (𝓝 ((0 : ℝ) • uS)) :=
        ht_tend.smul tendsto_const_nhds
      have h3 := h1.add h2
      simpa using h3
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun _ => u, fun n => ?_, tendsto_const_nhds⟩
    exact ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1,
      fun d hd => by rw [hne] at hd; exact absurd hd (Finset.notMem_empty d),
      fun d hd => by rw [hne] at hd; exact absurd hd (Finset.notMem_empty d)⟩

/-- Fund `f`'s objective: net financial value of its portfolio (enterprise dividends plus
reserve release minus date-`d₀` acquisition and reserve cost) plus evidence protection
performance (honest claims certified minus false-claim leakage, valued at equilibrium prices). -/
def fundObj (f : F) (pv : ((D × G) ⊕ J) → ℝ) (y : J → D × G → ℝ) (u : FundPlan J D G) : ℝ :=
  (∑ d ∈ E.laterDates,
      ((∑ j, u.1 j * max (vd (pg (retrFin E.d₀ pv)) d (y j)) 0)
        + val (blockD (retrFin E.d₀ pv) d) (u.2.1 d)))
  - ((∑ j, ve (retrFin E.d₀ pv) j * u.1 j)
      + ∑ d ∈ E.laterDates, val (blockD (retrFin E.d₀ pv) E.d₀) (u.2.1 d))
  + ∑ d ∈ E.laterDates,
      ((1 - E.βe f u.2.2) * val (blockD (retrFin E.d₀ pv) d) (E.Lhon f d)
        - E.αe f u.2.2 * val (blockD (retrFin E.d₀ pv) d) (E.Lfal f d))

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem fundObj_continuous (f : F) :
    Continuous (fun pr : ((((D × G) ⊕ J) → ℝ) × (J → D × G → ℝ)) × FundPlan J D G =>
      E.fundObj f pr.1.1 pr.1.2 pr.2) := by
  unfold fundObj
  have hr : Continuous (fun pr : ((((D × G) ⊕ J) → ℝ) × (J → D × G → ℝ)) × FundPlan J D G =>
      retrFin E.d₀ pr.1.1) :=
    (retrFin_continuous E.d₀).comp (continuous_fst.comp continuous_fst)
  have h1 : Continuous (fun pr : ((((D × G) ⊕ J) → ℝ) × (J → D × G → ℝ)) × FundPlan J D G =>
      ∑ d ∈ E.laterDates,
        ((∑ j, pr.2.1 j * max (vd (pg (retrFin E.d₀ pr.1.1)) d (pr.1.2 j)) 0)
          + val (blockD (retrFin E.d₀ pr.1.1) d) (pr.2.2.1 d))) :=
    continuous_finsetSum _ (fun d _ =>
      (continuous_finsetSum _ (fun j _ =>
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd)).mul
          (((vd_continuous d).comp ((continuous_pg.comp hr).prodMk
            ((continuous_apply j).comp (continuous_snd.comp continuous_fst)))).max
            continuous_const))).add
      (val_continuous_pair.comp (((continuous_blockD d).comp hr).prodMk
        ((continuous_apply d).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))))
  have h2 : Continuous (fun pr : ((((D × G) ⊕ J) → ℝ) × (J → D × G → ℝ)) × FundPlan J D G =>
      (∑ j, ve (retrFin E.d₀ pr.1.1) j * pr.2.1 j)
        + ∑ d ∈ E.laterDates, val (blockD (retrFin E.d₀ pr.1.1) E.d₀) (pr.2.2.1 d)) :=
    (continuous_finsetSum _ (fun j _ =>
      ((continuous_apply j).comp (continuous_ve.comp hr)).mul
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd)))).add
    (continuous_finsetSum _ (fun d _ =>
      val_continuous_pair.comp (((continuous_blockD E.d₀).comp hr).prodMk
        ((continuous_apply d).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))))
  have h3 : Continuous (fun pr : ((((D × G) ⊕ J) → ℝ) × (J → D × G → ℝ)) × FundPlan J D G =>
      ∑ d ∈ E.laterDates,
        ((1 - E.βe f pr.2.2.2) * val (blockD (retrFin E.d₀ pr.1.1) d) (E.Lhon f d)
          - E.αe f pr.2.2.2 * val (blockD (retrFin E.d₀ pr.1.1) d) (E.Lfal f d))) :=
    continuous_finsetSum _ (fun d _ =>
      ((continuous_const.sub ((E.βe_cont f).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))).mul
        ((val_continuous _).comp ((continuous_blockD d).comp hr))).sub
      (((E.αe_cont f).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).mul
        ((val_continuous _).comp ((continuous_blockD d).comp hr))))
  exact (h1.sub h2).add h3

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem fundObj_concave (f : F) (pv : ((D × G) ⊕ J) → ℝ) (y : J → D × G → ℝ) :
    ConcaveOn ℝ (E.fundFeas f pv) (E.fundObj f pv y) := by
  refine ⟨E.fundFeas_convex f pv, fun u₁ hu₁ u₂ hu₂ a b ha hb hab => ?_⟩
  unfold fundObj
  set pvb := retrFin E.d₀ pv
  have hlin1 : (∑ d ∈ E.laterDates,
        ((∑ j, (a • u₁ + b • u₂).1 j * max (vd (pg pvb) d (y j)) 0)
          + val (blockD pvb d) ((a • u₁ + b • u₂).2.1 d)))
      = a * (∑ d ∈ E.laterDates,
          ((∑ j, u₁.1 j * max (vd (pg pvb) d (y j)) 0) + val (blockD pvb d) (u₁.2.1 d)))
        + b * (∑ d ∈ E.laterDates,
          ((∑ j, u₂.1 j * max (vd (pg pvb) d (y j)) 0) + val (blockD pvb d) (u₂.2.1 d))) := by
    have ht : ∀ d ∈ E.laterDates,
        ((∑ j, (a • u₁ + b • u₂).1 j * max (vd (pg pvb) d (y j)) 0)
          + val (blockD pvb d) ((a • u₁ + b • u₂).2.1 d))
        = a * ((∑ j, u₁.1 j * max (vd (pg pvb) d (y j)) 0) + val (blockD pvb d) (u₁.2.1 d))
          + b * ((∑ j, u₂.1 j * max (vd (pg pvb) d (y j)) 0) + val (blockD pvb d) (u₂.2.1 d)) := by
      intro d _
      have hv : val (blockD pvb d) ((a • u₁ + b • u₂).2.1 d)
          = a * val (blockD pvb d) (u₁.2.1 d) + b * val (blockD pvb d) (u₂.2.1 d) :=
        val_lin _ (u₁.2.1 d) (u₂.2.1 d) a b
      rw [hv]
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hlin2 : ((∑ j, ve pvb j * (a • u₁ + b • u₂).1 j)
        + ∑ d ∈ E.laterDates, val (blockD pvb E.d₀) ((a • u₁ + b • u₂).2.1 d))
      = a * ((∑ j, ve pvb j * u₁.1 j) + ∑ d ∈ E.laterDates, val (blockD pvb E.d₀) (u₁.2.1 d))
        + b * ((∑ j, ve pvb j * u₂.1 j) + ∑ d ∈ E.laterDates, val (blockD pvb E.d₀) (u₂.2.1 d)) := by
    have hv : ∀ d ∈ E.laterDates, val (blockD pvb E.d₀) ((a • u₁ + b • u₂).2.1 d)
        = a * val (blockD pvb E.d₀) (u₁.2.1 d) + b * val (blockD pvb E.d₀) (u₂.2.1 d) :=
      fun d _ => val_lin _ (u₁.2.1 d) (u₂.2.1 d) a b
    rw [Finset.sum_congr rfl hv, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hα : ∑ j, ve pvb j * (a • u₁ + b • u₂).1 j
        = a * (∑ j, ve pvb j * u₁.1 j) + b * (∑ j, ve pvb j * u₂.1 j) := by
      have h1 : ∀ j : J, ve pvb j * (a • u₁ + b • u₂).1 j
          = a * (ve pvb j * u₁.1 j) + b * (ve pvb j * u₂.1 j) := fun j => by
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
    rw [hα]
    ring
  have hev : a * (∑ d ∈ E.laterDates,
        ((1 - E.βe f u₁.2.2) * val (blockD pvb d) (E.Lhon f d)
          - E.αe f u₁.2.2 * val (blockD pvb d) (E.Lfal f d)))
      + b * (∑ d ∈ E.laterDates,
        ((1 - E.βe f u₂.2.2) * val (blockD pvb d) (E.Lhon f d)
          - E.αe f u₂.2.2 * val (blockD pvb d) (E.Lfal f d)))
      ≤ ∑ d ∈ E.laterDates,
        ((1 - E.βe f (a • u₁ + b • u₂).2.2) * val (blockD pvb d) (E.Lhon f d)
          - E.αe f (a • u₁ + b • u₂).2.2 * val (blockD pvb d) (E.Lfal f d)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun d hd => ?_)
    have hne : d ≠ E.d₀ := E.mem_laterDates.1 hd
    have hp := ((retrFin_mem E.d₀ pv).2 d hne).1
    have hLh : 0 ≤ val (blockD pvb d) (E.Lhon f d) :=
      Finset.sum_nonneg (fun g _ => mul_nonneg (hp g) (E.Lhon_nonneg f d g))
    have hLf : 0 ≤ val (blockD pvb d) (E.Lfal f d) :=
      Finset.sum_nonneg (fun g _ => mul_nonneg (hp g) (E.Lfal_nonneg f d g))
    have hαc := (E.αe_cvx f).2 hu₁.2.2.2.1 hu₂.2.2.2.1 ha hb hab
    have hβc := (E.βe_cvx f).2 hu₁.2.2.2.1 hu₂.2.2.2.1 ha hb hab
    simp only [smul_eq_mul] at hαc hβc
    have hσ : (a • u₁ + b • u₂).2.2 = a * u₁.2.2 + b * u₂.2.2 := rfl
    rw [hσ]
    have h1 := mul_le_mul_of_nonneg_right hβc hLh
    have h2 := mul_le_mul_of_nonneg_right hαc hLf
    have h3 : (a + b) * val (blockD pvb d) (E.Lhon f d) = val (blockD pvb d) (E.Lhon f d) := by
      rw [hab, one_mul]
    linarith
  simp only [smul_eq_mul]
  linarith

/-- Optimal choices of fund `f` at `(pv, y)`. -/
def fundDem (f : F) (z : (((D × G) ⊕ J) → ℝ) × (J → D × G → ℝ)) : Set (FundPlan J D G) :=
  argmax (fun pr : ((((D × G) ⊕ J) → ℝ) × (J → D × G → ℝ)) × FundPlan J D G =>
    E.fundObj f pr.1.1 pr.1.2 pr.2) (fun z => E.fundFeas f z.1) z

omit [Nonempty I] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem fundDem_closed (f : F) :
    IsClosed {pr : ((((D × G) ⊕ J) → ℝ) × (J → D × G → ℝ)) × FundPlan J D G |
      pr.2 ∈ E.fundDem f pr.1} := by
  have hB : IsClosed {pr : ((((D × G) ⊕ J) → ℝ) × (J → D × G → ℝ)) × FundPlan J D G |
      pr.2 ∈ E.fundFeas f pr.1.1} :=
    (E.fundFeas_closed f).preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact argmax_closedGraph _ (E.fundObj_continuous f) _ hB (E.fundFeas_lhc f)

omit [Nonempty I] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem fundDem_nonempty (f : F) (z : (((D × G) ⊕ J) → ℝ) × (J → D × G → ℝ)) :
    (E.fundDem f z).Nonempty := by
  have hcl : IsClosed (E.fundFeas f z.1) := by
    have h1 : IsClosed {u : FundPlan J D G | ∀ j, 0 ≤ u.1 j} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun j => isClosed_le continuous_const
        ((continuous_apply j).comp continuous_fst))
    have h2 : IsClosed {u : FundPlan J D G | ∀ d g, 0 ≤ u.2.1 d g} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun d => isClosed_iInter (fun g => isClosed_le continuous_const
        ((continuous_apply g).comp ((continuous_apply d).comp
          (continuous_fst.comp continuous_snd)))))
    have h3 : IsClosed {u : FundPlan J D G | ∀ g, u.2.1 E.d₀ g = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter (fun g => isClosed_eq
        ((continuous_apply g).comp ((continuous_apply E.d₀).comp
          (continuous_fst.comp continuous_snd))) continuous_const)
    have h4 : IsClosed {u : FundPlan J D G | u.2.2 ∈ Set.Icc (0 : ℝ) 1} :=
      isClosed_Icc.preimage (continuous_snd.comp continuous_snd)
    have h5 : IsClosed {u : FundPlan J D G |
        (∑ j, u.1 j) + (∑ d ∈ E.laterDates, ∑ g, u.2.1 d g) = E.K f} :=
      isClosed_eq
        ((continuous_finsetSum _ (fun j _ => (continuous_apply j).comp continuous_fst)).add
          (continuous_finsetSum _ (fun d _ => continuous_finsetSum _ (fun g _ =>
            (continuous_apply g).comp ((continuous_apply d).comp
              (continuous_fst.comp continuous_snd))))))
        continuous_const
    have h6 : IsClosed {u : FundPlan J D G | ∀ d ∈ E.laterDates, E.icRes f z.1 d u.2.2 ≤ 0} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter (fun d => isClosed_iInter (fun _ => isClosed_le ?_ continuous_const))
      unfold icRes
      exact (((E.αe_cont f).comp (continuous_snd.comp continuous_snd)).mul continuous_const).sub
        continuous_const
    have h7 : IsClosed {u : FundPlan J D G | ∀ d ∈ E.laterDates, E.resRes f z.1 d u ≤ 0} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter (fun d => isClosed_iInter (fun _ => isClosed_le ?_ continuous_const))
      unfold resRes
      exact (continuous_const.add (((E.αe_cont f).comp (continuous_snd.comp continuous_snd)).mul
        continuous_const)).sub ((val_continuous_right _).comp
          ((continuous_apply d).comp (continuous_fst.comp continuous_snd)))
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7)))))
  have hcmp : IsCompact (E.fundFeas f z.1) :=
    (E.fundBox_compact f).of_isClosed_subset hcl (E.fundFeas_sub_box f z.1)
  have hne : (E.fundFeas f z.1).Nonempty := ⟨E.fundSlater f, E.fundSlater_mem f z.1⟩
  have hc : Continuous (fun u : FundPlan J D G => E.fundObj f z.1 z.2 u) := by
    unfold fundObj
    have h1 : Continuous (fun u : FundPlan J D G =>
        ∑ d ∈ E.laterDates,
          ((∑ j, u.1 j * max (vd (pg (retrFin E.d₀ z.1)) d (z.2 j)) 0)
            + val (blockD (retrFin E.d₀ z.1) d) (u.2.1 d))) :=
      continuous_finsetSum _ (fun d _ =>
        (continuous_finsetSum _ (fun j _ =>
          ((continuous_apply j).comp continuous_fst).mul continuous_const)).add
        ((val_continuous_right _).comp ((continuous_apply d).comp
          (continuous_fst.comp continuous_snd))))
    have h2 : Continuous (fun u : FundPlan J D G =>
        (∑ j, ve (retrFin E.d₀ z.1) j * u.1 j)
          + ∑ d ∈ E.laterDates, val (blockD (retrFin E.d₀ z.1) E.d₀) (u.2.1 d)) :=
      (continuous_finsetSum _ (fun j _ =>
        continuous_const.mul ((continuous_apply j).comp continuous_fst))).add
      (continuous_finsetSum _ (fun d _ =>
        (val_continuous_right _).comp ((continuous_apply d).comp
          (continuous_fst.comp continuous_snd))))
    have h3 : Continuous (fun u : FundPlan J D G =>
        ∑ d ∈ E.laterDates,
          ((1 - E.βe f u.2.2) * val (blockD (retrFin E.d₀ z.1) d) (E.Lhon f d)
            - E.αe f u.2.2 * val (blockD (retrFin E.d₀ z.1) d) (E.Lfal f d))) :=
      continuous_finsetSum _ (fun d _ =>
        ((continuous_const.sub ((E.βe_cont f).comp (continuous_snd.comp continuous_snd))).mul
          continuous_const).sub
        (((E.αe_cont f).comp (continuous_snd.comp continuous_snd)).mul continuous_const))
    exact (h1.sub h2).add h3
  obtain ⟨u, hu, hmax⟩ := hcmp.exists_isMaxOn hne hc.continuousOn
  exact ⟨u, hu, fun u' hu' => hmax hu'⟩

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem fundDem_convex (f : F) (z : (((D × G) ⊕ J) → ℝ) × (J → D × G → ℝ)) :
    Convex ℝ (E.fundDem f z) := by
  apply argmax_convex
  intro r u₁ hu₁ u₂ hu₂ a b ha hb hab
  refine ⟨E.fundFeas_convex f z.1 hu₁.1 hu₂.1 ha hb hab, ?_⟩
  have hc := (E.fundObj_concave f z.1 z.2).2 hu₁.1 hu₂.1 ha hb hab
  simp only [smul_eq_mul] at hc
  have h1 := mul_le_mul_of_nonneg_left hu₁.2 ha
  have h2 := mul_le_mul_of_nonneg_left hu₂.2 hb
  have h3 : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
  linarith

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem fundDem_sub (f : F) (z : (((D × G) ⊕ J) → ℝ) × (J → D × G → ℝ)) :
    E.fundDem f z ⊆ E.fundBox f :=
  fun _ hu => E.fundFeas_sub_box f z.1 hu.1

/-! ### Household optimisation: joint choice of consumption and voluntary fund contributions -/

/-- Aggregate environment seen by a price-taking household: `(pv, h, y, u)`. -/
abbrev Env (I J F D G : Type*) :=
  (((D × G) ⊕ J) → ℝ) × (I → F → ℝ) × (J → D × G → ℝ) × (F → FundPlan J D G)

/-- Household net expenditure against base wealth at date `d`:
at `d₀`, consumption plus fund contributions; at `d ≠ d₀`, consumption minus fund dividends. -/
def hhSpend (env : Env I J F D G) (xh : (D × G → ℝ) × (F → ℝ)) (d : D) : ℝ :=
  if d = E.d₀ then
    vd (pg (retrFin E.d₀ env.1)) E.d₀ xh.1 + ∑ f, E.qFund env.1 (env.2.2.2 f) * xh.2 f
  else
    vd (pg (retrFin E.d₀ env.1)) d xh.1 -
      ∑ f, xh.2 f * E.fundDiv f env.1 env.2.2.1 (env.2.2.2 f) d

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem hhSpend_lin (env : Env I J F D G) (a b : (D × G → ℝ) × (F → ℝ)) (d : D) (α β : ℝ) :
    E.hhSpend env (α • a + β • b) d = α * E.hhSpend env a d + β * E.hhSpend env b d := by
  unfold hhSpend
  split_ifs
  · simp only [Prod.fst_add, Prod.smul_fst]
    rw [vd_lin]
    have hsum : ∑ f, E.qFund env.1 (env.2.2.2 f) * (α • a + β • b).2 f
        = α * (∑ f, E.qFund env.1 (env.2.2.2 f) * a.2 f)
          + β * (∑ f, E.qFund env.1 (env.2.2.2 f) * b.2 f) := by
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun f _ => by ring)
    rw [hsum]; ring
  · simp only [Prod.fst_add, Prod.smul_fst]
    rw [vd_lin]
    have hsum : ∑ f, (α • a + β • b).2 f * E.fundDiv f env.1 env.2.2.1 (env.2.2.2 f) d
        = α * (∑ f, a.2 f * E.fundDiv f env.1 env.2.2.1 (env.2.2.2 f) d)
          + β * (∑ f, b.2 f * E.fundDiv f env.1 env.2.2.1 (env.2.2.2 f) d) := by
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun f _ => by ring)
    rw [hsum]; ring

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem hhSpend_smul (env : Env I J F D G) (xh : (D × G → ℝ) × (F → ℝ)) (d : D) (t : ℝ) :
    E.hhSpend env (t • xh) d = t * E.hhSpend env xh d := by
  have h := E.hhSpend_lin env xh 0 d t 0
  have h0 : E.hhSpend env 0 d = 0 := by unfold hhSpend; split_ifs <;> simp [vd]
  simpa [h0] using h

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem hhSpend_continuous (d : D) :
    Continuous (fun pr : Env I J F D G × ((D × G → ℝ) × (F → ℝ)) => E.hhSpend pr.1 pr.2 d) := by
  unfold hhSpend
  have hpg : Continuous (fun pr : Env I J F D G × ((D × G → ℝ) × (F → ℝ)) =>
      pg (retrFin E.d₀ pr.1.1)) :=
    continuous_pg.comp ((retrFin_continuous E.d₀).comp (continuous_fst.comp continuous_fst))
  by_cases hd : d = E.d₀
  · simp only [hd, ite_true]
    have h1 : Continuous (fun pr : Env I J F D G × ((D × G → ℝ) × (F → ℝ)) =>
        vd (pg (retrFin E.d₀ pr.1.1)) E.d₀ pr.2.1) :=
      (vd_continuous E.d₀).comp (hpg.prodMk (continuous_fst.comp continuous_snd))
    have h2 : Continuous (fun pr : Env I J F D G × ((D × G → ℝ) × (F → ℝ)) =>
        ∑ f, E.qFund pr.1.1 (pr.1.2.2.2 f) * pr.2.2 f) :=
      continuous_finsetSum _ (fun f _ =>
        (E.continuous_qFund (fun pr : Env I J F D G × ((D × G → ℝ) × (F → ℝ)) => pr.1.1)
          (continuous_fst.comp continuous_fst)
          (fun pr => pr.1.2.2.2 f)
          ((continuous_apply f).comp (continuous_snd.comp
            (continuous_snd.comp (continuous_snd.comp continuous_fst))))).mul
        ((continuous_apply f).comp (continuous_snd.comp continuous_snd)))
    exact h1.add h2
  · simp only [hd, ite_false]
    have h1 : Continuous (fun pr : Env I J F D G × ((D × G → ℝ) × (F → ℝ)) =>
        vd (pg (retrFin E.d₀ pr.1.1)) d pr.2.1) :=
      (vd_continuous d).comp (hpg.prodMk (continuous_fst.comp continuous_snd))
    have h2 : Continuous (fun pr : Env I J F D G × ((D × G → ℝ) × (F → ℝ)) =>
        ∑ f, pr.2.2 f * E.fundDiv f pr.1.1 pr.1.2.2.1 (pr.1.2.2.2 f) d) :=
      continuous_finsetSum _ (fun f _ =>
        ((continuous_apply f).comp (continuous_snd.comp continuous_snd)).mul
        (E.continuous_fundDiv f
          (fun pr : Env I J F D G × ((D × G → ℝ) × (F → ℝ)) => pr.1.1)
          (continuous_fst.comp continuous_fst)
          (fun pr => pr.1.2.2.1)
          (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
          (fun pr => pr.1.2.2.2 f)
          ((continuous_apply f).comp (continuous_snd.comp
            (continuous_snd.comp (continuous_snd.comp continuous_fst)))) d))
    exact h1.sub h2

/-- Household `i`'s bounded date-by-date budget set over consumption `x_i` and fund holdings `h_i`. -/
def bud (i : I) (env : Env I J F D G) : Set ((D × G → ℝ) × (F → ℝ)) :=
  {xh | (∀ s, 0 ≤ xh.1 s ∧ xh.1 s ≤ E.M) ∧ (∀ f, 0 ≤ xh.2 f ∧ xh.2 f ≤ E.Mh) ∧
        ∀ d, E.hhSpend env xh d ≤ E.Wbase i env.1 env.2.1 env.2.2.1 env.2.2.2 d}

omit [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
theorem bud_closed (i : I) :
    IsClosed {pr : Env I J F D G × ((D × G → ℝ) × (F → ℝ)) | pr.2 ∈ E.bud i pr.1} := by
  have : Nonempty (D × G) := ⟨(E.d₀, Classical.arbitrary G)⟩
  have h1 := box_closed E.M
    (fun pr : Env I J F D G × ((D × G → ℝ) × (F → ℝ)) => pr.2.1)
    (continuous_fst.comp continuous_snd)
  have h2 := box_closed E.Mh
    (fun pr : Env I J F D G × ((D × G → ℝ) × (F → ℝ)) => pr.2.2)
    (continuous_snd.comp continuous_snd)
  have h3 : IsClosed {pr : Env I J F D G × ((D × G → ℝ) × (F → ℝ)) |
      ∀ d, E.hhSpend pr.1 pr.2 d ≤ E.Wbase i pr.1.1 pr.1.2.1 pr.1.2.2.1 pr.1.2.2.2 d} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter (fun d => isClosed_le (E.hhSpend_continuous d) ?_)
    exact E.continuous_Wbase i
      (fun pr : Env I J F D G × ((D × G → ℝ) × (F → ℝ)) => pr.1.1)
      (continuous_fst.comp continuous_fst)
      (fun pr => pr.1.2.1) (continuous_fst.comp (continuous_snd.comp continuous_fst))
      (fun pr => pr.1.2.2.1)
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
      (fun pr => pr.1.2.2.2)
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))) d
  exact h1.inter (h2.inter h3)

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem bud_lhc (i : I) (env : Env I J F D G) (xh : (D × G → ℝ) × (F → ℝ))
    (hxh : xh ∈ E.bud i env) (q : ℕ → Env I J F D G) (hq : Tendsto q atTop (𝓝 env)) :
    ∃ w : ℕ → (D × G → ℝ) × (F → ℝ), (∀ n, w n ∈ E.bud i (q n)) ∧ Tendsto w atTop (𝓝 xh) := by
  have : Nonempty D := ⟨E.d₀⟩
  have hpos : ∀ (env' : Env I J F D G) (d : D), 0 < E.Wbase i env'.1 env'.2.1 env'.2.2.1 env'.2.2.2 d :=
    fun env' d => E.Wbase_pos i env'.1 env'.2.1 env'.2.2.1 env'.2.2.2 d
  let sc : ℕ → D → ℝ := fun n d =>
    scale (E.Wbase i (q n).1 (q n).2.1 (q n).2.2.1 (q n).2.2.2 d) (E.hhSpend (q n) xh d)
  let lam : ℕ → ℝ := fun n => Finset.univ.inf' Finset.univ_nonempty (sc n)
  have hlam0 : ∀ n, 0 ≤ lam n := fun n =>
    Finset.le_inf' Finset.univ_nonempty (sc n) (fun d _ => scale_nonneg _ _ (hpos (q n) d))
  have hlam1 : ∀ n, lam n ≤ 1 := fun n =>
    (Finset.inf'_le (sc n) (Finset.mem_univ E.d₀)).trans (scale_le_one _ _ (hpos (q n) E.d₀))
  refine ⟨fun n => lam n • xh, fun n => ⟨fun s => ⟨?_, ?_⟩, fun f => ⟨?_, ?_⟩, fun d => ?_⟩, ?_⟩
  · exact mul_nonneg (hlam0 n) (hxh.1 s).1
  · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    have h := mul_le_mul_of_nonneg_right (hlam1 n) (hxh.1 s).1
    linarith [(hxh.1 s).2]
  · exact mul_nonneg (hlam0 n) (hxh.2.1 f).1
  · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    have h := mul_le_mul_of_nonneg_right (hlam1 n) (hxh.2.1 f).1
    linarith [(hxh.2.1 f).2]
  · rw [E.hhSpend_smul]
    by_cases hs : E.hhSpend (q n) xh d ≤ 0
    · have h1 := mul_nonpos_of_nonneg_of_nonpos (hlam0 n) hs
      linarith [hpos (q n) d]
    · push Not at hs
      have hle : lam n ≤ sc n d := Finset.inf'_le (sc n) (Finset.mem_univ d)
      have h1 := mul_le_mul_of_nonneg_right hle hs.le
      exact h1.trans (scale_mul_le _ _ (hpos (q n) d))
  · have hlam_tend : Tendsto lam atTop (𝓝 1) := by
      refine tendsto_finset_inf' Finset.univ Finset.univ_nonempty sc (fun d _ => ?_)
      have hWc : Continuous (fun e : Env I J F D G => E.Wbase i e.1 e.2.1 e.2.2.1 e.2.2.2 d) :=
        E.continuous_Wbase i
          (fun e : Env I J F D G => e.1) continuous_fst
          (fun e => e.2.1) (continuous_fst.comp continuous_snd)
          (fun e => e.2.2.1) (continuous_fst.comp (continuous_snd.comp continuous_snd))
          (fun e => e.2.2.2) (continuous_snd.comp (continuous_snd.comp continuous_snd)) d
      have hW' : Tendsto (fun n => E.Wbase i (q n).1 (q n).2.1 (q n).2.2.1 (q n).2.2.2 d)
          atTop (𝓝 (E.Wbase i env.1 env.2.1 env.2.2.1 env.2.2.2 d)) :=
        (hWc.tendsto env).comp hq
      have hSc : Continuous (fun e : Env I J F D G => E.hhSpend e xh d) := by
        unfold hhSpend
        have hpg : Continuous (fun e : Env I J F D G => pg (retrFin E.d₀ e.1)) :=
          continuous_pg.comp ((retrFin_continuous E.d₀).comp continuous_fst)
        by_cases hd : d = E.d₀
        · simp only [hd, ite_true]
          have h1 : Continuous (fun e : Env I J F D G => vd (pg (retrFin E.d₀ e.1)) E.d₀ xh.1) :=
            (vd_continuous E.d₀).comp (hpg.prodMk continuous_const)
          have h2 : Continuous (fun e : Env I J F D G =>
              ∑ f, E.qFund e.1 (e.2.2.2 f) * xh.2 f) :=
            continuous_finsetSum _ (fun f _ =>
              (E.continuous_qFund (fun e : Env I J F D G => e.1) continuous_fst
                (fun e => e.2.2.2 f)
                ((continuous_apply f).comp (continuous_snd.comp
                  (continuous_snd.comp continuous_snd)))).mul continuous_const)
          exact h1.add h2
        · simp only [hd, ite_false]
          have h1 : Continuous (fun e : Env I J F D G => vd (pg (retrFin E.d₀ e.1)) d xh.1) :=
            (vd_continuous d).comp (hpg.prodMk continuous_const)
          have h2 : Continuous (fun e : Env I J F D G =>
              ∑ f, xh.2 f * E.fundDiv f e.1 e.2.2.1 (e.2.2.2 f) d) :=
            continuous_finsetSum _ (fun f _ =>
              continuous_const.mul (E.continuous_fundDiv f
                (fun e : Env I J F D G => e.1) continuous_fst
                (fun e => e.2.2.1) (continuous_fst.comp (continuous_snd.comp continuous_snd))
                (fun e => e.2.2.2 f)
                ((continuous_apply f).comp (continuous_snd.comp
                  (continuous_snd.comp continuous_snd))) d))
          exact h1.sub h2
      have hS' : Tendsto (fun n => E.hhSpend (q n) xh d) atTop (𝓝 (E.hhSpend env xh d)) :=
        (hSc.tendsto env).comp hq
      have hmax : max (E.hhSpend env xh d) (E.Wbase i env.1 env.2.1 env.2.2.1 env.2.2.2 d)
          = E.Wbase i env.1 env.2.1 env.2.2.1 env.2.2.2 d := max_eq_right (hxh.2.2 d)
      have h := hW'.div (hS'.max hW') (by rw [hmax]; exact (hpos env d).ne')
      rwa [hmax, div_self (hpos env d).ne'] at h
    have h1 : Tendsto (fun n => (lam n • xh).1) atTop (𝓝 xh.1) :=
      tendsto_pi_nhds.2 (fun s => by
        have h := hlam_tend.mul (tendsto_const_nhds (x := xh.1 s))
        rwa [one_mul] at h)
    have h2 : Tendsto (fun n => (lam n • xh).2) atTop (𝓝 xh.2) :=
      tendsto_pi_nhds.2 (fun f => by
        have h := hlam_tend.mul (tendsto_const_nhds (x := xh.2 f))
        rwa [one_mul] at h)
    exact h1.prodMk_nhds h2

/-- Optimal consumption and fund holdings of household `i`. -/
def hhDem (i : I) (env : Env I J F D G) : Set ((D × G → ℝ) × (F → ℝ)) :=
  argmax (fun pr : Env I J F D G × ((D × G → ℝ) × (F → ℝ)) => E.U i pr.2.1) (E.bud i) env

omit [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
theorem hhDem_closed (i : I) :
    IsClosed {pr : Env I J F D G × ((D × G → ℝ) × (F → ℝ)) | pr.2 ∈ E.hhDem i pr.1} :=
  argmax_closedGraph _ ((E.U_cont i).comp (continuous_fst.comp continuous_snd)) _
    (E.bud_closed i) (E.bud_lhc i)

omit [Nonempty I] [Nonempty J] [DecidableEq G] [DecidableEq J] in
theorem hhDem_nonempty (i : I) (env : Env I J F D G) : (E.hhDem i env).Nonempty := by
  have hcl : IsClosed (E.bud i env) :=
    (E.bud_closed i).preimage (Continuous.prodMk (continuous_const (y := env)) continuous_id)
  have hbox : IsCompact ((Set.pi Set.univ (fun _ : D × G => Set.Icc (0 : ℝ) E.M)) ×ˢ
      (Set.pi Set.univ (fun _ : F => Set.Icc (0 : ℝ) E.Mh))) :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).prod (isCompact_univ_pi (fun _ => isCompact_Icc))
  have hcmp : IsCompact (E.bud i env) :=
    hbox.of_isClosed_subset hcl (fun xh hxh => ⟨fun s _ => hxh.1 s, fun f _ => hxh.2.1 f⟩)
  have hne : (E.bud i env).Nonempty := by
    refine ⟨0, fun _ => ⟨le_rfl, E.M_nonneg⟩, fun _ => ⟨le_rfl, E.Mh_nonneg⟩, fun d => ?_⟩
    have h0 : E.hhSpend env 0 d = 0 := by unfold hhSpend; split_ifs <;> simp [vd]
    rw [h0]
    exact (E.Wbase_pos i env.1 env.2.1 env.2.2.1 env.2.2.2 d).le
  exact argmax_nonempty _ _ env hcmp hne ((E.U_cont i).comp continuous_fst)

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem hhDem_convex (i : I) (env : Env I J F D G) : Convex ℝ (E.hhDem i env) := by
  apply argmax_convex
  intro r a ha b hb α β hα hβ hαβ
  have hM : α * E.M + β * E.M = E.M := by rw [← add_mul, hαβ, one_mul]
  have hMh : α * E.Mh + β * E.Mh = E.Mh := by rw [← add_mul, hαβ, one_mul]
  refine ⟨⟨fun s => ⟨?_, ?_⟩, fun f => ⟨?_, ?_⟩, fun d => ?_⟩, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(ha.1.1 s).1, (hb.1.1 s).1]
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(ha.1.1 s).2, (hb.1.1 s).2]
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(ha.1.2.1 f).1, (hb.1.2.1 f).1]
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(ha.1.2.1 f).2, (hb.1.2.1 f).2]
  · rw [E.hhSpend_lin]
    have h1 := mul_le_mul_of_nonneg_left (ha.1.2.2 d) hα
    have h2 := mul_le_mul_of_nonneg_left (hb.1.2.2 d) hβ
    have hW : α * E.Wbase i env.1 env.2.1 env.2.2.1 env.2.2.2 d
        + β * E.Wbase i env.1 env.2.1 env.2.2.1 env.2.2.2 d
        = E.Wbase i env.1 env.2.1 env.2.2.1 env.2.2.2 d := by rw [← add_mul, hαβ, one_mul]
    linarith
  · exact (E.U_qc i r ⟨Set.mem_univ a.1, ha.2⟩ ⟨Set.mem_univ b.1, hb.2⟩ hα hβ hαβ).2

/-! ### Simultaneous fixed-point correspondence and equilibrium existence -/

/-- Compact convex product box for all allocations `(x, h, y, u)`. -/
def KBox : Set (Alloc I J F D G) :=
  (Set.pi Set.univ (fun _ : I => Set.pi Set.univ (fun _ : D × G => Set.Icc (0 : ℝ) E.M))) ×ˢ
  (Set.pi Set.univ (fun _ : I => Set.pi Set.univ (fun _ : F => Set.Icc (0 : ℝ) E.Mh))) ×ˢ
  (Set.pi Set.univ (fun j : J => E.Y j)) ×ˢ
  (Set.pi Set.univ (fun f : F => E.fundBox f))

omit [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq G] [DecidableEq J] in
theorem KBox_compact : IsCompact E.KBox :=
  (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))).prod
    ((isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))).prod
      ((isCompact_univ_pi (fun j => E.Y_compact j)).prod
        (isCompact_univ_pi (fun f => E.fundBox_compact f))))

omit [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq G] [DecidableEq J] in
theorem KBox_convex : Convex ℝ E.KBox :=
  (convex_pi (fun _ _ => convex_pi (fun _ _ => convex_Icc (0 : ℝ) E.M))).prod
    ((convex_pi (fun _ _ => convex_pi (fun _ _ => convex_Icc (0 : ℝ) E.Mh))).prod
      ((convex_pi (fun j _ => E.Y_convex j)).prod
        (convex_pi (fun f _ => E.fundBox_convex f))))

omit [Nonempty I] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem KBox_nonempty : E.KBox.Nonempty :=
  ⟨(0, 0, 0, fun f => E.fundSlater f),
    fun _ _ _ _ => ⟨le_rfl, E.M_nonneg⟩,
    fun _ _ _ _ => ⟨le_rfl, E.Mh_nonneg⟩,
    fun j _ => E.Y_zero j,
    fun f _ => E.fundFeas_sub_box f (fun _ => 0) (E.fundSlater_mem f (fun _ => 0))⟩

/-- Joint best-response correspondence of households, enterprises, and funds. -/
def Γ (z : (((D × G) ⊕ J) → ℝ) × Alloc I J F D G) : Set (Alloc I J F D G) :=
  {a | (∀ i, (a.1 i, a.2.1 i) ∈ E.hhDem i (z.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2)) ∧
       (∀ j, a.2.2.1 j ∈ supply (E.Y j) (pg (retrFin E.d₀ z.1))) ∧
       (∀ f, a.2.2.2 f ∈ E.fundDem f (z.1, z.2.2.2.1))}

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem Γ_sub (z : (((D × G) ⊕ J) → ℝ) × Alloc I J F D G) : E.Γ z ⊆ E.KBox := by
  intro a ha
  exact ⟨fun i _ s _ => (ha.1 i).1.1 s,
    fun i _ f _ => (ha.1 i).1.2.1 f,
    fun j _ => (ha.2.1 j).1,
    fun f _ => E.fundDem_sub f _ (ha.2.2 f)⟩

omit [Nonempty I] [Nonempty J] [Nonempty F] [DecidableEq G] [DecidableEq J] in
theorem Γ_convex (z : (((D × G) ⊕ J) → ℝ) × Alloc I J F D G) : Convex ℝ (E.Γ z) := by
  intro a ha b hb α β hα hβ hαβ
  refine ⟨fun i => ?_, fun j => ?_, fun f => ?_⟩
  · have h := E.hhDem_convex i _ (ha.1 i) (hb.1 i) hα hβ hαβ
    exact h
  · exact supply_convex (E.Y j) (E.Y_convex j) _ (ha.2.1 j) (hb.2.1 j) hα hβ hαβ
  · exact E.fundDem_convex f _ (ha.2.2 f) (hb.2.2 f) hα hβ hαβ

omit [Nonempty I] [DecidableEq G] [DecidableEq J] in
theorem Γ_nonempty (z : (((D × G) ⊕ J) → ℝ) × Alloc I J F D G) : (E.Γ z).Nonempty := by
  let xh : I → (D × G → ℝ) × (F → ℝ) := fun i =>
    (E.hhDem_nonempty i (z.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2)).some
  let y : J → D × G → ℝ := fun j =>
    (supply_nonempty (E.Y j) (E.Y_compact j) ⟨0, E.Y_zero j⟩ (pg (retrFin E.d₀ z.1))).some
  let u : F → FundPlan J D G := fun f =>
    (E.fundDem_nonempty f (z.1, z.2.2.2.1)).some
  refine ⟨(fun i => (xh i).1, fun i => (xh i).2, y, u),
    fun i => (E.hhDem_nonempty i (z.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2)).some_mem,
    fun j => (supply_nonempty (E.Y j) (E.Y_compact j) ⟨0, E.Y_zero j⟩ (pg (retrFin E.d₀ z.1))).some_mem,
    fun f => (E.fundDem_nonempty f (z.1, z.2.2.2.1)).some_mem⟩

omit [Nonempty I] [DecidableEq G] [DecidableEq J] in
theorem Γ_closed :
    IsClosed {w : ((((D × G) ⊕ J) → ℝ) × Alloc I J F D G) × Alloc I J F D G | w.2 ∈ E.Γ w.1} := by
  have h1 : IsClosed {w : ((((D × G) ⊕ J) → ℝ) × Alloc I J F D G) × Alloc I J F D G |
      ∀ i, (w.2.1 i, w.2.2.1 i) ∈ E.hhDem i (w.1.1, w.1.2.2.1, w.1.2.2.2.1, w.1.2.2.2.2)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter (fun i => ?_)
    have hf : Continuous (fun w : ((((D × G) ⊕ J) → ℝ) × Alloc I J F D G) × Alloc I J F D G =>
        ((w.1.1, w.1.2.2.1, w.1.2.2.2.1, w.1.2.2.2.2), (w.2.1 i, w.2.2.1 i))) :=
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
          ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
              (continuous_snd.comp continuous_fst)))).prodMk
            (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
              (continuous_snd.comp continuous_fst))))))).prodMk
        (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).prodMk
          ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))
    exact (E.hhDem_closed i).preimage hf
  have h2 : IsClosed {w : ((((D × G) ⊕ J) → ℝ) × Alloc I J F D G) × Alloc I J F D G |
      ∀ j, w.2.2.2.1 j ∈ supply (E.Y j) (pg (retrFin E.d₀ w.1.1))} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter (fun j => ?_)
    have hf : Continuous (fun w : ((((D × G) ⊕ J) → ℝ) × Alloc I J F D G) × Alloc I J F D G =>
        (pg (retrFin E.d₀ w.1.1), w.2.2.2.1 j)) :=
      (continuous_pg.comp ((retrFin_continuous E.d₀).comp (continuous_fst.comp continuous_fst))).prodMk
        ((continuous_apply j).comp (continuous_fst.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    exact (supply_closedGraph (E.Y j) (E.Y_compact j).isClosed).preimage hf
  have h3 : IsClosed {w : ((((D × G) ⊕ J) → ℝ) × Alloc I J F D G) × Alloc I J F D G |
      ∀ f, w.2.2.2.2 f ∈ E.fundDem f (w.1.1, w.1.2.2.2.1)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter (fun f => ?_)
    have hf : Continuous (fun w : ((((D × G) ⊕ J) → ℝ) × Alloc I J F D G) × Alloc I J F D G =>
        ((w.1.1, w.1.2.2.2.1), w.2.2.2.2 f)) :=
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
          (continuous_snd.comp continuous_fst))))).prodMk
        ((continuous_apply f).comp (continuous_snd.comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    exact (E.fundDem_closed f).preimage hf
  exact h1.inter (h2.inter h3)

omit [Nonempty I] in
/-- **Bounded integrated equilibrium:** existence on `[0, M] × [0, Mh]` via `joint_gnd`. -/
theorem integrated_bounded :
    ∃ pv ∈ PFin D G J E.d₀, ∃ x : I → D × G → ℝ, ∃ h : I → F → ℝ,
      ∃ y : J → D × G → ℝ, ∃ u : F → FundPlan J D G,
      let p := pg pv
      let v := ve pv
      let H : F → ℝ := fun f => ∑ i, h i f
      let q : F → ℝ := fun f =>
        (∑ j, v j * (u f).1 j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)
      let honP : F → D → ℝ := fun f d => (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
      let falL : F → D → ℝ := fun f d => E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)
      let divF : F → D → ℝ := fun f d =>
        (∑ j, (u f).1 j * vd p d (y j)) + (val (blockD pv d) ((u f).2.1 d) - honP f d - falL f d)
      -- Enterprises optimal
      (∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
      -- Funds optimal
      (∀ f, u f ∈ E.fundFeas f pv ∧ ∀ u' ∈ E.fundFeas f pv, E.fundObj f pv y u' ≤ E.fundObj f pv y (u f)) ∧
      -- Households optimal on bounded sets
      (∀ i, (∀ s, 0 ≤ x i s ∧ x i s ≤ E.M) ∧ (∀ f, 0 ≤ h i f ∧ h i f ≤ E.Mh) ∧
        (vd p E.d₀ (x i) + ∑ f, q f * h i f
          ≤ vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))) ∧
        (∀ d, d ≠ E.d₀ → vd p d (x i)
          ≤ vd p d (E.ω i) + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d)) ∧
        (∀ (x' : D × G → ℝ) (h' : F → ℝ),
          (∀ s, 0 ≤ x' s ∧ x' s ≤ E.M) → (∀ f, 0 ≤ h' f ∧ h' f ≤ E.Mh) →
          (vd p E.d₀ x' + ∑ f, q f * h' f
            ≤ vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))) →
          (∀ d, d ≠ E.d₀ → vd p d x'
            ≤ vd p d (E.ω i) + ∑ f, (H f * E.γ i f d * honP f d + h' f * divF f d)) →
          E.U i x' ≤ E.U i (x i))) ∧
      -- Market clearing at date d₀ (goods + enterprise ownership) and every later date d
      (∀ g, (∑ i, x i (E.d₀, g)) + (∑ f, H f * ∑ d ∈ E.laterDates, (u f).2.1 d g)
        ≤ (∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g)) ∧
      (∀ j, ∑ f, H f * (u f).1 j ≤ 1) ∧
      (∀ d, d ≠ E.d₀ → ∀ g, ∑ i, x i (d, g)
        ≤ (∑ i, E.ω i (d, g)) + (∑ j, y j (d, g)) + ∑ f, H f * (u f).2.1 d g) := by
  obtain ⟨pv, hpv, a, ha, hmax⟩ := joint_gnd (PFin D G J E.d₀) (PFin_convex E.d₀)
    (PFin_compact E.d₀) (PFin_nonempty E.d₀) E.KBox E.KBox_convex E.KBox_compact E.KBox_nonempty
    E.net E.net_continuous E.Γ E.Γ_sub E.Γ_convex E.Γ_nonempty E.Γ_closed
  have hret : retrFin E.d₀ pv = pv := retrFin_fix E.d₀ pv hpv
  obtain ⟨hx, hy, hu⟩ := ha
  set x := a.1
  set h := a.2.1
  set y := a.2.2.1
  set u := a.2.2.2
  have hy_opt : ∀ j, y j ∈ E.Y j ∧ ∀ y' ∈ E.Y j, val (pg pv) y' ≤ val (pg pv) (y j) := fun j => by
    have h1 := hy j
    rw [hret] at h1
    exact h1
  have hop_nn : ∀ j d, d ≠ E.d₀ → 0 ≤ vd (pg pv) d (y j) := fun j d hd =>
    E.op_val_nonneg hpv (hy_opt j).1 (hy_opt j).2 hd
  have hcl : ∀ j, E.cl₀ j (y j) = block (y j) E.d₀ := fun j => E.cl₀_eq j (y j) (hy_opt j).1
  have hH_eq : ∀ f, fundScale h f = ∑ i, h i f := fun f =>
    Finset.sum_congr rfl (fun i _ => max_eq_left ((hx i).1.2.1 f).1)
  have hq_eq : ∀ f, E.qFund pv (u f)
      = (∑ j, ve pv j * (u f).1 j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d) := by
    intro f
    unfold qFund
    rw [hret]
    congr 1
    · exact Finset.sum_congr rfl (fun j _ => by rw [max_eq_left ((hu f).1.1 j)])
    · exact Finset.sum_congr rfl (fun d _ => congrArg (val _) (funext (fun g =>
        max_eq_left ((hu f).1.2.1 d g))))
  have hhon_eq : ∀ f d, E.honPay f pv (u f).2.2 d
      = (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d) := by
    intro f d
    unfold honPay
    have hb := E.βe_bounds f (u f).2.2 (hu f).1.2.2.2.1
    rw [hret, clamp01_eq hb.1 hb.2]
  have hfal_eq : ∀ f d, E.falseLeak f pv (u f).2.2 d
      = E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d) := by
    intro f d
    unfold falseLeak
    have ha' := E.αe_bounds f (u f).2.2 (hu f).1.2.2.2.1
    rw [hret, clamp01_eq ha'.1 ha'.2]
  have hres_cov : ∀ f d, d ≠ E.d₀ →
      E.honPay f pv (u f).2.2 d + E.falseLeak f pv (u f).2.2 d ≤ val (blockD pv d) ((u f).2.1 d) := by
    intro f d hd
    have hmem : d ∈ E.laterDates := E.mem_laterDates.2 hd
    have hrr := (hu f).1.2.2.2.2.2.2 d hmem
    unfold resRes at hrr
    rw [hret] at hrr
    rw [hhon_eq f d, hfal_eq f d]
    have hβ0 := (E.βe_bounds f (u f).2.2 (hu f).1.2.2.2.1).1
    have hLh0 : 0 ≤ val (blockD pv d) (E.Lhon f d) :=
      Finset.sum_nonneg (fun g _ => mul_nonneg ((hpv.2 d hd).1 g) (E.Lhon_nonneg f d g))
    nlinarith
  have hdiv_eq : ∀ f d, d ≠ E.d₀ → E.fundDiv f pv y (u f) d
      = (∑ j, (u f).1 j * vd (pg pv) d (y j))
        + (val (blockD pv d) ((u f).2.1 d)
          - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
          - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)) := by
    intro f d hd
    unfold fundDiv resSurplus
    rw [hret]
    congr 1
    · exact Finset.sum_congr rfl (fun j _ => by
        rw [max_eq_left ((hu f).1.1 j), max_eq_left (hop_nn j d hd)])
    · have hc := hres_cov f d hd
      rw [max_eq_left (by linarith), hhon_eq f d, hfal_eq f d]
  have hW0_eq : ∀ i, E.W0 i pv y
      = vd (pg pv) E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (ve pv j + vd (pg pv) E.d₀ (y j)) := by
    intro i
    unfold W0
    rw [hret]
    have h1 : val (blockD pv E.d₀) (block (E.ω i) E.d₀) = vd (pg pv) E.d₀ (E.ω i) := rfl
    rw [h1]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by rw [hcl j]; rfl)
  have hWd_eq : ∀ i d, E.Wd i pv h u d
      = vd (pg pv) d (E.ω i) +
        ∑ f, (∑ k, h k f) * E.γ i f d * ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)) := by
    intro i d
    unfold Wd
    rw [hret]
    have h1 : val (blockD pv d) (block (E.ω i) d) = vd (pg pv) d (E.ω i) := rfl
    rw [h1]
    congr 1
    exact Finset.sum_congr rfl (fun f _ => by rw [hH_eq f, hhon_eq f d])
  have hbud0 : ∀ i, vd (pg pv) E.d₀ (x i)
        + ∑ f, ((∑ j, ve pv j * (u f).1 j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * h i f
      ≤ vd (pg pv) E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (ve pv j + vd (pg pv) E.d₀ (y j)) := by
    intro i
    have hb := (hx i).1.2.2 E.d₀
    unfold hhSpend Wbase at hb
    simp only [ite_true] at hb
    rw [hret, hW0_eq i] at hb
    have hq' : ∑ f, E.qFund pv (u f) * h i f
        = ∑ f, ((∑ j, ve pv j * (u f).1 j)
          + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * h i f :=
      Finset.sum_congr rfl (fun f _ => by rw [hq_eq f])
    linarith
  have hbudD : ∀ i d, d ≠ E.d₀ → vd (pg pv) d (x i)
      ≤ vd (pg pv) d (E.ω i) +
        ∑ f, ((∑ k, h k f) * E.γ i f d * ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))
          + h i f * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
            + (val (blockD pv d) ((u f).2.1 d)
              - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
              - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)))) := by
    intro i d hd
    have hb := (hx i).1.2.2 d
    unfold hhSpend Wbase at hb
    simp only [hd, ite_false] at hb
    rw [hret, hWd_eq i d] at hb
    have hd' : ∑ f, h i f * E.fundDiv f pv y (u f) d
        = ∑ f, h i f * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
            + (val (blockD pv d) ((u f).2.1 d)
              - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
              - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d))) :=
      Finset.sum_congr rfl (fun f _ => by rw [hdiv_eq f d hd])
    rw [hd'] at hb
    rw [Finset.sum_add_distrib]
    linarith
  -- Step 1: Date-d₀ Walras's law (goods at d₀ + enterprise ownership)
  have hwal0 : vd0 E.d₀ pv (E.net a) ≤ 0 := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hbud0 i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hθ : ∑ i, ∑ j, E.θ₀ i j * (ve pv j + vd (pg pv) E.d₀ (y j))
        = (∑ j, ve pv j) + ∑ j, vd (pg pv) E.d₀ (y j) := by
      rw [Finset.sum_comm]
      have h1 : ∀ j, ∑ i, E.θ₀ i j * (ve pv j + vd (pg pv) E.d₀ (y j))
          = ve pv j + vd (pg pv) E.d₀ (y j) := fun j => by
        rw [← Finset.sum_mul, E.θ₀_sum j, one_mul]
      rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib]
    have hfh : ∑ i, ∑ f, ((∑ j, ve pv j * (u f).1 j)
          + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * h i f
        = (∑ j, ve pv j * ∑ f, (∑ i, h i f) * (u f).1 j)
          + ∑ g, pv (Sum.inl (E.d₀, g)) *
            ∑ f, (∑ i, h i f) * ∑ d ∈ E.laterDates, (u f).2.1 d g := by
      rw [Finset.sum_comm]
      have hf1 : ∀ f, ∑ i, ((∑ j, ve pv j * (u f).1 j)
            + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * h i f
          = ((∑ j, ve pv j * (u f).1 j)
            + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * ∑ i, h i f := fun f => by
        rw [← Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun f _ => hf1 f)]
      simp only [add_mul, Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun f _ => by rw [← Finset.mul_sum]; ring)
      · have hr1 : ∀ f, (∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * ∑ i, h i f
            = ∑ g, pv (Sum.inl (E.d₀, g)) * ((∑ i, h i f) * ∑ d ∈ E.laterDates, (u f).2.1 d g) := by
          intro f
          unfold val blockD
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [← Finset.mul_sum]
          ring
        rw [Finset.sum_congr rfl (fun f _ => hr1 f), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [Finset.mul_sum]
    have hvd0 : vd0 E.d₀ pv (E.net a)
        = (∑ i, vd (pg pv) E.d₀ (x i))
          + (∑ g, pv (Sum.inl (E.d₀, g)) *
              ∑ f, (∑ i, h i f) * ∑ d ∈ E.laterDates, (u f).2.1 d g)
          - (∑ i, vd (pg pv) E.d₀ (E.ω i)) - (∑ j, vd (pg pv) E.d₀ (y j))
          + (∑ j, ve pv j * ∑ f, (∑ i, h i f) * (u f).1 j) - ∑ j, ve pv j := by
      unfold vd0 net vd pg ve
      simp only [ite_true, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_one]
      have hx' : ∑ g, pv (Sum.inl (E.d₀, g)) * ∑ i, x i (E.d₀, g)
          = ∑ i, ∑ g, pv (Sum.inl (E.d₀, g)) * x i (E.d₀, g) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
      have hω' : ∑ g, pv (Sum.inl (E.d₀, g)) * ∑ i, E.ω i (E.d₀, g)
          = ∑ i, ∑ g, pv (Sum.inl (E.d₀, g)) * E.ω i (E.d₀, g) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
      have hy' : ∑ g, pv (Sum.inl (E.d₀, g)) * ∑ j, y j (E.d₀, g)
          = ∑ j, ∑ g, pv (Sum.inl (E.d₀, g)) * y j (E.d₀, g) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
      rw [hx', hω', hy']
      ring
    linarith
  -- Step 2: Date-d₀ clearing for goods and enterprise ownership
  have hclear0G : ∀ g, (∑ i, x i (E.d₀, g))
        + (∑ f, (∑ i, h i f) * ∑ d ∈ E.laterDates, (u f).2.1 d g)
      ≤ (∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g) := by
    intro g
    have hb := hmax (bump0G E.d₀ pv g) (bump0G_mem E.d₀ pv hpv g)
    rw [bump0G_sum] at hb
    have hnet : E.net a (Sum.inl (E.d₀, g)) ≤ 0 := by linarith
    unfold net at hnet
    simp only [ite_true] at hnet
    linarith
  have hclear0J : ∀ j, ∑ f, (∑ i, h i f) * (u f).1 j ≤ 1 := by
    intro j
    have hb := hmax (bump0J E.d₀ pv j) (bump0J_mem E.d₀ pv hpv j)
    rw [bump0J_sum] at hb
    have hnet : E.net a (Sum.inr j) ≤ 0 := by linarith
    unfold net at hnet
    linarith
  -- Step 3: Later-date Walras's law (using enterprise ownership clearing + op_val_nonneg)
  have hwalD : ∀ d, d ≠ E.d₀ → vdD pv (E.net a) d ≤ 0 := by
    intro d hd
    have hsum := Finset.sum_le_sum (fun i _ => hbudD i d hd)
    rw [Finset.sum_add_distrib] at hsum
    have hfund_sum : ∑ i, ∑ f,
          ((∑ k, h k f) * E.γ i f d * ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))
            + h i f * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
              + (val (blockD pv d) ((u f).2.1 d)
                - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
                - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d))))
        ≤ (∑ j, vd (pg pv) d (y j))
          + ∑ f, (∑ i, h i f) * val (blockD pv d) ((u f).2.1 d) := by
      rw [Finset.sum_comm]
      have hperF : ∀ f, ∑ i,
            ((∑ k, h k f) * E.γ i f d * ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))
              + h i f * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
                + (val (blockD pv d) ((u f).2.1 d)
                  - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
                  - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d))))
          = (∑ k, h k f) * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
              + val (blockD pv d) ((u f).2.1 d)
              - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)) := by
        intro f
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        have hγ : ∑ i, (∑ k, h k f) * E.γ i f d *
              ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))
            = (∑ k, h k f) * ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)) := by
          have hrw : ∀ i, (∑ k, h k f) * E.γ i f d *
                ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))
              = E.γ i f d * ((∑ k, h k f) *
                ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))) := fun i => by ring
          rw [Finset.sum_congr rfl (fun i _ => hrw i), ← Finset.sum_mul, E.γ_sum f d, one_mul]
        rw [hγ]
        ring
      rw [Finset.sum_congr rfl (fun f _ => hperF f)]
      have hdrop : ∑ f, (∑ k, h k f) * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
            + val (blockD pv d) ((u f).2.1 d)
            - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d))
          ≤ ∑ f, (∑ k, h k f) * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
            + val (blockD pv d) ((u f).2.1 d)) := by
        refine Finset.sum_le_sum (fun f _ => ?_)
        have hH0 : 0 ≤ ∑ k, h k f := Finset.sum_nonneg (fun k _ => ((hx k).1.2.1 f).1)
        have hfl0 : 0 ≤ E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d) := by
          rw [← hfal_eq f d]; exact E.falseLeak_nonneg f pv (u f).2.2 hd
        nlinarith
      have hrearr : ∑ f, (∑ k, h k f) * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
            + val (blockD pv d) ((u f).2.1 d))
          = (∑ j, (∑ f, (∑ k, h k f) * (u f).1 j) * vd (pg pv) d (y j))
            + ∑ f, (∑ k, h k f) * val (blockD pv d) ((u f).2.1 d) := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun f _ => by ring)
      have hcap : ∑ j, (∑ f, (∑ k, h k f) * (u f).1 j) * vd (pg pv) d (y j)
          ≤ ∑ j, vd (pg pv) d (y j) :=
        Finset.sum_le_sum (fun j _ => by
          have h1 := mul_le_mul_of_nonneg_right (hclear0J j) (hop_nn j d hd)
          rwa [one_mul] at h1)
      linarith
    have hvdD : vdD pv (E.net a) d
        = (∑ i, vd (pg pv) d (x i)) - (∑ i, vd (pg pv) d (E.ω i))
          - (∑ j, vd (pg pv) d (y j)) - ∑ f, (∑ i, h i f) * val (blockD pv d) ((u f).2.1 d) := by
      unfold vdD net vd pg val blockD
      simp only [hd, ite_false, mul_sub, Finset.sum_sub_distrib]
      have hx' : ∑ g, pv (Sum.inl (d, g)) * ∑ i, x i (d, g)
          = ∑ i, ∑ g, pv (Sum.inl (d, g)) * x i (d, g) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
      have hω' : ∑ g, pv (Sum.inl (d, g)) * ∑ i, E.ω i (d, g)
          = ∑ i, ∑ g, pv (Sum.inl (d, g)) * E.ω i (d, g) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
      have hy' : ∑ g, pv (Sum.inl (d, g)) * ∑ j, y j (d, g)
          = ∑ j, ∑ g, pv (Sum.inl (d, g)) * y j (d, g) := by
        simp only [Finset.mul_sum]; exact Finset.sum_comm
      have hr' : ∑ g, pv (Sum.inl (d, g)) * ∑ f, (∑ i, h i f) * (u f).2.1 d g
          = ∑ f, (∑ i, h i f) * ∑ g, pv (Sum.inl (d, g)) * (u f).2.1 d g := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun g _ => by ring))
      rw [hx', hω', hy', hr']
    linarith
  -- Step 4: Later-date goods clearing
  have hclearD : ∀ d, d ≠ E.d₀ → ∀ g, ∑ i, x i (d, g)
      ≤ (∑ i, E.ω i (d, g)) + (∑ j, y j (d, g)) + ∑ f, (∑ i, h i f) * (u f).2.1 d g := by
    intro d hd g
    have hb := hmax (bumpD pv d g) (bumpD_mem E.d₀ pv hpv hd g)
    rw [bumpD_sum] at hb
    have hnet : E.net a (Sum.inl (d, g)) ≤ 0 := by linarith [hwalD d hd]
    unfold net at hnet
    simp only [hd, ite_false] at hnet
    linarith
  refine ⟨pv, hpv, x, h, y, u, hy_opt, hu, fun i => ⟨(hx i).1.1, (hx i).1.2.1, hbud0 i, hbudD i,
    fun x' h' hx' hh' hb0 hbD => ?_⟩, hclear0G, hclear0J, hclearD⟩
  refine (hx i).2 (x', h') ⟨hx', hh', fun d => ?_⟩
  unfold hhSpend Wbase
  by_cases hd : d = E.d₀
  · subst hd
    simp only [ite_true]
    rw [hret, hW0_eq i]
    have hq' : ∑ f, E.qFund pv (u f) * h' f
        = ∑ f, ((∑ j, ve pv j * (u f).1 j)
          + ∑ d' ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d')) * h' f :=
      Finset.sum_congr rfl (fun f _ => by rw [hq_eq f])
    linarith
  · simp only [hd, ite_false]
    rw [hret, hWd_eq i d]
    have hd' : ∑ f, h' f * E.fundDiv f pv y (u f) d
        = ∑ f, h' f * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
            + (val (blockD pv d) ((u f).2.1 d)
              - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
              - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d))) :=
      Finset.sum_congr rfl (fun f _ => by rw [hdiv_eq f d hd])
    have hbD' := hbD d hd
    rw [Finset.sum_add_distrib] at hbD'
    linarith

omit [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq G] [DecidableEq J] in
/-- A priori uniform bounds on attainable fund holdings and consumption, independent of `M, Mh`. -/
theorem exists_bounds :
    ∃ M' Mh' : ℝ, 0 ≤ M' ∧ 0 ≤ Mh' ∧
      ∀ (y : J → D × G → ℝ), (∀ j, y j ∈ E.Y j) →
        (∀ f, ((Fintype.card J : ℝ) + ∑ g, ((∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g)))
          / E.K f + 1 ≤ Mh') ∧
        (∀ s, (∑ i, E.ω i s) + (∑ j, y j s)
          + (Fintype.card F : ℝ) *
            ((Fintype.card J : ℝ) + ∑ g, ((∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g)))
          + 1 ≤ M') := by
  have hB : ∀ j, ∃ R : ℝ, ∀ y ∈ E.Y j, ‖y‖ ≤ R :=
    fun j => (E.Y_compact j).isBounded.exists_norm_le
  choose R hR using hB
  have hR0 : ∀ j, 0 ≤ R j := fun j => by
    have h := hR j 0 (E.Y_zero j)
    rwa [norm_zero] at h
  let B0 : ℝ := (∑ g, ∑ i, E.ω i (E.d₀, g)) + (Fintype.card G : ℝ) * (∑ j, R j)
  let Ball : ℝ := (∑ i, ∑ s, E.ω i s) + ∑ j, R j
  have hB0_nn : 0 ≤ B0 := add_nonneg
    (Finset.sum_nonneg (fun g _ => Finset.sum_nonneg (fun i _ => (E.ω_pos i (E.d₀, g)).le)))
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun j _ => hR0 j)))
  have hBall_nn : 0 ≤ Ball := add_nonneg
    (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun s _ => (E.ω_pos i s).le)))
    (Finset.sum_nonneg (fun j _ => hR0 j))
  let Mh' : ℝ := (∑ f, ((Fintype.card J : ℝ) + B0) / E.K f) + 1
  let M' : ℝ := Ball + (Fintype.card F : ℝ) * ((Fintype.card J : ℝ) + B0) + 1
  have hMh0 : 0 ≤ Mh' := by
    have hs : 0 ≤ ∑ f, ((Fintype.card J : ℝ) + B0) / E.K f :=
      Finset.sum_nonneg (fun f _ => div_nonneg (by positivity) (E.K_pos f).le)
    linarith
  have hM0 : 0 ≤ M' := by positivity
  refine ⟨M', Mh', hM0, hMh0, fun y hy => ?_⟩
  have hy_le : ∀ j s, y j s ≤ R j := fun j s => by
    have a := norm_le_pi_norm (y j) s
    have b := hR j (y j) (hy j)
    have c := le_abs_self (y j s)
    rw [Real.norm_eq_abs] at a
    linarith
  have hsum0 : ∑ g, ((∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g)) ≤ B0 := by
    rw [Finset.sum_add_distrib]
    refine add_le_add le_rfl ?_
    have h1 : ∀ g : G, ∑ j, y j (E.d₀, g) ≤ ∑ j, R j := fun g =>
      Finset.sum_le_sum (fun j _ => hy_le j (E.d₀, g))
    calc ∑ g, ∑ j, y j (E.d₀, g) ≤ ∑ _ : G, ∑ j, R j := Finset.sum_le_sum (fun g _ => h1 g)
      _ = (Fintype.card G : ℝ) * ∑ j, R j := by simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨fun f => ?_, fun s => ?_⟩
  · have h1 : ((Fintype.card J : ℝ) + ∑ g, ((∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g))) / E.K f
        ≤ ((Fintype.card J : ℝ) + B0) / E.K f :=
      div_le_div_of_nonneg_right (by linarith) (E.K_pos f).le
    have h2 : ((Fintype.card J : ℝ) + B0) / E.K f
        ≤ ∑ f', ((Fintype.card J : ℝ) + B0) / E.K f' :=
      Finset.single_le_sum (f := fun f' => ((Fintype.card J : ℝ) + B0) / E.K f')
        (fun f' _ => div_nonneg (by positivity) (E.K_pos f').le) (Finset.mem_univ f)
    linarith
  · have h1 : ∑ i, E.ω i s ≤ ∑ i, ∑ s', E.ω i s' :=
      Finset.sum_le_sum (fun i _ =>
        Finset.single_le_sum (f := fun s' => E.ω i s') (fun s' _ => (E.ω_pos i s').le)
          (Finset.mem_univ s))
    have h2 : ∑ j, y j s ≤ ∑ j, R j := Finset.sum_le_sum (fun j _ => hy_le j s)
    have h3 : (Fintype.card F : ℝ) *
          ((Fintype.card J : ℝ) + ∑ g, ((∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g)))
        ≤ (Fintype.card F : ℝ) * ((Fintype.card J : ℝ) + B0) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith

omit [Nonempty I] in
/-- **Integrated ownership-based financial equilibrium.**
In one simultaneous equilibrium under a single endogenous price vector `(p, v) ∈ PFin`:
(1) enterprises produce optimally with non-negative operating-date value and Stage 832/841 returns;
(2) funds choose enterprise ownership `α`, physical reserves `r`, and evidence tests `σ` optimally,
    acquiring `A f j = H f * α f j` and holding reserves `R f d g = H f * r f d g` funded with
    exact equality by household contributions `B f = ∑ i, b i f`;
(3) reserves protect all evidence-certified claims at equilibrium prices, keeping owner dividends
    non-negative (no default);
(4) evidence tests deter false claims (`ClaimsIncentive.gain ≤ 0`) at equilibrium claim/stake
    values, set claimant payouts and owner dividends inside household budgets, and satisfy exact
    date-by-date fund accounting and the return equation for active funds;
(5) households choose consumption and voluntary contributions jointly over unbounded sets, and
    are strictly solvent at every date;
(6) all date-`d₀` goods, enterprise ownership, and later-date goods markets clear simultaneously. -/
theorem integrated_ownership_equilibrium
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x')) :
    ∃ pv ∈ PFin D G J E.d₀, ∃ x : I → D × G → ℝ, ∃ h : I → F → ℝ,
      ∃ y : J → D × G → ℝ, ∃ u : F → FundPlan J D G,
      let p := pg pv
      let v := ve pv
      let H : F → ℝ := fun f => ∑ i, h i f
      let A : F → J → ℝ := fun f j => H f * (u f).1 j
      let R : F → D → G → ℝ := fun f d g => H f * (u f).2.1 d g
      let q : F → ℝ := fun f =>
        (∑ j, v j * (u f).1 j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)
      let b : I → F → ℝ := fun i f => q f * h i f
      let B : F → ℝ := fun f => ∑ i, b i f
      let honP : F → D → ℝ := fun f d => (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
      let falL : F → D → ℝ := fun f d => E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)
      let divF : F → D → ℝ := fun f d =>
        (∑ j, (u f).1 j * vd p d (y j)) + (val (blockD pv d) ((u f).2.1 d) - honP f d - falL f d)
      -- (1) Enterprises produce optimally, with non-negative value and Stage 832/841 returns
      (∀ j, y j ∈ E.Y j ∧ (∀ y' ∈ E.Y j, val p y' ≤ val p (y j)) ∧
        0 ≤ val p (y j) ∧ (∀ d, d ≠ E.d₀ → 0 ≤ vd p d (y j)) ∧
        (0 < callV (fun d => vd p d (y j)) →
          (ret (fun d => vd p d (y j)) - 1) * callV (fun d => vd p d (y j)) = val p (y j) ∧
          1 ≤ ret (fun d => vd p d (y j)))) ∧
      -- (2) Funds acquire ownership, set reserves and evidence optimally, financed exactly by contributions
      (∀ f, u f ∈ E.fundFeas f pv ∧
        (∀ u' ∈ E.fundFeas f pv, E.fundObj f pv y u' ≤ E.fundObj f pv y (u f)) ∧
        B f = (∑ j, v j * A f j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) (R f d)) ∧
      -- (3) Reserves protect claims at equilibrium prices and owner dividends are non-negative
      (∀ f d, d ≠ E.d₀ →
        H f * (honP f d + falL f d) ≤ val (blockD pv d) (R f d) ∧ 0 ≤ divF f d) ∧
      -- (4) Evidence deters false claims at equilibrium prices, governs exact accounting and fund returns
      (∀ f, (∀ d, d ≠ E.d₀ →
          ClaimsIncentive.gain (1 - E.αe f (u f).2.2)
            (val (blockD pv d) (E.Lfal f d)) (val (blockD pv d) (E.Kstk f d)) ≤ 0 ∧
          H f * (honP f d + falL f d + divF f d)
            = (∑ j, A f j * vd p d (y j)) + val (blockD pv d) (R f d)) ∧
        (0 < B f →
          let Rf := (H f * ∑ d ∈ E.laterDates, divF f d) / B f
          (Rf - 1) * B f = H f * (∑ d ∈ E.laterDates, divF f d) - B f ∧
          ∀ i, Rf * b i f = h i f * ∑ d ∈ E.laterDates, divF f d)) ∧
      -- (5) Households choose consumption and voluntary contributions optimally over unbounded sets,
      --     and stay strictly solvent at every date
      (∀ i, (∀ s, 0 ≤ x i s) ∧ (∀ f, 0 ≤ h i f) ∧
        (vd p E.d₀ (x i) + ∑ f, b i f
          ≤ vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))) ∧
        (∀ d, d ≠ E.d₀ → vd p d (x i)
          ≤ vd p d (E.ω i) + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d)) ∧
        (∀ (x' : D × G → ℝ) (h' : F → ℝ), (∀ s, 0 ≤ x' s) → (∀ f, 0 ≤ h' f) →
          (vd p E.d₀ x' + ∑ f, q f * h' f
            ≤ vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))) →
          (∀ d, d ≠ E.d₀ → vd p d x'
            ≤ vd p d (E.ω i) + ∑ f, (H f * E.γ i f d * honP f d + h' f * divF f d)) →
          E.U i x' ≤ E.U i (x i)) ∧
        (0 < vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))) ∧
        (∀ d, d ≠ E.d₀ → 0 < vd p d (E.ω i) + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d))) ∧
      -- (6) All date-by-date physical goods markets and enterprise ownership markets clear
      (∀ g, (∑ i, x i (E.d₀, g)) + (∑ f, ∑ d ∈ E.laterDates, R f d g)
        ≤ (∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g)) ∧
      (∀ j, ∑ f, A f j ≤ 1) ∧
      (∀ d, d ≠ E.d₀ → ∀ g, ∑ i, x i (d, g)
        ≤ (∑ i, E.ω i (d, g)) + (∑ j, y j (d, g)) + ∑ f, R f d g) := by
  obtain ⟨M', Mh', hM'0, hMh'0, hBnd⟩ := E.exists_bounds
  let E' : OwnershipEconomy I J F D G :=
    { E with M := M', M_nonneg := hM'0, Mh := Mh', Mh_nonneg := hMh'0 }
  obtain ⟨pv, hpv, x, h, y, u, hy, hu, hx, hc0G, hc0J, hcD⟩ := E'.integrated_bounded
  have hE_lat : E'.laterDates = E.laterDates := rfl
  have hE_ff : ∀ f, E'.fundFeas f pv = E.fundFeas f pv := fun _ => rfl
  have hE_fo : ∀ f u', E'.fundObj f pv y u' = E.fundObj f pv y u' := fun _ _ => rfl
  rw [hE_lat] at hx hc0G
  simp only [hE_ff, hE_fo] at hu
  dsimp only [E'] at hpv hy hu hx hc0G hc0J hcD
  have hret : retrFin E.d₀ pv = pv := retrFin_fix E.d₀ pv hpv
  set p := pg pv
  set v := ve pv
  set H : F → ℝ := fun f => ∑ i, h i f
  set A : F → J → ℝ := fun f j => H f * (u f).1 j
  set R : F → D → G → ℝ := fun f d g => H f * (u f).2.1 d g
  set q : F → ℝ := fun f =>
    (∑ j, v j * (u f).1 j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)
  set b : I → F → ℝ := fun i f => q f * h i f
  set B : F → ℝ := fun f => ∑ i, b i f
  set honP : F → D → ℝ := fun f d => (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
  set falL : F → D → ℝ := fun f d => E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)
  set divF : F → D → ℝ := fun f d =>
    (∑ j, (u f).1 j * vd p d (y j)) + (val (blockD pv d) ((u f).2.1 d) - honP f d - falL f d)
  have hH0 : ∀ f, 0 ≤ H f := fun f => Finset.sum_nonneg (fun i _ => ((hx i).2.1 f).1)
  have hop_nn : ∀ j d, d ≠ E.d₀ → 0 ≤ vd p d (y j) := fun j d hd =>
    E.op_val_nonneg hpv (hy j).1 (hy j).2 hd
  have hval_nn : ∀ j, 0 ≤ val p (y j) := fun j => by
    have h0 : val p (0 : D × G → ℝ) = 0 := by simp [MaximumTheorem.val]
    linarith [(hy j).2 0 (E.Y_zero j)]
  -- Bound H f * K f ≤ |J| + ∑ g, (∑ i, ω i (d₀, g) + ∑ j, y j (d₀, g))
  have hHK : ∀ f, H f * E.K f
      ≤ (Fintype.card J : ℝ) + ∑ g, ((∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g)) := by
    intro f
    have h1 : H f * (∑ j, (u f).1 j) ≤ (Fintype.card J : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ j, H f * (u f).1 j
          ≤ ∑ j, ∑ f', H f' * (u f').1 j := Finset.sum_le_sum (fun j _ =>
            Finset.single_le_sum (f := fun f' => H f' * (u f').1 j)
              (fun f' _ => mul_nonneg (hH0 f') ((hu f').1.1 j)) (Finset.mem_univ f))
        _ ≤ ∑ _ : J, (1 : ℝ) := Finset.sum_le_sum (fun j _ => hc0J j)
        _ = (Fintype.card J : ℝ) := by simp
    have h2 : H f * (∑ d ∈ E.laterDates, ∑ g, (u f).2.1 d g)
        ≤ ∑ g, ((∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum (fun g _ => ?_)
      have hsub : H f * (∑ d ∈ E.laterDates, (u f).2.1 d g)
          ≤ ∑ f', H f' * (∑ d ∈ E.laterDates, (u f').2.1 d g) :=
        Finset.single_le_sum (f := fun f' => H f' * ∑ d ∈ E.laterDates, (u f').2.1 d g)
          (fun f' _ => mul_nonneg (hH0 f')
            (Finset.sum_nonneg (fun d _ => (hu f').1.2.1 d g))) (Finset.mem_univ f)
      have hx0 : 0 ≤ ∑ i, x i (E.d₀, g) := Finset.sum_nonneg (fun i _ => ((hx i).1 (E.d₀, g)).1)
      linarith [hc0G g]
    have hscale : (∑ j, (u f).1 j) + ∑ d ∈ E.laterDates, ∑ g, (u f).2.1 d g = E.K f :=
      (hu f).1.2.2.2.2.1
    rw [← hscale, mul_add]
    linarith
  have hBnd_y := hBnd y (fun j => (hy j).1)
  have hh_strict : ∀ i f, h i f + 1 ≤ Mh' := fun i f => by
    have h1 : h i f ≤ H f :=
      Finset.single_le_sum (f := fun k => h k f) (fun k _ => ((hx k).2.1 f).1) (Finset.mem_univ i)
    have h2 : H f ≤ ((Fintype.card J : ℝ)
        + ∑ g, ((∑ k, E.ω k (E.d₀, g)) + ∑ j, y j (E.d₀, g))) / E.K f :=
      (le_div_iff₀ (E.K_pos f)).2 (hHK f)
    linarith [hBnd_y.1 f]
  have hx_strict : ∀ i s, x i s + 1 ≤ M' := fun i s => by
    obtain ⟨d, g⟩ := s
    have h1 : x i (d, g) ≤ ∑ k, x k (d, g) :=
      Finset.single_le_sum (f := fun k => x k (d, g)) (fun k _ => ((hx k).1 (d, g)).1)
        (Finset.mem_univ i)
    have hF0 : 0 ≤ (Fintype.card F : ℝ) *
        ((Fintype.card J : ℝ) + ∑ g', ((∑ k, E.ω k (E.d₀, g')) + ∑ j, y j (E.d₀, g'))) := by
      have h0 : 0 ≤ H (Classical.arbitrary F) * E.K (Classical.arbitrary F) :=
        mul_nonneg (hH0 _) (E.K_pos _).le
      exact mul_nonneg (Nat.cast_nonneg _) (h0.trans (hHK _))
    by_cases hd : d = E.d₀
    · subst hd
      have hr0 : 0 ≤ ∑ f, H f * ∑ d' ∈ E.laterDates, (u f).2.1 d' g :=
        Finset.sum_nonneg (fun f _ => mul_nonneg (hH0 f)
          (Finset.sum_nonneg (fun d' _ => (hu f).1.2.1 d' g)))
      linarith [hc0G g, hBnd_y.2 (E.d₀, g)]
    · have hr_bnd : ∑ f, H f * (u f).2.1 d g
          ≤ (Fintype.card F : ℝ) *
            ((Fintype.card J : ℝ) + ∑ g', ((∑ k, E.ω k (E.d₀, g')) + ∑ j, y j (E.d₀, g'))) := by
        calc ∑ f, H f * (u f).2.1 d g
            ≤ ∑ f, H f * E.K f := Finset.sum_le_sum (fun f _ =>
              mul_le_mul_of_nonneg_left ((E.fundFeas_sub_box f pv (hu f).1).2.1 d g).2 (hH0 f))
          _ ≤ ∑ _ : F, ((Fintype.card J : ℝ)
                + ∑ g', ((∑ k, E.ω k (E.d₀, g')) + ∑ j, y j (E.d₀, g'))) :=
              Finset.sum_le_sum (fun f _ => hHK f)
          _ = (Fintype.card F : ℝ) *
                ((Fintype.card J : ℝ) + ∑ g', ((∑ k, E.ω k (E.d₀, g')) + ∑ j, y j (E.d₀, g'))) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith [hcD d hd g, hBnd_y.2 (d, g)]
  have hres_unit : ∀ f d, d ≠ E.d₀ → honP f d + falL f d ≤ val (blockD pv d) ((u f).2.1 d) := by
    intro f d hd
    have hrr := (hu f).1.2.2.2.2.2.2 d (E.mem_laterDates.2 hd)
    unfold resRes at hrr
    rw [hret] at hrr
    have hβ0 := (E.βe_bounds f (u f).2.2 (hu f).1.2.2.2.1).1
    have hLh0 : 0 ≤ val (blockD pv d) (E.Lhon f d) :=
      Finset.sum_nonneg (fun g _ => mul_nonneg ((hpv.2 d hd).1 g) (E.Lhon_nonneg f d g))
    nlinarith
  have hdiv_nn : ∀ f d, d ≠ E.d₀ → 0 ≤ divF f d := fun f d hd =>
    add_nonneg (Finset.sum_nonneg (fun j _ => mul_nonneg ((hu f).1.1 j) (hop_nn j d hd)))
      (by linarith [hres_unit f d hd])
  have hR_val : ∀ f d d', val (blockD pv d') (R f d) = H f * val (blockD pv d') ((u f).2.1 d) := by
    intro f d d'
    unfold val R
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun g _ => by ring)
  refine ⟨pv, hpv, x, h, y, u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (1) Enterprises
  · intro j
    refine ⟨(hy j).1, (hy j).2, hval_nn j, hop_nn j, fun hcall => ?_⟩
    have hsum : ∑ d, vd p d (y j) = val p (y j) := sum_vd p (y j)
    refine ⟨?_, ret_ge_one _ hcall (by linarith [hval_nn j])⟩
    rw [return_equation _ hcall, hsum]
  -- (2) Funds
  · intro f
    refine ⟨(hu f).1, (hu f).2, ?_⟩
    show ∑ i, q f * h i f = (∑ j, v j * (H f * (u f).1 j))
      + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) (R f d)
    rw [← Finset.mul_sum]
    change q f * H f = _
    unfold q
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl (fun j _ => by ring)
    · exact Finset.sum_congr rfl (fun d _ => by rw [hR_val f d E.d₀]; ring)
  -- (3) Reserves protect claims + limited liability
  · intro f d hd
    rw [hR_val f d d]
    exact ⟨mul_le_mul_of_nonneg_left (hres_unit f d hd) (hH0 f), hdiv_nn f d hd⟩
  -- (4) Evidence IC, exact date-d fund accounting, active-fund return equation
  · intro f
    refine ⟨fun d hd => ⟨?_, ?_⟩, fun hBpos => ?_⟩
    · have hic := (hu f).1.2.2.2.2.2.1 d (E.mem_laterDates.2 hd)
      unfold icRes at hic
      rw [hret] at hic
      unfold ClaimsIncentive.gain
      nlinarith
    · rw [hR_val f d d]
      change H f * (honP f d + falL f d +
        ((∑ j, (u f).1 j * vd p d (y j)) + (val (blockD pv d) ((u f).2.1 d) - honP f d - falL f d)))
        = (∑ j, H f * (u f).1 j * vd p d (y j)) + H f * val (blockD pv d) ((u f).2.1 d)
      have h1 : honP f d + falL f d +
          ((∑ j, (u f).1 j * vd p d (y j)) + (val (blockD pv d) ((u f).2.1 d) - honP f d - falL f d))
          = (∑ j, (u f).1 j * vd p d (y j)) + val (blockD pv d) ((u f).2.1 d) := by ring
      rw [h1, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => by ring)
    · refine ⟨?_, fun i => ?_⟩
      · rw [sub_mul, div_mul_cancel₀ _ hBpos.ne', one_mul]
      · have hBq : B f = q f * H f := by
          show ∑ k, q f * h k f = q f * ∑ k, h k f
          rw [← Finset.mul_sum]
        have hqne : q f ≠ 0 := fun hq0 => by rw [hq0, zero_mul] at hBq; linarith
        have hHne : H f ≠ 0 := fun hH0' => by rw [hH0', mul_zero] at hBq; linarith
        show (H f * ∑ d ∈ E.laterDates, divF f d) / B f * (q f * h i f)
          = h i f * ∑ d ∈ E.laterDates, divF f d
        rw [hBq]
        field_simp [hqne, hHne]
  -- (5) Households optimal over unbounded sets and strictly solvent at every date
  · intro i
    refine ⟨fun s => ((hx i).1 s).1, fun f => ((hx i).2.1 f).1, (hx i).2.2.1, (hx i).2.2.2.1,
      fun x' h' hx'0 hh'0 hb0 hbD => ?_, ?_, fun d hd => ?_⟩
    · by_contra hcon
      have hlt : E.U i (x i) < E.U i x' := lt_of_not_ge hcon
      have : Nonempty (D × G) := ⟨(E.d₀, Classical.arbitrary G)⟩
      obtain ⟨t1, ht10, ht11, ht1M⟩ := small_step M' (x i) x' (hx_strict i)
      obtain ⟨t2, ht20, ht21, ht2Mh⟩ := small_step Mh' (h i) h' (hh_strict i)
      let t := min t1 t2
      have ht0 : 0 < t := lt_min ht10 ht20
      have ht1 : t < 1 := (min_le_left t1 t2).trans_lt ht11
      have h1t : 0 ≤ 1 - t := by linarith
      have hx_bnd : ∀ s, 0 ≤ ((1 - t) • x i + t • x') s ∧ ((1 - t) • x i + t • x') s ≤ M' := by
        intro s
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine ⟨add_nonneg (mul_nonneg h1t ((hx i).1 s).1) (mul_nonneg ht0.le (hx'0 s)), ?_⟩
        by_cases hle : x' s ≤ x i s
        · have hxM := hx_strict i s
          nlinarith
        · push Not at hle
          have hmt : t ≤ t1 := min_le_left t1 t2
          nlinarith [ht1M s]
      have hh_bnd : ∀ f, 0 ≤ ((1 - t) • h i + t • h') f ∧ ((1 - t) • h i + t • h') f ≤ Mh' := by
        intro f
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine ⟨add_nonneg (mul_nonneg h1t ((hx i).2.1 f).1) (mul_nonneg ht0.le (hh'0 f)), ?_⟩
        by_cases hle : h' f ≤ h i f
        · have hhM := hh_strict i f
          nlinarith
        · push Not at hle
          have hmt : t ≤ t2 := min_le_right t1 t2
          nlinarith [ht2Mh f]
      have hcomb0 : vd p E.d₀ ((1 - t) • x i + t • x') + ∑ f, q f * ((1 - t) • h i + t • h') f
          ≤ vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j)) := by
        rw [vd_lin]
        have hsf : ∑ f, q f * ((1 - t) • h i + t • h') f
            = (1 - t) * (∑ f, q f * h i f) + t * (∑ f, q f * h' f) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun f _ => by ring)
        rw [hsf]
        have h1 := mul_le_mul_of_nonneg_left (hx i).2.2.1 h1t
        have h2 := mul_le_mul_of_nonneg_left hb0 ht0.le
        linarith
      have hcombD : ∀ d, d ≠ E.d₀ → vd p d ((1 - t) • x i + t • x')
          ≤ vd p d (E.ω i) +
            ∑ f, (H f * E.γ i f d * honP f d + ((1 - t) • h i + t • h') f * divF f d) := by
        intro d hd
        rw [vd_lin]
        have hsf : ∑ f, (H f * E.γ i f d * honP f d + ((1 - t) • h i + t • h') f * divF f d)
            = (1 - t) * (∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d))
              + t * (∑ f, (H f * E.γ i f d * honP f d + h' f * divF f d)) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun f _ => by ring)
        rw [hsf]
        have h1 := mul_le_mul_of_nonneg_left ((hx i).2.2.2.1 d hd) h1t
        have h2 := mul_le_mul_of_nonneg_left (hbD d hd) ht0.le
        linarith
      have hz := (hx i).2.2.2.2 ((1 - t) • x i + t • x') ((1 - t) • h i + t • h')
        hx_bnd hh_bnd hcomb0 hcombD
      exact absurd hz (not_le.2 (hss i (x i) x' hlt t ht0 ht1))
    · have hpos := E.W0_pos i pv y
      unfold W0 at hpos
      rw [hret] at hpos
      have hcl : ∀ j, E.cl₀ j (y j) = block (y j) E.d₀ := fun j => E.cl₀_eq j (y j) (hy j).1
      have heq : val (blockD pv E.d₀) (block (E.ω i) E.d₀)
            + ∑ j, E.θ₀ i j * (ve pv j + val (blockD pv E.d₀) (E.cl₀ j (y j)))
          = vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j)) := by
        have h1 : val (blockD pv E.d₀) (block (E.ω i) E.d₀) = vd p E.d₀ (E.ω i) := rfl
        rw [h1]
        congr 1
        exact Finset.sum_congr rfl (fun j _ => by rw [hcl j]; rfl)
      linarith
    · have h1 : 0 < vd p d (E.ω i) :=
        val_pos (blockD pv d) (hpv.2 d hd) (block (E.ω i) d) (fun g => E.ω_pos i (d, g))
      have h2 : 0 ≤ ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d) :=
        Finset.sum_nonneg (fun f _ => by
          have hhp : 0 ≤ honP f d := by
            have hb := (E.βe_bounds f (u f).2.2 (hu f).1.2.2.2.1).2
            exact mul_nonneg (by linarith) (Finset.sum_nonneg (fun g _ =>
              mul_nonneg ((hpv.2 d hd).1 g) (E.Lhon_nonneg f d g)))
          exact add_nonneg (mul_nonneg (mul_nonneg (hH0 f) (E.γ_nonneg i f d)) hhp)
            (mul_nonneg ((hx i).2.1 f).1 (hdiv_nn f d hd)))
      linarith
  -- (6) Market clearing
  · intro g
    have h1 := hc0G g
    have heq : ∑ f, H f * ∑ d ∈ E.laterDates, (u f).2.1 d g
        = ∑ f, ∑ d ∈ E.laterDates, R f d g :=
      Finset.sum_congr rfl (fun f _ => Finset.mul_sum E.laterDates (fun d => (u f).2.1 d g) (H f))
    change (∑ i, x i (E.d₀, g)) + (∑ f, ∑ d ∈ E.laterDates, R f d g)
      ≤ (∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g)
    linarith
  · exact hc0J
  · exact hcD

end OwnershipEconomy

/-! ### Instantiating the Stage 815 energy-to-compute enterprise inside the integrated economy -/

section EnergyInstantiation

variable {D G ι : Type*} [Fintype D] [Fintype G] [DecidableEq D] [DecidableEq G]
  [Fintype ι] [DecidableEq ι]

omit [Fintype D] [Fintype G] [DecidableEq ι] in
/-- The Stage 815 energy fund satisfies operating-date shutdown (`Y_op`) whenever every energy
use either draws energy at the formation date `d₀` or transforms energy within a single date. -/
theorem fundSet_Y_op (d₀ : D) (e o : ι → D × G) (a cap : ι → ℝ) (Eg : ℝ)
    (ha : ∀ u, 0 ≤ a u) (hdate : ∀ u, (e u).1 = d₀ ∨ (e u).1 = (o u).1) :
    ∀ y ∈ fundSet e o a cap Eg, ∀ d, d ≠ d₀ →
      ∃ y' ∈ fundSet e o a cap Eg, (∀ d', d' ≠ d → block y' d' = block y d') ∧
        (∀ g, 0 ≤ y' (d, g)) := by
  rintro _ ⟨t, ht, rfl⟩ d hd
  let t' : ι → ℝ := fun u => if (e u).1 = d then 0 else t u
  have ht'_le : ∀ u, t' u ≤ t u := fun u => by
    simp only [t']; split_ifs <;> linarith [(ht.1 u).1]
  have ht'_feas : EnergyAllocation.feasible cap Eg t' := by
    refine ⟨fun u => ⟨?_, (ht'_le u).trans (ht.1 u).2⟩,
      (Finset.sum_le_sum (fun u _ => ht'_le u)).trans ht.2⟩
    simp only [t']; split_ifs <;> linarith [(ht.1 u).1]
  refine ⟨L e o a t', ⟨t', ht'_feas, rfl⟩, fun d' hd' => ?_, fun g => ?_⟩
  · funext g
    simp only [block, L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases he : (e u).1 = d
    · have ho : (o u).1 = d := by
        rcases hdate u with h0 | hsame
        · exact absurd (he.symm.trans h0) hd
        · exact hsame.symm.trans he
      have hne_e : (d', g) ≠ e u := fun h => hd' ((congrArg Prod.fst h).trans he)
      have hne_o : (d', g) ≠ o u := fun h => hd' ((congrArg Prod.fst h).trans ho)
      simp [t', he, DynamicEconomy.use, hne_e, hne_o]
    · simp [t', he]
  · simp only [L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_nonneg (fun u _ => ?_)
    by_cases he : (e u).1 = d
    · simp [t', he]
    · have hne_e : (d, g) ≠ e u := fun h => he (congrArg Prod.fst h).symm
      have ht0 : 0 ≤ t u := (ht.1 u).1
      simp only [t', he, ite_false, DynamicEconomy.use, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, hne_e, ite_false, sub_zero]
      split_ifs
      · exact mul_nonneg ht0 (mul_nonneg (ha u) zero_le_one)
      · simp

/-- **The energy-to-compute fund inside the integrated ownership-based financial equilibrium.** -/
theorem integrated_energy_ownership_equilibrium
    {I J F : Type*} [Fintype I] [Fintype J] [Fintype F]
    [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq J]
    (E : OwnershipEconomy I J F D G)
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      E.U i x < E.U i ((1 - t) • x + t • x'))
    (jF : J) (e o : ι → D × G) (a cap : ι → ℝ) (Eg : ℝ)
    (hF : E.Y jF = fundSet e o a cap Eg) :
    ∃ pv ∈ PFin D G J E.d₀, ∃ x : I → D × G → ℝ, ∃ h : I → F → ℝ,
      ∃ y : J → D × G → ℝ, ∃ u : F → FundPlan J D G,
      let p := pg pv
      let v := ve pv
      let H : F → ℝ := fun f => ∑ i, h i f
      let A : F → J → ℝ := fun f j => H f * (u f).1 j
      let R : F → D → G → ℝ := fun f d g => H f * (u f).2.1 d g
      let q : F → ℝ := fun f =>
        (∑ j, v j * (u f).1 j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)
      let honP : F → D → ℝ := fun f d => (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
      let falL : F → D → ℝ := fun f d => E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)
      let divF : F → D → ℝ := fun f d =>
        (∑ j, (u f).1 j * vd p d (y j)) + (val (blockD pv d) ((u f).2.1 d) - honP f d - falL f d)
      -- Energy fund allocation is the Stage 815 optimum at the integrated equilibrium prices
      (∃ t, EnergyAllocation.feasible cap Eg t ∧ y jF = L e o a t ∧
        val p (y jF) = EnergyAllocation.value (ProductiveOwnershipGE.v p e o a) t ∧
        (∀ t', EnergyAllocation.feasible cap Eg t' →
          EnergyAllocation.value (ProductiveOwnershipGE.v p e o a) t' ≤
            EnergyAllocation.value (ProductiveOwnershipGE.v p e o a) t) ∧
        (∀ k, ProductiveOwnershipGE.v p e o a k < 0 → t k = 0) ∧
        (∀ k w, k ≠ w → 0 < t k → t w < cap w →
          ProductiveOwnershipGE.v p e o a w ≤ ProductiveOwnershipGE.v p e o a k)) ∧
      -- Funds financed exactly by voluntary contributions, reserves cover claims, evidence IC
      (∀ f, (∑ i, q f * h i f) = (∑ j, v j * A f j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) (R f d) ∧
        ∀ d, d ≠ E.d₀ →
          H f * (honP f d + falL f d) ≤ val (blockD pv d) (R f d) ∧ 0 ≤ divF f d ∧
          ClaimsIncentive.gain (1 - E.αe f (u f).2.2)
            (val (blockD pv d) (E.Lfal f d)) (val (blockD pv d) (E.Kstk f d)) ≤ 0) ∧
      -- Clearing in all goods and enterprise ownership markets
      (∀ g, (∑ i, x i (E.d₀, g)) + (∑ f, ∑ d ∈ E.laterDates, R f d g)
        ≤ (∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g)) ∧
      (∀ j, ∑ f, A f j ≤ 1) ∧
      (∀ d, d ≠ E.d₀ → ∀ g, ∑ i, x i (d, g)
        ≤ (∑ i, E.ω i (d, g)) + (∑ j, y j (d, g)) + ∑ f, R f d g) := by
  obtain ⟨pv, hpv, x, h, y, u, h1, h2, h3, h4, _, hc0G, hc0J, hcD⟩ :=
    E.integrated_ownership_equilibrium hss
  have hyF : y jF ∈ fundSet e o a cap Eg := hF ▸ (h1 jF).1
  have hoF : ∀ y' ∈ fundSet e o a cap Eg, val (pg pv) y' ≤ val (pg pv) (y jF) :=
    fun y' h' => (h1 jF).2.1 y' (hF ▸ h')
  obtain ⟨t, ht, hyt, hval, hopt⟩ := fund_plan_815 hyF hoF
  exact ⟨pv, hpv, x, h, y, u,
    ⟨t, ht, hyt, hval, hopt, fun k hk => neg_off ht hopt k hk,
      fun k w hkw hk hw => EnergyAllocation.exchange ht hopt hkw hk hw⟩,
    fun f => ⟨(h2 f).2.2, fun d hd => ⟨(h3 f d hd).1, (h3 f d hd).2, ((h4 f).1 d hd).1⟩⟩,
    hc0G, hc0J, hcD⟩

end EnergyInstantiation

/-! ### Exact clearing under strictly monotone utility and a non-degenerate active witness -/

section StrictMonotoneClearing

variable {I J F D G : Type*} [Fintype I] [Fintype J] [Fintype F] [Fintype D] [Fintype G]
  [Nonempty I] [Nonempty J] [Nonempty F] [Nonempty G]
  [DecidableEq D] [DecidableEq G] [DecidableEq J]

omit [Nonempty J] [Nonempty F] [DecidableEq J] in
/-- Under strictly monotone preferences, every equilibrium of `OwnershipEconomy` has strictly
positive goods prices, binding budgets at every date, exact date-`d₀` goods clearing,
complementary slackness in enterprise ownership, and exact later-date clearing whenever
enterprise ownership clears and false-claim leakage vanishes. -/
theorem strict_monotone_clearing (E : OwnershipEconomy I J F D G)
    (hmono : ∀ i (x x' : D × G → ℝ), (∀ s, x s ≤ x' s) → (∃ s, x s < x' s) → E.U i x < E.U i x')
    {pv : ((D × G) ⊕ J) → ℝ} (hpv : pv ∈ PFin D G J E.d₀)
    {x : I → D × G → ℝ} {h : I → F → ℝ} {y : J → D × G → ℝ} {u : F → FundPlan J D G}
    (_hy_op : ∀ j d, d ≠ E.d₀ → 0 ≤ vd (pg pv) d (y j))
    (hx : ∀ i, (∀ s, 0 ≤ x i s) ∧ (∀ f, 0 ≤ h i f) ∧
      (vd (pg pv) E.d₀ (x i) + ∑ f, ((∑ j, ve pv j * (u f).1 j)
          + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * h i f
        ≤ vd (pg pv) E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (ve pv j + vd (pg pv) E.d₀ (y j))) ∧
      (∀ d, d ≠ E.d₀ → vd (pg pv) d (x i)
        ≤ vd (pg pv) d (E.ω i) + ∑ f, ((∑ k, h k f) * E.γ i f d *
            ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))
          + h i f * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
            + (val (blockD pv d) ((u f).2.1 d)
              - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
              - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d))))) ∧
      (∀ (x' : D × G → ℝ) (h' : F → ℝ), (∀ s, 0 ≤ x' s) → (∀ f, 0 ≤ h' f) →
        (vd (pg pv) E.d₀ x' + ∑ f, ((∑ j, ve pv j * (u f).1 j)
            + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * h' f
          ≤ vd (pg pv) E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (ve pv j + vd (pg pv) E.d₀ (y j))) →
        (∀ d, d ≠ E.d₀ → vd (pg pv) d x'
          ≤ vd (pg pv) d (E.ω i) + ∑ f, ((∑ k, h k f) * E.γ i f d *
              ((1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d))
            + h' f * ((∑ j, (u f).1 j * vd (pg pv) d (y j))
              + (val (blockD pv d) ((u f).2.1 d)
                - (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
                - E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d))))) →
        E.U i x' ≤ E.U i (x i)))
    (hc0G : ∀ g, (∑ i, x i (E.d₀, g)) + (∑ f, ∑ d ∈ E.laterDates, (∑ i, h i f) * (u f).2.1 d g)
      ≤ (∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g))
    (hc0J : ∀ j, ∑ f, (∑ i, h i f) * (u f).1 j ≤ 1)
    (hcD : ∀ d, d ≠ E.d₀ → ∀ g, ∑ i, x i (d, g)
      ≤ (∑ i, E.ω i (d, g)) + (∑ j, y j (d, g)) + ∑ f, (∑ i, h i f) * (u f).2.1 d g) :
    let p := pg pv
    let v := ve pv
    let H : F → ℝ := fun f => ∑ i, h i f
    let q : F → ℝ := fun f =>
      (∑ j, v j * (u f).1 j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)
    let honP : F → D → ℝ := fun f d => (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
    let falL : F → D → ℝ := fun f d => E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)
    let divF : F → D → ℝ := fun f d =>
      (∑ j, (u f).1 j * vd p d (y j)) + (val (blockD pv d) ((u f).2.1 d) - honP f d - falL f d)
    -- (i) Strictly positive goods prices at every date and good
    (∀ s, 0 < p s) ∧
    -- (ii) Every household exhausts every date budget
    (∀ i, vd p E.d₀ (x i) + ∑ f, q f * h i f
        = vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j)) ∧
      ∀ d, d ≠ E.d₀ → vd p d (x i)
        = vd p d (E.ω i) + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d)) ∧
    -- (iii) Exact date-d₀ goods clearing and enterprise complementary slackness
    (∀ g, (∑ i, x i (E.d₀, g)) + (∑ f, ∑ d ∈ E.laterDates, H f * (u f).2.1 d g)
      = (∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g)) ∧
    (∀ j, v j * (1 - ∑ f, H f * (u f).1 j) = 0) ∧
    -- (iv) Exact later-date goods clearing when enterprise ownership clears and leakage is zero
    ((∀ j, ∑ f, H f * (u f).1 j = 1) → (∀ f d, d ≠ E.d₀ → falL f d = 0) →
      ∀ d, d ≠ E.d₀ → ∀ g, ∑ i, x i (d, g)
        = (∑ i, E.ω i (d, g)) + (∑ j, y j (d, g)) + ∑ f, H f * (u f).2.1 d g) := by
  set p := pg pv
  set v := ve pv
  set H : F → ℝ := fun f => ∑ i, h i f
  set q : F → ℝ := fun f =>
    (∑ j, v j * (u f).1 j) + ∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)
  set honP : F → D → ℝ := fun f d => (1 - E.βe f (u f).2.2) * val (blockD pv d) (E.Lhon f d)
  set falL : F → D → ℝ := fun f d => E.αe f (u f).2.2 * val (blockD pv d) (E.Lfal f d)
  set divF : F → D → ℝ := fun f d =>
    (∑ j, (u f).1 j * vd p d (y j)) + (val (blockD pv d) ((u f).2.1 d) - honP f d - falL f d)
  have hnn := PFin_nonneg hpv
  have hvd_add_single : ∀ (d d' : D) (g : G) (x0 : D × G → ℝ) (t : ℝ),
      vd p d' (x0 + t • Pi.single (d, g) (1 : ℝ))
      = vd p d' x0 + if d' = d then t * p (d, g) else 0 := by
    intro d d' g x0 t
    unfold vd
    have h1 : ∀ g' : G, p (d', g') * (x0 + t • (Pi.single (d, g) (1 : ℝ) : D × G → ℝ)) (d', g')
        = p (d', g') * x0 (d', g')
          + if d' = d then (if g' = g then t * p (d, g) else 0) else 0 := by
      intro g'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hd : d' = d
      · subst hd
        by_cases hg : g' = g
        · subst hg; simp; ring
        · have hne : (d', g') ≠ (d', g) := fun e => hg (congrArg Prod.snd e)
          simp [hne, hg]
      · have hne : (d', g') ≠ (d, g) := fun e => hd (congrArg Prod.fst e)
        simp [hd, hne]
    rw [Finset.sum_congr rfl (fun g' _ => h1 g'), Finset.sum_add_distrib]
    congr 1
    split_ifs <;> simp
  -- (i) Strictly positive goods prices
  have hp_pos : ∀ s, 0 < p s := by
    intro ⟨d, g⟩
    rcases (hnn.1 (d, g)).lt_or_eq with hpos | hzero
    · exact hpos
    · exfalso
      have hp0 : p (d, g) = 0 := hzero.symm
      let i0 := Classical.arbitrary I
      let x' := x i0 + (1 : ℝ) • Pi.single (d, g) (1 : ℝ)
      have hx'0 : ∀ s, 0 ≤ x' s := fun s => by
        simp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.single_apply]
        split_ifs <;> linarith [(hx i0).1 s]
      have hU : E.U i0 (x i0) < E.U i0 x' :=
        hmono i0 (x i0) x' (fun s => by
          simp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.single_apply]
          split_ifs <;> linarith)
          ⟨(d, g), by simp [x']⟩
      have hopt := (hx i0).2.2.2.2 x' (h i0) hx'0 (hx i0).2.1
        (by rw [hvd_add_single]; split_ifs <;> simp [hp0, (hx i0).2.2.1])
        (fun d' hd' => by rw [hvd_add_single]; split_ifs <;> simp [hp0, (hx i0).2.2.2.1 d' hd'])
      linarith
  -- (ii) Binding budgets at every date
  have hbind : ∀ i, vd p E.d₀ (x i) + ∑ f, q f * h i f
        = vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j)) ∧
      ∀ d, d ≠ E.d₀ → vd p d (x i)
        = vd p d (E.ω i) + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d) := by
    intro i
    let g0 := Classical.arbitrary G
    constructor
    · refine le_antisymm (hx i).2.2.1 ?_
      by_contra hlt
      push Not at hlt
      let δ := (vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))
        - (vd p E.d₀ (x i) + ∑ f, q f * h i f)) / p (E.d₀, g0)
      have hδ : 0 < δ := div_pos (by linarith) (hp_pos (E.d₀, g0))
      let x' := x i + δ • Pi.single (E.d₀, g0) (1 : ℝ)
      have hx'0 : ∀ s, 0 ≤ x' s := fun s => by
        simp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> linarith [(hx i).1 s]
      have hU : E.U i (x i) < E.U i x' :=
        hmono i (x i) x' (fun s => by
          simp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs <;> linarith)
          ⟨(E.d₀, g0), by simp [x', hδ]⟩
      have hb0 : vd p E.d₀ x' + ∑ f, q f * h i f
          ≤ vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j)) := by
        rw [hvd_add_single]
        simp only [ite_true]
        have hm : δ * p (E.d₀, g0)
            = vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))
              - (vd p E.d₀ (x i) + ∑ f, q f * h i f) :=
          div_mul_cancel₀ _ (hp_pos (E.d₀, g0)).ne'
        linarith
      have hbD : ∀ d, d ≠ E.d₀ → vd p d x'
          ≤ vd p d (E.ω i) + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d) := by
        intro d hd
        rw [hvd_add_single]
        simp only [hd, ite_false, add_zero]
        exact (hx i).2.2.2.1 d hd
      linarith [(hx i).2.2.2.2 x' (h i) hx'0 (hx i).2.1 hb0 hbD]
    · intro d hd
      refine le_antisymm ((hx i).2.2.2.1 d hd) ?_
      by_contra hlt
      push Not at hlt
      let δ := (vd p d (E.ω i) + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d)
        - vd p d (x i)) / p (d, g0)
      have hδ : 0 < δ := div_pos (by linarith) (hp_pos (d, g0))
      let x' := x i + δ • Pi.single (d, g0) (1 : ℝ)
      have hx'0 : ∀ s, 0 ≤ x' s := fun s => by
        simp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> linarith [(hx i).1 s]
      have hU : E.U i (x i) < E.U i x' :=
        hmono i (x i) x' (fun s => by
          simp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs <;> linarith)
          ⟨(d, g0), by simp [x', hδ]⟩
      have hb0 : vd p E.d₀ x' + ∑ f, q f * h i f
          ≤ vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j)) := by
        rw [hvd_add_single]
        simp only [hd.symm, ite_false, add_zero]
        exact (hx i).2.2.1
      have hbD : ∀ d', d' ≠ E.d₀ → vd p d' x'
          ≤ vd p d' (E.ω i) + ∑ f, (H f * E.γ i f d' * honP f d' + h i f * divF f d') := by
        intro d' hd'
        rw [hvd_add_single]
        by_cases he : d' = d
        · subst he
          simp only [ite_true]
          have hm : δ * p (d', g0)
              = vd p d' (E.ω i) + ∑ f, (H f * E.γ i f d' * honP f d' + h i f * divF f d')
                - vd p d' (x i) :=
            div_mul_cancel₀ _ (hp_pos (d', g0)).ne'
          linarith
        · simp only [he, ite_false, add_zero]
          exact (hx i).2.2.2.1 d' hd'
      linarith [(hx i).2.2.2.2 x' (h i) hx'0 (hx i).2.1 hb0 hbD]
  -- (iii) Date-d₀ exact Walras equality → exact goods clearing & enterprise complementary slackness
  have hwal0_eq :
      (∑ g, p (E.d₀, g) * (((∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g))
          - ((∑ i, x i (E.d₀, g)) + ∑ f, ∑ d ∈ E.laterDates, H f * (u f).2.1 d g)))
      + ∑ j, v j * (1 - ∑ f, H f * (u f).1 j) = 0 := by
    have hsum : ∑ i, (vd p E.d₀ (x i) + ∑ f, q f * h i f)
        = ∑ i, (vd p E.d₀ (E.ω i) + ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))) :=
      Finset.sum_congr rfl (fun i _ => (hbind i).1)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hθ : ∑ i, ∑ j, E.θ₀ i j * (v j + vd p E.d₀ (y j))
        = (∑ j, v j) + ∑ j, vd p E.d₀ (y j) := by
      rw [Finset.sum_comm]
      have h1 : ∀ j, ∑ i, E.θ₀ i j * (v j + vd p E.d₀ (y j)) = v j + vd p E.d₀ (y j) := fun j => by
        rw [← Finset.sum_mul, E.θ₀_sum j, one_mul]
      rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib]
    have hfh : ∑ i, ∑ f, q f * h i f
        = (∑ j, v j * ∑ f, H f * (u f).1 j)
          + ∑ g, p (E.d₀, g) * ∑ f, ∑ d ∈ E.laterDates, H f * (u f).2.1 d g := by
      rw [Finset.sum_comm]
      have h1 : ∀ f, ∑ i, q f * h i f = q f * H f := fun f => by rw [← Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun f _ => h1 f)]
      unfold q
      simp only [add_mul, Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun f _ => by rw [← Finset.mul_sum]; ring)
      · have hr1 : ∀ (c : ℝ) (f : F), (∑ d ∈ E.laterDates, val (blockD pv E.d₀) ((u f).2.1 d)) * c
            = ∑ g, p (E.d₀, g) * ∑ d ∈ E.laterDates, c * (u f).2.1 d g := by
          intro c f
          unfold val blockD p pg
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun d _ => by ring)
        rw [Finset.sum_congr rfl (fun f _ => hr1 (H f) f), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [Finset.mul_sum]
    have hvd_sum : ∀ (f' : I → D × G → ℝ),
        ∑ g, p (E.d₀, g) * ∑ i, f' i (E.d₀, g) = ∑ i, vd p E.d₀ (f' i) := fun f' => by
      unfold vd; simp only [Finset.mul_sum]; exact Finset.sum_comm
    have hvd_y : ∑ g, p (E.d₀, g) * ∑ j, y j (E.d₀, g) = ∑ j, vd p E.d₀ (y j) := by
      unfold vd; simp only [Finset.mul_sum]; exact Finset.sum_comm
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_one]
    rw [hvd_sum E.ω, hvd_y, hvd_sum x]
    linarith
  have hg_nn : ∀ g, 0 ≤ p (E.d₀, g) * (((∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g))
      - ((∑ i, x i (E.d₀, g)) + ∑ f, ∑ d ∈ E.laterDates, H f * (u f).2.1 d g)) := fun g =>
    mul_nonneg (hp_pos (E.d₀, g)).le (by linarith [hc0G g])
  have hj_nn : ∀ j, 0 ≤ v j * (1 - ∑ f, H f * (u f).1 j) := fun j =>
    mul_nonneg (hnn.2 j) (by linarith [hc0J j])
  have hg_zero : ∑ g, p (E.d₀, g) * (((∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g))
      - ((∑ i, x i (E.d₀, g)) + ∑ f, ∑ d ∈ E.laterDates, H f * (u f).2.1 d g)) = 0 := by
    have h1 := Finset.sum_nonneg (s := Finset.univ) (fun g _ => hg_nn g)
    have h2 := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hj_nn j)
    linarith
  have hj_zero : ∑ j, v j * (1 - ∑ f, H f * (u f).1 j) = 0 := by
    have h1 := Finset.sum_nonneg (s := Finset.univ) (fun g _ => hg_nn g)
    have h2 := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hj_nn j)
    linarith
  have hexact0G : ∀ g, (∑ i, x i (E.d₀, g)) + (∑ f, ∑ d ∈ E.laterDates, H f * (u f).2.1 d g)
      = (∑ i, E.ω i (E.d₀, g)) + ∑ j, y j (E.d₀, g) := by
    intro g
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun g' _ => hg_nn g')).1 hg_zero g (Finset.mem_univ g)
    rcases mul_eq_zero.1 h with hp0 | hdiff
    · exact absurd hp0 (hp_pos (E.d₀, g)).ne'
    · linarith
  have hcompJ : ∀ j, v j * (1 - ∑ f, H f * (u f).1 j) = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => hj_nn j')).1 hj_zero j (Finset.mem_univ j)
  refine ⟨hp_pos, hbind, hexact0G, hcompJ, ?_⟩
  -- (iv) Exact later-date goods clearing when enterprise ownership clears and leakage is zero
  intro hA1 hfl0 d hd g
  have hsum : ∑ i, vd p d (x i)
      = ∑ i, (vd p d (E.ω i) + ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d)) :=
    Finset.sum_congr rfl (fun i _ => (hbind i).2 d hd)
  rw [Finset.sum_add_distrib] at hsum
  have hrhs : ∑ i, ∑ f, (H f * E.γ i f d * honP f d + h i f * divF f d)
      = (∑ j, vd p d (y j)) + ∑ f, H f * val (blockD pv d) ((u f).2.1 d) := by
    rw [Finset.sum_comm]
    have hpf : ∀ f, ∑ i, (H f * E.γ i f d * honP f d + h i f * divF f d)
        = H f * ((∑ j, (u f).1 j * vd p d (y j)) + val (blockD pv d) ((u f).2.1 d)) := by
      intro f
      rw [Finset.sum_add_distrib]
      have hγ : ∑ i, H f * E.γ i f d * honP f d = H f * honP f d := by
        have hrw : ∀ i, H f * E.γ i f d * honP f d = E.γ i f d * (H f * honP f d) := fun _ => by ring
        rw [Finset.sum_congr rfl (fun i _ => hrw i), ← Finset.sum_mul, E.γ_sum f d, one_mul]
      rw [hγ, ← Finset.sum_mul]
      change H f * honP f d + H f * ((∑ j, (u f).1 j * vd p d (y j))
        + (val (blockD pv d) ((u f).2.1 d) - honP f d - falL f d)) = _
      rw [hfl0 f d hd]
      ring
    rw [Finset.sum_congr rfl (fun f _ => hpf f)]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h1 : ∑ f, H f * ((u f).1 j * vd p d (y j)) = (∑ f, H f * (u f).1 j) * vd p d (y j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun f _ => by ring)
    rw [h1, hA1 j, one_mul]
  have hdiff_zero : ∑ g', p (d, g') * (((∑ i, E.ω i (d, g')) + (∑ j, y j (d, g'))
      + ∑ f, H f * (u f).2.1 d g') - ∑ i, x i (d, g')) = 0 := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ g', p (d, g') * ∑ i, E.ω i (d, g') = ∑ i, vd p d (E.ω i) := by
      unfold vd; simp only [Finset.mul_sum]; exact Finset.sum_comm
    have h2 : ∑ g', p (d, g') * ∑ j, y j (d, g') = ∑ j, vd p d (y j) := by
      unfold vd; simp only [Finset.mul_sum]; exact Finset.sum_comm
    have h3 : ∑ g', p (d, g') * ∑ f, H f * (u f).2.1 d g'
        = ∑ f, H f * val (blockD pv d) ((u f).2.1 d) := by
      unfold val blockD p pg
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun g' _ => by ring))
    have h4 : ∑ g', p (d, g') * ∑ i, x i (d, g') = ∑ i, vd p d (x i) := by
      unfold vd; simp only [Finset.mul_sum]; exact Finset.sum_comm
    rw [h1, h2, h3, h4]
    linarith
  have hd_nn : ∀ g', 0 ≤ p (d, g') * (((∑ i, E.ω i (d, g')) + (∑ j, y j (d, g'))
      + ∑ f, H f * (u f).2.1 d g') - ∑ i, x i (d, g')) := fun g' =>
    mul_nonneg (hp_pos (d, g')).le (by linarith [hcD d hd g'])
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun g' _ => hd_nn g')).1 hdiff_zero g (Finset.mem_univ g)
  rcases mul_eq_zero.1 h with hp0 | hdiff
  · exact absurd hp0 (hp_pos (d, g)).ne'
  · linarith

end StrictMonotoneClearing

/-! ### Non-degenerate active-economy witness -/

section ActiveWitness

/-- Two-date (`false` = formation, `true` = operating), one-good, two-household, one-enterprise,
one-fund ownership economy with CARA utility, active enterprise production, asymmetric claim
incidence (`false` is the insured claimant), and incentive-compatible evidence. -/
def witnessPlan : Bool × Unit → ℝ := fun s => if s.1 then 4 else -1

def witnessY : Set (Bool × Unit → ℝ) := DynamicEconomy.line witnessPlan 1

def witnessU (x : Bool × Unit → ℝ) : ℝ :=
  -Real.exp (-x (false, ())) - Real.exp (-x (true, ()))

theorem witnessU_concave : ConcaveOn ℝ Set.univ witnessU := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 := strictConvexOn_exp.convexOn.2 (Set.mem_univ (-x (false, ())))
    (Set.mem_univ (-y (false, ()))) ha hb hab
  have h2 := strictConvexOn_exp.convexOn.2 (Set.mem_univ (-x (true, ())))
    (Set.mem_univ (-y (true, ()))) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  unfold witnessU
  have e1 : -(a * x (false, ()) + b * y (false, ())) = a * -x (false, ()) + b * -y (false, ()) := by ring
  have e2 : -(a * x (true, ()) + b * y (true, ())) = a * -x (true, ()) + b * -y (true, ()) := by ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1, e2]
  linarith

theorem witnessU_qc : QuasiconcaveOn ℝ Set.univ witnessU := by
  intro r x hx y hy a b ha hb hab
  refine ⟨Set.mem_univ _, ?_⟩
  have hc := witnessU_concave.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hc
  have h1 := mul_le_mul_of_nonneg_left hx.2 ha
  have h2 := mul_le_mul_of_nonneg_left hy.2 hb
  have h3 : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
  linarith

theorem witnessU_mono (x x' : Bool × Unit → ℝ) (hle : ∀ s, x s ≤ x' s) (hlt : ∃ s, x s < x' s) :
    witnessU x < witnessU x' := by
  obtain ⟨⟨d, ⟨⟩⟩, hs⟩ := hlt
  unfold witnessU
  cases d
  · have h1 : Real.exp (-x' (false, ())) < Real.exp (-x (false, ())) :=
      Real.exp_lt_exp.2 (by linarith)
    have h2 : Real.exp (-x' (true, ())) ≤ Real.exp (-x (true, ())) :=
      Real.exp_le_exp.2 (by linarith [hle (true, ())])
    linarith
  · have h1 : Real.exp (-x' (false, ())) ≤ Real.exp (-x (false, ())) :=
      Real.exp_le_exp.2 (by linarith [hle (false, ())])
    have h2 : Real.exp (-x' (true, ())) < Real.exp (-x (true, ())) :=
      Real.exp_lt_exp.2 (by linarith)
    linarith

def witnessEconomy : OwnershipEconomy Bool Unit Unit Bool Unit where
  d₀ := false
  U := fun _ => witnessU
  U_cont := fun _ => by
    unfold witnessU
    exact (Real.continuous_exp.comp (continuous_apply (false, ())).neg).neg.sub
      (Real.continuous_exp.comp (continuous_apply (true, ())).neg)
  U_qc := fun _ => witnessU_qc
  ω := fun _ s => if s.1 then 1 else 6
  ω_pos := fun _ ⟨d, _⟩ => by cases d <;> norm_num
  θ₀ := fun _ _ => 1 / 2
  θ₀_pos := fun _ _ => by norm_num
  θ₀_sum := fun _ => by norm_num
  Y := fun _ => witnessY
  Y_compact := fun _ => DynamicEconomy.line_compact witnessPlan 1
  Y_convex := fun _ => DynamicEconomy.line_convex witnessPlan 1
  Y_zero := fun _ => DynamicEconomy.line_zero witnessPlan zero_le_one
  c₀ := fun _ _ => 1
  Y_call₀ := fun _ _ ⟨t, ht, hEq⟩ _ => by
    rw [← hEq]
    simp only [Pi.smul_apply, smul_eq_mul, witnessPlan, Bool.false_eq_true, ite_false]
    linarith [ht.2]
  funded₀ := fun _ _ => by simp; norm_num
  Y_op := fun _ y hy d hd => by
    refine ⟨y, hy, fun _ _ => rfl, fun _ => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hy
    have hdt : d = true := by cases d <;> simp_all
    subst hdt
    simp only [Pi.smul_apply, smul_eq_mul, witnessPlan, ite_true]
    linarith [ht.1]
  K := fun _ => 2
  K_pos := fun _ => by norm_num
  αe := fun _ σ => 1 - σ
  βe := fun _ σ => σ / 2
  αe_cont := fun _ => continuous_const.sub continuous_id
  βe_cont := fun _ => continuous_id.div_const 2
  αe_cvx := fun _ => by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    nlinarith
  βe_cvx := fun _ => by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    nlinarith
  αe_bounds := fun _ σ hσ => ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  βe_bounds := fun _ σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  Lhon := fun _ _ _ => 1 / 2
  Lfal := fun _ _ _ => 1 / 2
  Kstk := fun _ _ _ => 1 / 2
  Lhon_nonneg := fun _ _ _ => by norm_num
  Lfal_nonneg := fun _ _ _ => by norm_num
  Kstk_nonneg := fun _ _ _ => by norm_num
  ic_strict := fun _ _ _ _ => by norm_num
  cap_covers := fun _ => by
    have hfilt : Finset.univ.filter (fun d : Bool => d ≠ false) = {true} := by decide
    rw [hfilt]
    norm_num
  γ := fun i _ _ => if i then 0 else 1
  γ_nonneg := fun i _ _ => by cases i <;> norm_num
  γ_sum := fun _ _ => by simp
  M := 0
  M_nonneg := le_rfl
  Mh := 0
  Mh_nonneg := le_rfl

/-- **Non-degenerate active-finance witness:** in `witnessEconomy`, the integrated equilibrium
is strictly active:
* households make strictly positive voluntary contributions (`B () > 0`, `H () = 2/3 > 0`);
* the enterprise produces at full scale (`y () = (-1, 4)`);
* the fund acquires 100% of enterprise ownership (`A () () = 1`) at a strictly positive
  endogenous acquisition price (`v () > 0`);
* a strictly positive physical reserve (`R () true () = 1/3 > 0`) covers strictly positive
  evidence-certified claims (`H () * honP = 1/6 > 0`) paid to the claimant household;
* false claims are strictly deterred (`ClaimsIncentive.gain = -1/2 < 0`);
* every goods market (both dates) and the enterprise ownership market clear with exact equality. -/
theorem active_economy_witness :
    ∃ pv ∈ PFin Bool Unit Unit false, ∃ x : Bool → Bool × Unit → ℝ, ∃ h : Bool → Unit → ℝ,
      ∃ y : Unit → Bool × Unit → ℝ, ∃ u : Unit → FundPlan Unit Bool Unit,
      let p := pg pv
      let v := ve pv
      let H := ∑ i : Bool, h i ()
      let A := H * (u ()).1 ()
      let R := H * (u ()).2.1 true ()
      let q := v () * (u ()).1 () + p (false, ()) * (u ()).2.1 true ()
      let B := ∑ i : Bool, q * h i ()
      let honP := (1 - witnessEconomy.βe () (u ()).2.2) * (p (true, ()) * (1 / 2))
      -- Strictly positive endogenous prices
      (0 < p (false, ()) ∧ 0 < p (true, ()) ∧ 0 < v ()) ∧
      -- Active enterprise production
      y () = witnessPlan ∧
      -- 100% enterprise ownership acquired by the fund, strictly positive contributions & reserve
      A = 1 ∧ H = 2 / 3 ∧ 0 < B ∧ R = 1 / 3 ∧
      -- Evidence strictly deters false claims and certifies strictly positive claimant payouts
      ClaimsIncentive.gain (1 - witnessEconomy.αe () (u ()).2.2)
        (p (true, ()) * (1 / 2)) (p (true, ()) * (1 / 2)) < 0 ∧
      H * honP = 1 / 6 ∧
      -- Exact clearing in date-0 goods, date-1 goods, and enterprise ownership
      (∑ i : Bool, x i (false, ())) + R = (∑ i : Bool, witnessEconomy.ω i (false, ())) + y () (false, ()) ∧
      (∑ i : Bool, x i (true, ())) = (∑ i : Bool, witnessEconomy.ω i (true, ())) + y () (true, ()) + R := by
  have hss : ∀ (i : Bool) (x x' : Bool × Unit → ℝ),
      witnessEconomy.U i x < witnessEconomy.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
      witnessEconomy.U i x < witnessEconomy.U i ((1 - t) • x + t • x') :=
    fun _ => semistrict_of_concave witnessU witnessU_concave
  obtain ⟨pv, hpv, x, h, y, u, h1, h2, _, _, h5, hc0G, hc0J, hcD⟩ :=
    witnessEconomy.integrated_ownership_equilibrium hss
  have hlater : witnessEconomy.laterDates = {true} := by decide
  have hret : retrFin witnessEconomy.d₀ pv = pv := retrFin_fix witnessEconomy.d₀ pv hpv
  have hsm := strict_monotone_clearing witnessEconomy (fun _ => witnessU_mono) hpv
    (fun j d hd => (h1 j).2.2.2.1 d hd)
    (fun i => ⟨(h5 i).1, (h5 i).2.1, (h5 i).2.2.1, (h5 i).2.2.2.1, (h5 i).2.2.2.2.1⟩)
    hc0G hc0J hcD
  have hp1_raw : pv (Sum.inl (true, ())) = 1 := by
    have h := (hpv.2 true (by decide)).2
    simpa [blockD] using h
  have hp1 : pg pv (true, ()) = 1 := hp1_raw
  have hval_true : ∀ f : Unit → ℝ, val (blockD pv true) f = f () := fun f => by
    simp [val, blockD, hp1_raw]
  have hval_false : ∀ f : Unit → ℝ, val (blockD pv false) f = pg pv (false, ()) * f () := fun f => by
    simp [val, blockD, pg]
  have hvd_true : ∀ z : Bool × Unit → ℝ, vd (pg pv) true z = z (true, ()) := fun z => by
    simp [vd, hp1]
  have hvd_false : ∀ z : Bool × Unit → ℝ, vd (pg pv) false z = pg pv (false, ()) * z (false, ()) := fun z => by
    simp [vd]
  have hp0v : pg pv (false, ()) + ve pv () = 1 := by
    have h := hpv.1.2
    rw [Fintype.sum_sum_type] at h
    simpa [block0, pg, ve, witnessEconomy] using h
  have hp0_pos : 0 < pg pv (false, ()) := hsm.1 (false, ())
  have hv_nn : 0 ≤ ve pv () := (PFin_nonneg hpv).2 ()
  -- (a) Enterprise produces at full scale t = 1: y () = witnessPlan
  have hy_eq : y () = witnessPlan := by
    obtain ⟨t, ht, hty⟩ := (h1 ()).1
    have hle := (h1 ()).2.1 witnessPlan ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul _ _⟩
    rw [← hty] at hle
    have hval_t : ∀ s : ℝ, val (pg pv) (s • witnessPlan) = s * (4 - pg pv (false, ())) := fun s => by
      unfold val
      rw [Fintype.sum_prod_type]
      simp [witnessPlan, hp1]
      ring
    have hval_1 : val (pg pv) witnessPlan = 4 - pg pv (false, ()) := by
      have h := hval_t 1
      simpa using h
    rw [hval_t t, hval_1] at hle
    have hpos : 0 < 4 - pg pv (false, ()) := by linarith
    have ht1 : 1 ≤ t := by nlinarith
    have hteq : t = 1 := le_antisymm ht.2 ht1
    rw [← hty, hteq]
    exact one_smul _ _
  -- (b) Fund chooses σ = 1, r true () = 1/2, α () = 3/2
  have hu_eq : (u ()).2.2 = 1 ∧ (u ()).2.1 true () = 1 / 2 ∧ (u ()).1 () = 3 / 2 := by
    have huf := (h2 ()).1
    set α := (u ()).1 ()
    set r := (u ()).2.1 true ()
    set σ := (u ()).2.2
    have hσ0 : 0 ≤ σ := huf.2.2.2.1.1
    have hσ1 : σ ≤ 1 := huf.2.2.2.1.2
    have hsum : α + r = 2 := by
      have hs := huf.2.2.2.2.1
      rw [hlater] at hs
      simpa [α, r, witnessEconomy] using hs
    have hres : 1 / 2 + (1 - σ) * (1 / 2) ≤ r := by
      have hr := huf.2.2.2.2.2.2 true (by rw [hlater]; simp)
      unfold OwnershipEconomy.resRes at hr
      rw [hret, hval_true, hval_true, hval_true] at hr
      change (1 / 2 : ℝ) + (1 - σ) * (1 / 2) - r ≤ 0 at hr
      linarith
    -- Construct the feasible test plan u* = (3/2, r*, 1)
    let uStar : FundPlan Unit Bool Unit :=
      (fun _ => 3 / 2, fun d _ => if d then 1 / 2 else 0, 1)
    have huStar_mem : uStar ∈ witnessEconomy.fundFeas () pv := by
      refine ⟨fun _ => by norm_num, fun d _ => by cases d <;> simp [uStar], fun _ => rfl,
        ⟨zero_le_one, le_rfl⟩, ?_, fun d hd => ?_, fun d hd => ?_⟩
      · rw [hlater]; simp [uStar, witnessEconomy]; norm_num
      · rw [hlater, Finset.mem_singleton] at hd; subst hd
        unfold OwnershipEconomy.icRes
        rw [hret, hval_true, hval_true]
        change (1 - (1 : ℝ)) * (1 / 2 + 1 / 2) - 1 / 2 ≤ 0
        norm_num
      · rw [hlater, Finset.mem_singleton] at hd; subst hd
        unfold OwnershipEconomy.resRes
        rw [hret, hval_true, hval_true, hval_true]
        change (1 / 2 : ℝ) + (1 - 1) * (1 / 2) - 1 / 2 ≤ 0
        norm_num
    have hopt := (h2 ()).2.1 uStar huStar_mem
    have hvd1 : vd (pg pv) true (y ()) = 4 := by
      rw [hy_eq, hvd_true]; rfl
    have hd0 : witnessEconomy.d₀ = false := rfl
    have hobj_u : witnessEconomy.fundObj () pv y (u ())
        = α * (4 - ve pv ()) + r * (1 - pg pv (false, ())) + σ / 4 := by
      unfold OwnershipEconomy.fundObj
      rw [hret, hlater, hd0]
      simp only [Finset.sum_singleton, Finset.univ_unique, PUnit.default_eq_unit, hvd1,
        max_eq_left (by norm_num : (0 : ℝ) ≤ 4), hval_true, hval_false]
      change (α * 4 + r) - (ve pv () * α + pg pv (false, ()) * r)
        + ((1 - σ / 2) * (1 / 2) - (1 - σ) * (1 / 2)) = _
      ring
    have hobj_star : witnessEconomy.fundObj () pv y uStar
        = (3 / 2) * (4 - ve pv ()) + (1 / 2) * (1 - pg pv (false, ())) + 1 / 4 := by
      unfold OwnershipEconomy.fundObj
      rw [hret, hlater, hd0]
      simp only [Finset.sum_singleton, Finset.univ_unique, PUnit.default_eq_unit, hvd1,
        max_eq_left (by norm_num : (0 : ℝ) ≤ 4), hval_true, hval_false]
      change ((3 / 2 : ℝ) * 4 + 1 / 2) - (ve pv () * (3 / 2) + pg pv (false, ()) * (1 / 2))
        + ((1 - 1 / 2) * (1 / 2) - (1 - 1) * (1 / 2)) = _
      ring
    rw [hobj_u, hobj_star] at hopt
    -- Since α = 2 - r and r ≥ 1 - σ/2, α ≤ 1 + σ/2, while (4 - v) - (1 - p0) = 3 - v + p0 ≥ 2
    have hdiff : (3 / 2 - α) * (3 - ve pv () + pg pv (false, ())) + (1 - σ) / 4 ≤ 0 := by
      have hr_eq : r = 2 - α := by linarith
      rw [hr_eq] at hopt
      linarith
    have hα_le : α ≤ 3 / 2 := by linarith
    have hcoef : 2 ≤ 3 - ve pv () + pg pv (false, ()) := by linarith
    have hσ_eq : σ = 1 := by nlinarith
    have hα_eq : α = 3 / 2 := by nlinarith
    have hr_eq : r = 1 / 2 := by linarith
    exact ⟨hσ_eq, hr_eq, hα_eq⟩
  -- (c) Prove 0 < v () by contradicting v () = 0 on household `true` (non-claimant)
  have hv_pos : 0 < ve pv () := by
    rcases hv_nn.lt_or_eq with hpos | hv0
    · exact hpos
    · exfalso
      have hv0_eq : ve pv () = 0 := hv0.symm
      have hp0_eq : pg pv (false, ()) = 1 := by linarith
      have hH_le : (∑ i : Bool, h i ()) * (3 / 2) ≤ 1 := by
        have hc := hc0J ()
        simpa [hu_eq.2.2] using hc
      have hh_true_le : h true () ≤ 2 / 3 := by
        have h0 : 0 ≤ h false () := (h5 false).2.1 ()
        have hsum : ∑ i : Bool, h i () = h false () + h true () := by simp [add_comm]
        linarith
      have hbind_t := hsm.2.1 true
      have hq_val : ve pv () * (u ()).1 () + ∑ d ∈ witnessEconomy.laterDates,
          val (blockD pv false) ((u ()).2.1 d) = 1 / 2 := by
        rw [hlater, Finset.sum_singleton, hval_false, hv0_eq, hp0_eq, hu_eq.2.1]
        ring
      have hdiv_val : (u ()).1 () * vd (pg pv) true (y ())
          + (val (blockD pv true) ((u ()).2.1 true)
            - (1 - witnessEconomy.βe () (u ()).2.2) * val (blockD pv true) (witnessEconomy.Lhon () true)
            - witnessEconomy.αe () (u ()).2.2 * val (blockD pv true) (witnessEconomy.Lfal () true))
          = 25 / 4 := by
        rw [hvd_true, hval_true, hval_true, hval_true, hy_eq, hu_eq.1, hu_eq.2.1, hu_eq.2.2]
        change (3 / 2 : ℝ) * 4 + (1 / 2 - (1 - 1 / 2) * (1 / 2) - (1 - 1) * (1 / 2)) = 25 / 4
        norm_num
      have hx0_eq : x true (false, ()) = 11 / 2 - (1 / 2) * h true () := by
        have hb0 := hbind_t.1
        change vd (pg pv) false (x true) + ∑ f : Unit, ((∑ j : Unit, ve pv j * (u f).1 j)
              + ∑ d ∈ witnessEconomy.laterDates, val (blockD pv false) ((u f).2.1 d)) * h true f
            = vd (pg pv) false (witnessEconomy.ω true)
              + ∑ j : Unit, witnessEconomy.θ₀ true j * (ve pv j + vd (pg pv) false (y j)) at hb0
        simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at hb0
        rw [hq_val, hvd_false, hvd_false, hvd_false, hy_eq, hp0_eq, hv0_eq] at hb0
        change 1 * x true (false, ()) + (1 / 2) * h true () = 1 * 6 + (1 / 2) * (0 + 1 * (-1)) at hb0
        linarith
      have hx1_eq : x true (true, ()) = 1 + (25 / 4) * h true () := by
        have hb1 := hbind_t.2 true (by decide)
        change vd (pg pv) true (x true) = vd (pg pv) true (witnessEconomy.ω true)
            + ∑ f : Unit, ((∑ k : Bool, h k f) * witnessEconomy.γ true f true *
                ((1 - witnessEconomy.βe f (u f).2.2) * val (blockD pv true) (witnessEconomy.Lhon f true))
              + h true f * ((∑ j : Unit, (u f).1 j * vd (pg pv) true (y j))
                + (val (blockD pv true) ((u f).2.1 true)
                  - (1 - witnessEconomy.βe f (u f).2.2) * val (blockD pv true) (witnessEconomy.Lhon f true)
                  - witnessEconomy.αe f (u f).2.2 * val (blockD pv true) (witnessEconomy.Lfal f true)))) at hb1
        simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at hb1
        rw [hdiv_val, hvd_true, hvd_true] at hb1
        change x true (true, ()) = 1 + ((∑ k : Bool, h k ()) * 0 *
            ((1 - witnessEconomy.βe () (u ()).2.2) * val (blockD pv true) (witnessEconomy.Lhon () true))
          + h true () * (25 / 4)) at hb1
        linarith
      -- Deviate to h' = h true () + 1/10, x0' = x0 - 1/20, x1' = x1 + 5/8
      let x' : Bool × Unit → ℝ := fun s =>
        if s.1 then x true (true, ()) + 5 / 8 else x true (false, ()) - 1 / 20
      let h' : Unit → ℝ := fun _ => h true () + 1 / 10
      have hx0_ge : 31 / 6 ≤ x true (false, ()) := by linarith
      have hx1_le : x true (true, ()) ≤ 31 / 6 := by linarith
      have hx'0 : ∀ s, 0 ≤ x' s := fun ⟨d, _⟩ => by
        cases d
        · simp only [x', Bool.false_eq_true, ite_false]; linarith
        · simp only [x', ite_true]; linarith [(h5 true).1 (true, ())]
      have hh'0 : ∀ f, 0 ≤ h' f := fun _ => by simp only [h']; linarith [(h5 true).2.1 ()]
      have hb0' : vd (pg pv) false x' + ∑ f : Unit, ((∑ j : Unit, ve pv j * (u f).1 j)
            + ∑ d ∈ witnessEconomy.laterDates, val (blockD pv false) ((u f).2.1 d)) * h' f
          ≤ vd (pg pv) false (witnessEconomy.ω true)
            + ∑ j : Unit, witnessEconomy.θ₀ true j * (ve pv j + vd (pg pv) false (y j)) := by
        simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
        rw [hq_val, hvd_false, hvd_false, hvd_false, hy_eq, hp0_eq, hv0_eq]
        change 1 * (x true (false, ()) - 1 / 20) + (1 / 2) * (h true () + 1 / 10)
          ≤ 1 * 6 + (1 / 2) * (0 + 1 * (-1))
        linarith
      have hb1' : ∀ d, d ≠ false → vd (pg pv) d x'
          ≤ vd (pg pv) d (witnessEconomy.ω true) +
            ∑ f : Unit, ((∑ k : Bool, h k f) * witnessEconomy.γ true f d *
                ((1 - witnessEconomy.βe f (u f).2.2) * val (blockD pv d) (witnessEconomy.Lhon f d))
              + h' f * ((∑ j : Unit, (u f).1 j * vd (pg pv) d (y j))
                + (val (blockD pv d) ((u f).2.1 d)
                  - (1 - witnessEconomy.βe f (u f).2.2) * val (blockD pv d) (witnessEconomy.Lhon f d)
                  - witnessEconomy.αe f (u f).2.2 * val (blockD pv d) (witnessEconomy.Lfal f d)))) := by
        intro d hd
        have hdt : d = true := by cases d with | false => exact absurd rfl hd | true => rfl
        subst hdt
        simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
        rw [hdiv_val, hvd_true, hvd_true]
        change x true (true, ()) + 5 / 8 ≤ 1 + ((∑ k : Bool, h k ()) * 0 *
            ((1 - witnessEconomy.βe () (u ()).2.2) * val (blockD pv true) (witnessEconomy.Lhon () true))
          + (h true () + 1 / 10) * (25 / 4))
        linarith
      have hopt := (h5 true).2.2.2.2.1 x' h' hx'0 hh'0 hb0' hb1'
      -- Show witnessU (x true) < witnessU x' via 1 + t ≤ exp t
      have hexp1 : (13 : ℝ) / 8 ≤ Real.exp (5 / 8) := by
        have h := Real.add_one_le_exp (5 / 8 : ℝ); linarith
      have hexp_neg1 : Real.exp (-(5 / 8 : ℝ)) ≤ 8 / 13 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      have hexp2 : (19 : ℝ) / 20 ≤ Real.exp (-(1 / 20 : ℝ)) := by
        have h := Real.add_one_le_exp (-(1 / 20 : ℝ)); linarith
      have hexp_pos2 : Real.exp (1 / 20 : ℝ) ≤ 20 / 19 := by
        have h := inv_anti₀ (by norm_num : (0 : ℝ) < 19 / 20) hexp2
        rw [← Real.exp_neg, neg_neg] at h
        linarith
      have he_cmp : Real.exp (-x true (false, ())) ≤ Real.exp (-x true (true, ())) :=
        Real.exp_le_exp.2 (by linarith)
      have he_pos : 0 < Real.exp (-x true (true, ())) := Real.exp_pos _
      have he0_pos : 0 < Real.exp (-x true (false, ())) := Real.exp_pos _
      have hsplit0 : Real.exp (-(x true (false, ()) - 1 / 20))
          = Real.exp (-x true (false, ())) * Real.exp (1 / 20) := by
        rw [← Real.exp_add]; congr 1; ring
      have hsplit1 : Real.exp (-(x true (true, ()) + 5 / 8))
          = Real.exp (-x true (true, ())) * Real.exp (-(5 / 8)) := by
        rw [← Real.exp_add]; congr 1; ring
      change witnessU x' ≤ witnessU (x true) at hopt
      unfold witnessU at hopt
      simp only [x', Bool.false_eq_true, ite_false, ite_true] at hopt
      rw [hsplit0, hsplit1] at hopt
      nlinarith
  -- (d) Deduce A = 1, H = 2/3, R = 1/3, B > 0, honP, IC, and exact clearing
  have hA1 : (∑ i : Bool, h i ()) * (u ()).1 () = 1 := by
    have hc := hsm.2.2.2.1 ()
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hc
    rcases mul_eq_zero.1 hc with hv0 | h1m
    · exact absurd hv0 hv_pos.ne'
    · linarith
  have hH_eq : (∑ i : Bool, h i ()) = 2 / 3 := by
    rw [hu_eq.2.2] at hA1; linarith
  have hR_eq : (∑ i : Bool, h i ()) * (u ()).2.1 true () = 1 / 3 := by
    rw [hH_eq, hu_eq.2.1]; norm_num
  have hB_pos : 0 < ∑ i : Bool, (ve pv () * (u ()).1 ()
      + pg pv (false, ()) * (u ()).2.1 true ()) * h i () := by
    rw [← Finset.mul_sum, hH_eq, hu_eq.2.2, hu_eq.2.1]
    nlinarith
  have hfl0 : ∀ (f : Unit) (d : Bool), d ≠ false →
      witnessEconomy.αe f (u f).2.2 * val (blockD pv d) (witnessEconomy.Lfal f d) = 0 := by
    intro ⟨⟩ d _
    rw [hu_eq.1]
    change (1 - (1 : ℝ)) * val (blockD pv d) (witnessEconomy.Lfal () d) = 0
    ring
  have hex0 := hsm.2.2.1 ()
  rw [hlater] at hex0
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hex0
  have hex1 := hsm.2.2.2.2 (fun ⟨⟩ => by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    exact hA1) hfl0 true (by decide) ()
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hex1
  refine ⟨pv, hpv, x, h, y, u, ⟨hp0_pos, by linarith, hv_pos⟩, hy_eq, hA1, hH_eq, hB_pos, hR_eq,
    ?_, ?_, hex0, hex1⟩
  · unfold ClaimsIncentive.gain
    rw [hu_eq.1, hp1]
    change (1 - (1 - (1 - (1 : ℝ)))) * (1 * (1 / 2)) - (1 - (1 - 1)) * (1 * (1 / 2)) < 0
    norm_num
  · rw [hH_eq, hu_eq.1, hp1]
    change (2 / 3 : ℝ) * ((1 - 1 / 2) * (1 * (1 / 2))) = 1 / 6
    norm_num

end ActiveWitness

end IntegratedOwnershipEconomy

#print axioms IntegratedOwnershipEconomy.OwnershipEconomy.integrated_bounded
#print axioms IntegratedOwnershipEconomy.OwnershipEconomy.integrated_ownership_equilibrium
#print axioms IntegratedOwnershipEconomy.fundSet_Y_op
#print axioms IntegratedOwnershipEconomy.integrated_energy_ownership_equilibrium
#print axioms IntegratedOwnershipEconomy.strict_monotone_clearing
#print axioms IntegratedOwnershipEconomy.active_economy_witness

