import PrimaryCRRAFormation

/-! Stage 413: audit attestation and dispute resolution for protection claims.

A protection pool holds `funds` and `n` claims. Each claim moves through

  filed → approved → (paid | disputed → (upheld → paid | rejected)),  filed → rejected.

Two external facts enter only as predicates supplied from outside the software:
`attests i` (an independent auditor attests the loss of claim `i`) and `upholds i` (the
arbiter rules for the claimant in a dispute). The software can only *require* them for a
transition; it cannot make them true, and nothing here proves they are true in the world.

Proved for every state reachable from the initial state (all claims filed):

(i) conservation: pool funds plus the total paid out equal the initial funds, so the pool
    never pays more than it holds;
(ii) provenance: every approved, disputed, upheld or paid claim was attested;
(iii) due process: a claim that was ever disputed is paid only if the arbiter upheld it,
     and a disputed claim is never paid while the dispute is open;
(iv) examples: an attested, disputed and upheld claim is paid; a disputed claim that the
     arbiter rejects is never paid and the funds are unchanged.

Not modelled: dispute windows in time (payment closes the window here), appeals, auditor
or arbiter incentives and collusion, identity of the parties (see the accepted
authority/evidence modules for authenticated actors). -/

namespace DisputeAudit

inductive Status | filed | approved | disputed | upheld | paid | rejected
  deriving DecidableEq

structure Claim where
  amount : ℕ
  st : Status
  wasDisputed : Bool

structure State (n : ℕ) where
  funds : ℕ
  claims : Fin n → Claim

variable {n : ℕ}

def setClaim (s : State n) (i : Fin n) (c : Claim) : State n :=
  { s with claims := Function.update s.claims i c }

inductive Step (attests upholds : Fin n → Prop) : State n → State n → Prop
  | approve (s : State n) (i : Fin n) (h : (s.claims i).st = .filed) (ha : attests i) :
      Step attests upholds s (setClaim s i { s.claims i with st := .approved })
  | reject (s : State n) (i : Fin n) (h : (s.claims i).st = .filed) :
      Step attests upholds s (setClaim s i { s.claims i with st := .rejected })
  | dispute (s : State n) (i : Fin n) (h : (s.claims i).st = .approved) :
      Step attests upholds s
        (setClaim s i { s.claims i with st := .disputed, wasDisputed := true })
  | uphold (s : State n) (i : Fin n) (h : (s.claims i).st = .disputed) (hr : upholds i) :
      Step attests upholds s (setClaim s i { s.claims i with st := .upheld })
  | reverse (s : State n) (i : Fin n) (h : (s.claims i).st = .disputed) (hr : ¬ upholds i) :
      Step attests upholds s (setClaim s i { s.claims i with st := .rejected })
  | pay (s : State n) (i : Fin n)
      (h : (s.claims i).st = .approved ∨ (s.claims i).st = .upheld)
      (hf : (s.claims i).amount ≤ s.funds) :
      Step attests upholds s
        { funds := s.funds - (s.claims i).amount,
          claims := Function.update s.claims i { s.claims i with st := .paid } }

inductive Reachable (attests upholds : Fin n → Prop) (s0 : State n) : State n → Prop
  | refl : Reachable attests upholds s0 s0
  | step {s t : State n} : Reachable attests upholds s0 s → Step attests upholds s t →
      Reachable attests upholds s0 t

/-- Amount paid on claim `i`. -/
def paidAmt (s : State n) (i : Fin n) : ℕ :=
  if (s.claims i).st = .paid then (s.claims i).amount else 0

def initial (funds : ℕ) (amt : Fin n → ℕ) : State n :=
  ⟨funds, fun i => ⟨amt i, .filed, false⟩⟩

/-- The invariant. -/
def Inv (attests upholds : Fin n → Prop) (f0 : ℕ) (s : State n) : Prop :=
  s.funds + ∑ i, paidAmt s i = f0 ∧
  (∀ i, (s.claims i).st = .approved ∨ (s.claims i).st = .disputed ∨
      (s.claims i).st = .upheld ∨ (s.claims i).st = .paid → attests i) ∧
  (∀ i, (s.claims i).wasDisputed = true →
      (s.claims i).st = .disputed ∨ (s.claims i).st = .rejected ∨
        (upholds i ∧ ((s.claims i).st = .upheld ∨ (s.claims i).st = .paid)))

theorem inv_initial (attests upholds : Fin n → Prop) (f0 : ℕ) (amt : Fin n → ℕ) :
    Inv attests upholds f0 (initial f0 amt) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [initial, paidAmt]
  · intro i h; simp [initial] at h
  · intro i h; simp [initial] at h

/-- Changing one claim that is not paid, to a status that is not paid, leaves the paid
total unchanged. -/
theorem sum_set_unpaid (s : State n) (j : Fin n) (c : Claim)
    (h1 : (s.claims j).st ≠ .paid) (h2 : c.st ≠ .paid) :
    ∑ i, paidAmt (setClaim s j c) i = ∑ i, paidAmt s i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij; simp [paidAmt, setClaim, h1, h2]
  · simp [paidAmt, setClaim, Function.update_of_ne hij]

theorem inv_step {attests upholds : Fin n → Prop} {f0 : ℕ} {s t : State n}
    (hs : Inv attests upholds f0 s) (hst : Step attests upholds s t) :
    Inv attests upholds f0 t := by
  obtain ⟨hc, ha, hd⟩ := hs
  cases hst with
  | approve j h hatt =>
    refine ⟨?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [show (setClaim s j _).funds = s.funds from rfl,
        sum_set_unpaid s j _ (by simp [h]) (by simp)]; exact hc
    · by_cases hij : i = j
      · subst hij; exact hatt
      · simp only [setClaim, Function.update_of_ne hij] at hi; exact ha i hi
    · by_cases hij : i = j
      · subst hij; simp only [setClaim, Function.update_self] at hi ⊢
        have := hd i hi; rw [h] at this; simp at this
      · simp only [setClaim, Function.update_of_ne hij] at hi ⊢; exact hd i hi
  | reject j h =>
    refine ⟨?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [show (setClaim s j _).funds = s.funds from rfl,
        sum_set_unpaid s j _ (by simp [h]) (by simp)]; exact hc
    · by_cases hij : i = j
      · subst hij; simp [setClaim] at hi
      · simp only [setClaim, Function.update_of_ne hij] at hi; exact ha i hi
    · by_cases hij : i = j
      · subst hij; simp [setClaim]
      · simp only [setClaim, Function.update_of_ne hij] at hi ⊢; exact hd i hi
  | dispute j h =>
    refine ⟨?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [show (setClaim s j _).funds = s.funds from rfl,
        sum_set_unpaid s j _ (by simp [h]) (by simp)]; exact hc
    · by_cases hij : i = j
      · subst hij; exact ha i (Or.inl h)
      · simp only [setClaim, Function.update_of_ne hij] at hi; exact ha i hi
    · by_cases hij : i = j
      · subst hij; simp [setClaim]
      · simp only [setClaim, Function.update_of_ne hij] at hi ⊢; exact hd i hi
  | uphold j h hr =>
    refine ⟨?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [show (setClaim s j _).funds = s.funds from rfl,
        sum_set_unpaid s j _ (by simp [h]) (by simp)]; exact hc
    · by_cases hij : i = j
      · subst hij; exact ha i (Or.inr (Or.inl h))
      · simp only [setClaim, Function.update_of_ne hij] at hi; exact ha i hi
    · by_cases hij : i = j
      · subst hij; simp [setClaim, hr]
      · simp only [setClaim, Function.update_of_ne hij] at hi ⊢; exact hd i hi
  | reverse j h hr =>
    refine ⟨?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [show (setClaim s j _).funds = s.funds from rfl,
        sum_set_unpaid s j _ (by simp [h]) (by simp)]; exact hc
    · by_cases hij : i = j
      · subst hij; simp [setClaim] at hi
      · simp only [setClaim, Function.update_of_ne hij] at hi; exact ha i hi
    · by_cases hij : i = j
      · subst hij; simp [setClaim]
      · simp only [setClaim, Function.update_of_ne hij] at hi ⊢; exact hd i hi
  | pay j h hf =>
    have hnp : (s.claims j).st ≠ .paid := by rcases h with h | h <;> simp [h]
    refine ⟨?_, fun i hi => ?_, fun i hi => ?_⟩
    · have hsum : ∑ i, paidAmt ⟨s.funds - (s.claims j).amount,
          Function.update s.claims j { s.claims j with st := .paid }⟩ i
          = ∑ i, (paidAmt s i + if i = j then (s.claims j).amount else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : i = j
        · subst hij; simp [paidAmt, hnp]
        · simp [paidAmt, hij]
      rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
      simp only [Finset.mem_univ, ite_true]
      omega
    · by_cases hij : i = j
      · subst hij; exact ha i (by rcases h with h | h <;> simp [h])
      · simp only [Function.update_of_ne hij] at hi; exact ha i hi
    · by_cases hij : i = j
      · subst hij
        simp only [Function.update_self] at hi ⊢
        rcases hd i hi with h' | h' | ⟨hu, _⟩
        · rcases h with h | h <;> rw [h] at h' <;> cases h'
        · rcases h with h | h <;> rw [h] at h' <;> cases h'
        · exact Or.inr (Or.inr ⟨hu, by simp⟩)
      · simp only [Function.update_of_ne hij] at hi ⊢; exact hd i hi

theorem inv_reachable {attests upholds : Fin n → Prop} (f0 : ℕ) (amt : Fin n → ℕ)
    {s : State n} (hr : Reachable attests upholds (initial f0 amt) s) :
    Inv attests upholds f0 s := by
  induction hr with
  | refl => exact inv_initial attests upholds f0 amt
  | step _ hst ih => exact inv_step ih hst

/-- Conservation: funds plus payouts equal initial funds. -/
theorem conservation {attests upholds : Fin n → Prop} (f0 : ℕ) (amt : Fin n → ℕ)
    {s : State n} (hr : Reachable attests upholds (initial f0 amt) s) :
    s.funds + ∑ i, paidAmt s i = f0 :=
  (inv_reachable f0 amt hr).1

theorem paid_le_funds {attests upholds : Fin n → Prop} (f0 : ℕ) (amt : Fin n → ℕ)
    {s : State n} (hr : Reachable attests upholds (initial f0 amt) s) :
    ∑ i, paidAmt s i ≤ f0 := by
  have := conservation f0 amt hr; omega

/-- Provenance: a paid claim was attested. -/
theorem paid_attested {attests upholds : Fin n → Prop} (f0 : ℕ) (amt : Fin n → ℕ)
    {s : State n} (hr : Reachable attests upholds (initial f0 amt) s) (i : Fin n)
    (hp : (s.claims i).st = .paid) : attests i :=
  (inv_reachable f0 amt hr).2.1 i (Or.inr (Or.inr (Or.inr hp)))

/-- Due process: a disputed claim that was paid was upheld by the arbiter. -/
theorem paid_disputed_upheld {attests upholds : Fin n → Prop} (f0 : ℕ) (amt : Fin n → ℕ)
    {s : State n} (hr : Reachable attests upholds (initial f0 amt) s) (i : Fin n)
    (hp : (s.claims i).st = .paid) (hw : (s.claims i).wasDisputed = true) : upholds i := by
  rcases (inv_reachable f0 amt hr).2.2 i hw with h | h | ⟨hu, _⟩
  · rw [hp] at h; cases h
  · rw [hp] at h; cases h
  · exact hu

/-- An open dispute blocks payment: no `pay` step applies to a disputed claim. -/
theorem no_pay_while_disputed (s : State n) (i : Fin n)
    (hd : (s.claims i).st = .disputed) :
    ¬ ((s.claims i).st = .approved ∨ (s.claims i).st = .upheld) := by
  rw [hd]; simp

/-! ### Examples: one claim of 3 from a pool of 10 -/

def ex0 : State 1 := initial 10 (fun _ => 3)

/-- Attested, disputed, upheld, paid: funds fall to 7. -/
theorem example_upheld_paid :
    ∃ s, Reachable (fun _ => True) (fun _ => True) ex0 s ∧
      s.funds = 7 ∧ (s.claims 0).st = .paid := by
  let s1 := setClaim ex0 0 { ex0.claims 0 with st := .approved }
  let s2 := setClaim s1 0 { s1.claims 0 with st := .disputed, wasDisputed := true }
  let s3 := setClaim s2 0 { s2.claims 0 with st := .upheld }
  have r1 : Reachable (fun _ => True) (fun _ => True) ex0 s1 :=
    .step .refl (.approve ex0 0 rfl trivial)
  have r2 : Reachable (fun _ => True) (fun _ => True) ex0 s2 :=
    .step r1 (.dispute s1 0 (by simp [s1, setClaim]))
  have r3 : Reachable (fun _ => True) (fun _ => True) ex0 s3 :=
    .step r2 (.uphold s2 0 (by simp [s2, setClaim]) trivial)
  refine ⟨_, .step r3 (.pay s3 0 (Or.inr (by simp [s3, setClaim]))
    (by simp [s3, s2, s1, setClaim, ex0, initial])), ?_, ?_⟩
  · simp [s3, s2, s1, setClaim, ex0, initial]
  · simp

/-- If the arbiter rejects, the claim can never be paid, from any later state. -/
theorem example_reversed_never_paid {attests : Fin 1 → Prop} {s : State 1}
    (hr : Reachable attests (fun _ => False) ex0 s) (hw : (s.claims 0).wasDisputed = true) :
    (s.claims 0).st ≠ .paid := fun hp =>
  paid_disputed_upheld 10 (fun _ => 3) hr 0 hp hw


/-- Non-vacuity witness for `conservation`: the stage's example path
(one claim of `3`, pool funds `10`, attested, disputed, upheld, paid)
reaches a state with funds `7` and the claim paid, and there
`funds + ∑ i : Fin 1, paidAmt s i = 10` with total paid `3`, by
`conservation` applied to that reachable state. -/
theorem witness_conservation :
    ∃ s : State 1, Reachable (fun _ => True) (fun _ => True) ex0 s ∧
      s.funds = 7 ∧ (s.claims 0).st = .paid ∧
      s.funds + ∑ i : Fin 1, paidAmt s i = 10 ∧
      ∑ i : Fin 1, paidAmt s i = 3 := by
  obtain ⟨s, hr, hf, hp⟩ := example_upheld_paid
  have hcons := conservation 10 (fun _ => 3) hr
  exact ⟨s, hr, hf, hp, hcons, by omega⟩

/-- NEGATIVE for `conservation`, dropping the named hypothesis
`hr : Reachable attests upholds (initial f0 amt) s`. Same claim amount
`3` and initial funds `10`, but the state with funds `0` and the claim
already paid and disputed: it is not reachable from `ex0`, and
conservation fails there, since `0 + 3 ≠ 10`. Reachability is what
the invariant is about. -/
theorem conservation_NEGATIVE :
    ¬ Reachable (fun _ => True) (fun _ => True) ex0
      (⟨0, fun _ : Fin 1 => ⟨3, .paid, true⟩⟩ : State 1) ∧
    ¬ ((⟨0, fun _ : Fin 1 => ⟨3, .paid, true⟩⟩ : State 1).funds +
      ∑ i : Fin 1, paidAmt (⟨0, fun _ : Fin 1 => ⟨3, .paid, true⟩⟩ : State 1) i
      = 10) := by
  constructor
  · intro hr
    have h := conservation 10 (fun _ => 3) hr
    norm_num [paidAmt, Fin.sum_univ_one] at h
  · norm_num [paidAmt, Fin.sum_univ_one]
end DisputeAudit

#print axioms DisputeAudit.conservation
#print axioms DisputeAudit.paid_le_funds
#print axioms DisputeAudit.paid_attested
#print axioms DisputeAudit.paid_disputed_upheld
#print axioms DisputeAudit.example_upheld_paid
#print axioms DisputeAudit.example_reversed_never_paid
#print axioms DisputeAudit.witness_conservation
#print axioms DisputeAudit.conservation_NEGATIVE
