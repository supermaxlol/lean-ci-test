import Mathlib

/-! Stage 726 (draft): optimal policies exist in size-reactive environments, finite horizon (708's open item).

708 showed that when the environment reacts to the SIZE of a household's position the optimal rate depends on
wealth. Here: an optimal plan still exists. State `x` (wealth and environment, any topological space), actions in a
fixed nonempty compact set `A` (consumption rate and portfolio shares), deterministic transition `f x a` (which may
depend on size, e.g. price impact), period reward `r x a` and terminal value `g`, all continuous.

(i)   `V`: backward induction, `V 0 = g`, `V (n+1) x = sup_{a∈A} (r x a + V n (f x a))`.
(ii)  `V_cont`: every `V n` is continuous (maximum theorem on a fixed compact set).
(iii) `plan_le`: every feasible plan earns at most `V n x`.
(iv)  `plan_attains`: some feasible plan earns exactly `V n x`, so an optimal plan exists and `V` is the optimal
      value.
Instance (708): log rewards are continuous once the consumption rate is kept in `[δ, 1 − δ]` and wealth stays
positive; the truncation is an assumption here, removing it (showing the optimum is interior) is not done.
Not claimed: stochastic transitions (expected continuation; the same argument with an integral, not formalised);
infinite horizon.
Status: PROVED ON PAPER, Lean draft not yet compiled. 
Update 2026-12-02: closed by later stages: log without truncation; infinite horizon; stochastic (735, 736, 739, 740, 744).
-/
noncomputable section
open Set

namespace FiniteHorizonOpt

variable {X Act : Type*} [TopologicalSpace X] [TopologicalSpace Act]

/-- (i) Backward induction. -/
def V (A : Set Act) (r : X → Act → ℝ) (f : X → Act → X) (g : X → ℝ) : ℕ → X → ℝ
  | 0 => g
  | n + 1 => fun x => sSup ((fun a => r x a + V A r f g n (f x a)) '' A)

/-- Total reward of an open-loop plan. -/
def tot (r : X → Act → ℝ) (f : X → Act → X) (g : X → ℝ) : ℕ → X → (ℕ → Act) → ℝ
  | 0 => fun x _ => g x
  | n + 1 => fun x p => r x (p 0) + tot r f g n (f x (p 0)) (fun i => p (i + 1))

variable {A : Set Act} {r : X → Act → ℝ} {f : X → Act → X} {g : X → ℝ}

/-- (ii) Continuity of every value function. -/
theorem V_cont (hA : IsCompact A) (hr : Continuous (Function.uncurry r))
    (hf : Continuous (Function.uncurry f)) (hg : Continuous g) (n : ℕ) : Continuous (V A r f g n) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    show Continuous fun x => sSup ((fun a => r x a + V A r f g n (f x a)) '' A)
    exact hA.continuous_sSup (f := fun x a => r x a + V A r f g n (f x a)) (hr.add (ih.comp hf))

lemma bdd (hA : IsCompact A) (hr : Continuous (Function.uncurry r))
    (hf : Continuous (Function.uncurry f)) (hg : Continuous g) (n : ℕ) (x : X) :
    BddAbove ((fun a => r x a + V A r f g n (f x a)) '' A) :=
  (hA.image_of_continuousOn (((hr.comp (Continuous.prodMk_right x)).add
    ((V_cont hA hr hf hg n).comp (hf.comp (Continuous.prodMk_right x)))).continuousOn)).bddAbove

/-- (iii) No feasible plan beats the value. -/
theorem plan_le (hA : IsCompact A) (hr : Continuous (Function.uncurry r))
    (hf : Continuous (Function.uncurry f)) (hg : Continuous g) (n : ℕ) :
    ∀ x (p : ℕ → Act), (∀ i, p i ∈ A) → tot r f g n x p ≤ V A r f g n x := by
  induction n with
  | zero => intro x p _; exact le_rfl
  | succ n ih =>
    intro x p hp
    show r x (p 0) + tot r f g n (f x (p 0)) (fun i => p (i + 1)) ≤
      sSup ((fun a => r x a + V A r f g n (f x a)) '' A)
    have h1 := ih (f x (p 0)) (fun i => p (i + 1)) (fun i => hp (i + 1))
    have h2 := le_csSup (bdd hA hr hf hg n x) (⟨p 0, hp 0, rfl⟩ :
      r x (p 0) + V A r f g n (f x (p 0)) ∈ (fun a => r x a + V A r f g n (f x a)) '' A)
    linarith

/-- (iv) Some feasible plan attains the value. -/
theorem plan_attains (hA : IsCompact A) (hne : A.Nonempty) (hr : Continuous (Function.uncurry r))
    (hf : Continuous (Function.uncurry f)) (hg : Continuous g) (n : ℕ) :
    ∀ x, ∃ p : ℕ → Act, (∀ i, p i ∈ A) ∧ tot r f g n x p = V A r f g n x := by
  induction n with
  | zero =>
    intro x
    obtain ⟨a, ha⟩ := hne
    exact ⟨fun _ => a, fun _ => ha, rfl⟩
  | succ n ih =>
    intro x
    have hc : ContinuousOn (fun a => r x a + V A r f g n (f x a)) A :=
      ((hr.comp (Continuous.prodMk_right x)).add
        ((V_cont hA hr hf hg n).comp (hf.comp (Continuous.prodMk_right x)))).continuousOn
    obtain ⟨a, ha, hmax⟩ := hA.exists_isMaxOn hne hc
    obtain ⟨p', hp', hval⟩ := ih (f x a)
    refine ⟨fun i => Nat.casesOn i a p', fun i => ?_, ?_⟩
    · cases i with
      | zero => exact ha
      | succ i => exact hp' i
    · show r x a + tot r f g n (f x a) p' = sSup ((fun a => r x a + V A r f g n (f x a)) '' A)
      rw [hval]
      refine (IsGreatest.csSup_eq (s := (fun a => r x a + V A r f g n (f x a)) '' A) ⟨⟨a, ha, rfl⟩, ?_⟩).symm
      rintro _ ⟨b, hb, rfl⟩
      exact hmax hb

end FiniteHorizonOpt

end

#print axioms FiniteHorizonOpt.plan_le
#print axioms FiniteHorizonOpt.plan_attains
