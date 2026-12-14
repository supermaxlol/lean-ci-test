import EndogenousCycle

/-! Stage 600 (draft): joint failure of every risky project inside the recurring cycle, via a storage project.

Stage 491's economy (`EndogenousCycle.Economy`, the base of stages 507–524) assumes `hcov`: in every state some project
pays. It is there because the economy has no cash, so a state where everything fails would leave nothing to consume.
Here the risky projects may all fail together (no `hcov`), and a storage project is added: one unit of it pays one
in every state, at unit cost `cs` and with capacity parameters `θs, Ks > 0` like any other project. Storage pays
no interest: it returns the unit stored, nothing more. Storage is owned, not lent: the holder gets back its own unit,
so it is not a debt.

No riba condition: storage is supplied only at a price above its unit cost (stage 490 `supplyC`), so with `cs ≥ 1`
anyone holding storage paid more than the one unit it returns (`no_excess_storage`). The difference is a safekeeping
fee earned by the provider, never a fixed gain to the holder. With `cs < 1` the price could fall below one, which
would be a fixed, predetermined excess (money for more money): that case is excluded.

(i)   `withStorage`: the risky projects plus storage form a stage-491 economy; its `hcov` holds because storage pays
      in every state, and its `hpay` holds for storage in any state.
(ii)  `joint_failure_allowed`: this holds even when the risky projects all pay zero in some state.
(iii) `storage_path_exists_unique`: from positive savings there is exactly one path of savings, all positive, for every
      sequence of realised states, joint-failure states included (stage 491 `path_exists_unique`).
(v)   `no_excess`, `no_excess_storage`: any project actually held sells above its unit cost; with `cs ≥ 1`, storage
      held sells above one, its payoff in every state, so the holder never receives more than it paid.
(iv)  `storage_floor`: in a joint-failure state every household's income is its holding of storage plus its share of
      the surplus; nothing is created or owed.

Status: PROVED ON PAPER, Lean draft not yet compiled. This removes `hcov` from the stage-491 cycle. Carrying storage
through stage 507's claims and effort (`FullCycle.Setup`, whose `hcov` concerns payoffs net of claims) up to stage 524
remains OPEN; it needs storage to carry no claims and no effort, which is a modelling choice, not a new argument. -/
noncomputable section
open scoped BigOperators

namespace StorageCycle
open EndogenousCycle OverlapHeteroExistence

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- The economy with a storage project, indexed by `none`. -/
def withStorage [Nonempty Sx] (θ K c : J → ℝ) (R : Sx → J → ℝ) (π : Hh → Sx → ℝ) (ς β : Hh → ℝ) (τ b : ℝ)
    (θs Ks cs : ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j) (hc : ∀ j, 0 ≤ c j) (hR : ∀ s j, 0 ≤ R s j)
    (hpay : ∀ j, ∃ s, 0 < R s j) (hθs : 0 < θs) (hKs : 0 < Ks) (hcs : 0 ≤ cs)
    (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) (hς : ∀ h, 0 ≤ ς h) (hς1 : ∑ h, ς h = 1)
    (hβ : ∀ h, 0 < β h) (hβb : ∀ h, β h ≤ b) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) : Economy Sx (Option J) Hh where
  θ := fun o => o.elim θs θ
  K := fun o => o.elim Ks K
  c := fun o => o.elim cs c
  R := fun s o => o.elim 1 (R s)
  π := π
  ς := ς
  β := β
  τ := τ
  b := b
  hθ := fun o => by cases o with | none => exact hθs | some j => exact hθ j
  hK := fun o => by cases o with | none => exact hKs | some j => exact hK j
  hc := fun o => by cases o with | none => exact hcs | some j => exact hc j
  hR := fun s o => by cases o with | none => exact zero_le_one | some j => exact hR s j
  hcov := fun _ => ⟨none, one_pos⟩
  hpay := fun o => by
    cases o with
    | none => exact ⟨Classical.arbitrary Sx, one_pos⟩
    | some j => exact hpay j
  hπ := hπ
  hπ1 := hπ1
  hς := hς
  hς1 := hς1
  hβ := hβ
  hβb := hβb
  hτ0 := hτ0
  hτ1 := hτ1

/-- (ii) Storage pays in a state where every risky project fails. -/
theorem joint_failure_allowed [Nonempty Sx] {θ K c : J → ℝ} {R : Sx → J → ℝ} {π : Hh → Sx → ℝ} {ς β : Hh → ℝ}
    {τ b θs Ks cs : ℝ} {hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0 hτ1} {s : Sx}
    (_hfail : ∀ j, R s j = 0) :
    (withStorage θ K c R π ς β τ b θs Ks cs hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0 hτ1).R s none
      = 1 ∧
    ∀ j, (withStorage θ K c R π ς β τ b θs Ks cs hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0 hτ1).R s
      (some j) = 0 :=
  ⟨rfl, fun j => _hfail j⟩

/-- (iii) Exactly one positive savings path, joint-failure states included. -/
theorem storage_path_exists_unique [Nonempty Sx] [Nonempty Hh] {θ K c : J → ℝ} {R : Sx → J → ℝ}
    {π : Hh → Sx → ℝ} {ς β : Hh → ℝ} {τ b θs Ks cs : ℝ} (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    (hc : ∀ j, 0 ≤ c j) (hR : ∀ s j, 0 ≤ R s j) (hpay : ∀ j, ∃ s, 0 < R s j) (hθs : 0 < θs) (hKs : 0 < Ks)
    (hcs : 0 ≤ cs) (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) (hς : ∀ h, 0 ≤ ς h)
    (hς1 : ∑ h, ς h = 1) (hβ : ∀ h, 0 < β h) (hβb : ∀ h, β h ≤ b) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {S0 : Hh → ℝ} (hS0 : ∀ h, 0 < S0 h) (ω : ℕ → Sx) :
    let E := withStorage θ K c R π ς β τ b θs Ks cs hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0 hτ1
    ∃ S : ℕ → Hh → ℝ, (S 0 = S0 ∧ ∀ t, Step E (S t) (ω t) (S (t + 1))) ∧
      (∀ t h, 0 < S t h) ∧
      ∀ T : ℕ → Hh → ℝ, (T 0 = S0 ∧ ∀ t, Step E (T t) (ω t) (T (t + 1))) → T = S :=
  path_exists_unique _ hS0 ω

/-- (iv) In a joint-failure state, gross payoff of any holding is its storage holding. -/
theorem storage_floor [Nonempty Sx] {θ K c : J → ℝ} {R : Sx → J → ℝ} {π : Hh → Sx → ℝ} {ς β : Hh → ℝ}
    {τ b θs Ks cs : ℝ} {hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0 hτ1} {s : Sx}
    (hfail : ∀ j, R s j = 0) (x : Option J → ℝ) :
    ∑ o, x o * (withStorage θ K c R π ς β τ b θs Ks cs hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0
      hτ1).R s o = x none := by
  rw [Fintype.sum_option]
  simp [withStorage, hfail]

/-- (v) Any project held in equilibrium sells above its unit cost. -/
theorem no_excess {Jx : Type*} [Fintype Jx] {E : Economy Sx Jx Hh} {S : Hh → ℝ} {q : Jx → ℝ} {u : Hh → Jx → ℝ}
    (e : Eqm E S q u) {j : Jx} (hj : 0 < ∑ h, u h j) : E.c j < q j := by
  rw [e.clears j] at hj
  unfold supplyC at hj
  by_contra hle
  push Not at hle
  rw [max_eq_right (by linarith : q j - E.c j ≤ 0), mul_zero] at hj
  linarith [min_le_left (0 : ℝ) (E.K j)]

/-- (v) With `cs ≥ 1`, storage that is held cost more than the one unit it returns in every state: no fixed excess. -/
theorem no_excess_storage [Nonempty Sx] {θ K c : J → ℝ} {R : Sx → J → ℝ} {π : Hh → Sx → ℝ} {ς β : Hh → ℝ}
    {τ b θs Ks cs : ℝ} {hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0 hτ1}
    (hcs1 : 1 ≤ cs) {S : Hh → ℝ} {q : Option J → ℝ} {u : Hh → Option J → ℝ}
    (e : Eqm (withStorage θ K c R π ς β τ b θs Ks cs hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0 hτ1)
      S q u)
    (hheld : 0 < ∑ h, u h none) (s : Sx) :
    (withStorage θ K c R π ς β τ b θs Ks cs hθ hK hc hR hpay hθs hKs hcs hπ hπ1 hς hς1 hβ hβb hτ0 hτ1).R s none
      < q none := by
  have := no_excess e hheld
  change 1 < q none
  change cs < q none at this
  linarith

end StorageCycle

end

#print axioms StorageCycle.withStorage
#print axioms StorageCycle.storage_path_exists_unique
#print axioms StorageCycle.storage_floor
#print axioms StorageCycle.no_excess
#print axioms StorageCycle.no_excess_storage
