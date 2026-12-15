/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import MaximumTheorem
import ArrowDebreuGeneral

/-!
# Canonical model architecture (Stage 1362)

Milestone 10 (architecture and release) opens here. The closure
map records this stage as partial: duplicates audited (the
Stages 250--355 copies; the measured audit counts 292 orphans
sorted 196 intended leaves, 23 superseded, 73 should-import,
105 stage modules in Stages 250--355 of which 104 import no
local module, and 184 identical one-line definition bodies
shared by two or more modules), gap completion of the
consolidation re-routing and orphan wiring. Stage 1317
(canonical economic state, draft, prose only) leaves the
copy-equality lemmas for the Stages 250--355 copies to this
stage. This module proves the part statable inside Lean now,
on the clearest family the audit names, and formalises the
registry discipline the remaining wiring must obey. Re-routing
the remaining copies is file-by-file work on landed modules a
draft must not edit; it is the named open gap, not claimed.

The exemplar is the Arrow--Debreu toolkit. Stage 257
`MaximumTheorem` defines `argmax`, `val`, `supply`, `simplex`,
`budget`, `demand`. Stage 242 `SetValuedGND.priceAdjust` and
the root `GEOverlap.priceSimplex` / `GEOverlap.auctioneer`
define the same simplex and maximising-price correspondence
under other names. Stage 261 `ArrowDebreuGeneral` already
imports Stage 257 -- the re-routed member -- but inlines
Stage 242 and adds `ArrowDebreu.budgetW` (wealth form) and
`ArrowDebreu.budgetU` (unboxed form). Stages 260 and 278
inline the toolkit under the same fully qualified names, so
those copies cannot be imported beside the original at all:
no equality lemma can be stated between two declarations with
one name. That collision is formalised as a duplicate-name
registry, the form in which the architecture can see it.

**Results.**

* Registry discipline: `ModuleRecord`, `IsOrphan`, `Wired`,
  `orphanCheck`, `orphans`, `countSort`;
  `orphan_sort_partition` proves the three sorts partition
  the orphans, so 196/23/73-style accounting is exhaustive
  and disjoint. `DuplicateName` / `CanonicalRegistry` with
  `canonical_no_duplicate` / `duplicate_not_canonical`.
  `Acyclic` (rank decreasing along imports), `Reaches`,
  `rank_lt_of_reaches`: no self-import, no cycle.
* Wiring: `addImport`, and the headline
  `architecture_acceptance` -- wiring a provider into a
  distinct consumer of a canonical acyclic registry (provider
  ranked below consumer) keeps it canonical and acyclic,
  wires and de-orphans the provider, preserves the module
  count, and the sorts still partition the orphans. Wiring
  never unwires (`wired_addImport_of_wired`).
* Copy transport: `IdentifiedCopy` with
  `IdentifiedCopy.transport` (every predicate about the copy
  is about the original), `copies_eq`,
  `non_survivor_of_witness` (the re-routing test).
* Copy-equalities proved here: `simplex_eq_canonical`
  (Stage 257 `simplex` is the root `priceSimplex`),
  `budget_eq_budgetW` (Stage 257 `budget` is Stage 261
  `budgetW` at endowment wealth), `priceAdjust_eq_auctioneer`
  and `priceAdjust_eq_argmax` (Stage 242 `priceAdjust` is the
  root `auctioneer` at constant excess demand and Stage 257
  `argmax` of value over the simplex), `supply_eq_argmax`,
  `demand_eq_argmax`. Landed theorems re-routed through them:
  simplex convexity/compactness/nonemptiness, budget
  compactness/convexity across the two forms, auctioneer
  nonemptiness, value positivity at canonical names.

**NEGATIVE results (headline).**
`duplicate_registry_NEGATIVE`: two distinct modules defining
`MaximumTheorem.demand` (Stages 257/278) duplicate the name
and the registry is not canonical; one copy must be deleted
or renamed before any re-routing lemma can exist.
`budgetU_not_boxed_NEGATIVE`, `budgetU_unbounded_NEGATIVE`,
`budget_not_eq_budgetU_NEGATIVE`: the unboxed budget is a
drifted copy, not an equal one -- contained one way
(`budget_subset_budgetU`), but at zero prices bundles of
every size lie in it, so the box bound and compactness
argument do not survive. A named non-survivor.

**Witness.** `witness_1362`: headline hypotheses at concrete
records (toolkit 257, consumer 261 importing it, audit 1247
should-import, capstone 1290 importing 261), wiring 1247 into
1290; at two goods price `(1, 0)` in the canonical simplex,
value of `(2, 1)` there `2`, bundle `(1, 1)` in the canonical
budget at box `2`, `(1, 0)` price-adjusting for excess demand
`(2, 1)`, with both NEGATIVE legs at the same numbers.

**Supplied:** registry records and declared sorts, rank,
`defines` names, landed definitions and theorems.
**Derived:** partition, canonical, acyclicity and wiring
results, transport criterion, copy-equalities, re-routed
theorems, NEGATIVE results, witness.

**Built on.** Stage 257 `MaximumTheorem` (`argmax`, `val`,
`supply`, `simplex`, `budget`, `demand`, `val_pos`,
`budget_compact`), Stage 261
`ArrowDebreuGeneral` (`ArrowDebreu.budgetW`,
`ArrowDebreu.budgetW_convex`, `ArrowDebreu.budgetU`, and
through it Stage 242 `SetValuedGND.priceAdjust`,
`priceAdjust_nonempty`, and root
`GEOverlap.priceSimplex`, `priceSimplex_convex`,
`priceSimplex_compact`, `priceSimplex_nonempty`,
`GEOverlap.auctioneer`, `GEOverlap.exVal`). Cited as proved
there, section-implicit arguments supplied by name. Drafts
1317/1318 prose only, not imported; Stages 260/278 not
imported (same fully qualified names as Stage 257).

**Status: PARTIAL.** Registry discipline, wiring theorem,
transport criterion and toolkit copy-equalities proved here.
Not done or claimed: re-routing the remaining Stages 250--355
copies (104 self-contained modules; editing landed files is
outside a draft), deleting/renaming the Stage 260/278 inlined
copies, wiring the 73 should-import orphans, confirming the
23 superseded ones, or that the four records here are the
repository's actual import graph -- they model it, with audit
counts in prose. Draft, not integrated; CI is first compiler.

**Not claimed.** Not every duplicated definition equals its
canonical form (the unboxed budget is proved not to; other
identical-body sets unaudited here). No claim an intended
leaf should stay unimported, a superseded module is safe to
delete, or wiring preserves anything beyond
`architecture_acceptance` -- not build time, axiom
cleanliness, or truth of the wired module's statements.
-/

namespace CanonicalModelArchitecture

/-- The three sorts of the orphan audit: a module imported by
nothing is an intended leaf (capstone, atlas, boundary or
welfare endpoint), superseded (a copy whose canonical form
lives elsewhere), or one that should be imported where its
name is already cited. -/
inductive OrphanSort where
  | intendedLeaf : OrphanSort
  | superseded : OrphanSort
  | shouldImport : OrphanSort
deriving DecidableEq, Repr

#print axioms CanonicalModelArchitecture.OrphanSort

/-- One module as the architecture sees it: identity, stage,
the modules it imports, the fully qualified names it defines,
and its declared orphan sort. The sort is declared, not
derived: deciding it is the audit's judgement, recorded here
so the accounting over it can be checked. -/
structure ModuleRecord where
  moduleId : Nat
  stage : Nat
  imports : List Nat
  defines : List String
  declaredSort : OrphanSort
deriving DecidableEq, Repr

#print axioms CanonicalModelArchitecture.ModuleRecord

/-- A module is an orphan when it is in the registry and no
other module imports it. Being built is not being wired. -/
def IsOrphan (registry : List ModuleRecord) (m : ModuleRecord) : Prop :=
  m ∈ registry ∧
    ∀ n ∈ registry, n.moduleId ≠ m.moduleId → m.moduleId ∉ n.imports

#print axioms CanonicalModelArchitecture.IsOrphan

/-- A module id is wired in a registry when some other module
in the registry imports it. -/
def Wired (registry : List ModuleRecord) (providerId : Nat) : Prop :=
  ∃ n ∈ registry, n.moduleId ≠ providerId ∧ providerId ∈ n.imports

#print axioms CanonicalModelArchitecture.Wired

/-- **Orphan is unwired.** For a module in the registry, being
an orphan is exactly not being wired. -/
theorem orphan_iff_not_wired (registry : List ModuleRecord)
    (m : ModuleRecord) (hm : m ∈ registry) :
    (IsOrphan registry m ↔ ¬ Wired registry m.moduleId) := by
  constructor
  · intro horph hwired
    obtain ⟨n, hn, hne, himp⟩ := hwired
    exact horph.2 n hn hne himp
  · intro hnot
    refine ⟨hm, fun n hn hne himp => hnot ⟨n, hn, hne, himp⟩⟩

#print axioms CanonicalModelArchitecture.orphan_iff_not_wired

/-- Decidable orphan check: every module in the registry
either is this one or does not import it. -/
def orphanCheck (registry : List ModuleRecord) (m : ModuleRecord) : Bool :=
  registry.all
    (fun n : ModuleRecord =>
      decide (n.moduleId = m.moduleId ∨ m.moduleId ∉ n.imports))

#print axioms CanonicalModelArchitecture.orphanCheck

/-- The orphans of a registry, in registry order. -/
def orphans (registry : List ModuleRecord) : List ModuleRecord :=
  registry.filter (fun m : ModuleRecord => orphanCheck registry m)

#print axioms CanonicalModelArchitecture.orphans

/-- How many orphans of a registry carry a given declared
sort. -/
def countSort (registry : List ModuleRecord) (s : OrphanSort) : Nat :=
  ((orphans registry).filter
    (fun m : ModuleRecord => decide (m.declaredSort = s))).length

#print axioms CanonicalModelArchitecture.countSort

/-- Filtering a list of records by each of the three sorts
partitions it: every record carries exactly one sort. -/
theorem filter_sort_partition (l : List ModuleRecord) :
    (l.filter
        (fun m : ModuleRecord =>
          decide (m.declaredSort = OrphanSort.intendedLeaf))).length +
      (l.filter
        (fun m : ModuleRecord =>
          decide (m.declaredSort = OrphanSort.superseded))).length +
      (l.filter
        (fun m : ModuleRecord =>
          decide (m.declaredSort = OrphanSort.shouldImport))).length
      = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      cases h : a.declaredSort <;> simp [List.filter_cons, h] <;> omega

#print axioms CanonicalModelArchitecture.filter_sort_partition

/-- **The orphan sorts partition the orphans.** Intended
leaves, superseded modules and should-import modules are
exhaustive and disjoint, so an audit count in the three
sorts accounts for every orphan exactly once. -/
theorem orphan_sort_partition (registry : List ModuleRecord) :
    countSort registry OrphanSort.intendedLeaf +
      countSort registry OrphanSort.superseded +
      countSort registry OrphanSort.shouldImport
      = (orphans registry).length :=
  filter_sort_partition (orphans registry)

#print axioms CanonicalModelArchitecture.orphan_sort_partition

/-- A name is duplicated in a registry when two distinct
modules both define it. With fully qualified names this is
the collision that stops the two modules being imported
together at all. -/
def DuplicateName (registry : List ModuleRecord) (name : String) : Prop :=
  ∃ m ∈ registry, ∃ n ∈ registry,
    m.moduleId ≠ n.moduleId ∧ name ∈ m.defines ∧ name ∈ n.defines

#print axioms CanonicalModelArchitecture.DuplicateName

/-- A registry is canonical when no name is defined by two
distinct modules: every definition has one home, so a
theorem about a name is a theorem about one object. -/
def CanonicalRegistry (registry : List ModuleRecord) : Prop :=
  ∀ m ∈ registry, ∀ n ∈ registry, m.moduleId ≠ n.moduleId →
    ∀ name ∈ m.defines, name ∉ n.defines

#print axioms CanonicalModelArchitecture.CanonicalRegistry

/-- A canonical registry has no duplicated name. -/
theorem canonical_no_duplicate (registry : List ModuleRecord)
    (hcan : CanonicalRegistry registry) (name : String) :
    ¬ DuplicateName registry name := by
  rintro ⟨m, hm, n, hn, hne, hname_m, hname_n⟩
  exact hcan m hm n hn hne name hname_m hname_n

#print axioms CanonicalModelArchitecture.canonical_no_duplicate

/-- A duplicated name makes the registry non-canonical: one
of the two definitions must be deleted or renamed before
the registry can be canonical. -/
theorem duplicate_not_canonical (registry : List ModuleRecord)
    (name : String) (hdup : DuplicateName registry name) :
    ¬ CanonicalRegistry registry :=
  fun hcan => canonical_no_duplicate registry hcan name hdup

#print axioms CanonicalModelArchitecture.duplicate_not_canonical

/-- A registry is acyclic when some rank strictly decreases
along every import edge: imports always point to earlier
modules, so the dependency graph has no cycle and a build
order exists. -/
def Acyclic (registry : List ModuleRecord) : Prop :=
  ∃ rank : Nat → Nat,
    ∀ m ∈ registry, ∀ p ∈ m.imports, rank p < rank m.moduleId

#print axioms CanonicalModelArchitecture.Acyclic

/-- No module in an acyclic registry imports itself. -/
theorem acyclic_no_self_import (registry : List ModuleRecord)
    (hacyc : Acyclic registry) (m : ModuleRecord) (hm : m ∈ registry) :
    m.moduleId ∉ m.imports := by
  obtain ⟨rank, hrank⟩ := hacyc
  intro himp
  exact Nat.lt_irrefl _ (hrank m hm m.moduleId himp)

#print axioms CanonicalModelArchitecture.acyclic_no_self_import

/-- Reachability along import edges: `Reaches registry a b`
when `b` is a transitive import of `a`. -/
inductive Reaches (registry : List ModuleRecord) : Nat → Nat → Prop where
  | direct (a b : Nat) (m : ModuleRecord) (hm : m ∈ registry)
      (hid : m.moduleId = a) (himp : b ∈ m.imports) :
      Reaches registry a b
  | trans (a b c : Nat) (hab : Reaches registry a b)
      (hbc : Reaches registry b c) :
      Reaches registry a c

#print axioms CanonicalModelArchitecture.Reaches

/-- Rank strictly decreases along any import path. -/
theorem rank_lt_of_reaches {registry : List ModuleRecord}
    {rank : Nat → Nat}
    (hrank : ∀ m ∈ registry, ∀ p ∈ m.imports, rank p < rank m.moduleId)
    {a b : Nat} (h : Reaches registry a b) :
    rank b < rank a := by
  induction h with
  | direct a b m hm hid himp =>
      have hlt := hrank m hm b himp
      rw [hid] at hlt
      exact hlt
  | trans a b c hab hbc ihab ihbc =>
      exact Nat.lt_trans ihbc ihab

#print axioms CanonicalModelArchitecture.rank_lt_of_reaches

/-- No module reaches itself in an acyclic registry: the
dependency graph has no cycle of any length. -/
theorem reaches_irrefl_of_acyclic (registry : List ModuleRecord)
    (hacyc : Acyclic registry) (a : Nat) :
    ¬ Reaches registry a a := by
  obtain ⟨rank, hrank⟩ := hacyc
  intro h
  exact Nat.lt_irrefl _ (rank_lt_of_reaches hrank h)

#print axioms CanonicalModelArchitecture.reaches_irrefl_of_acyclic

/-- Wire one import edge: the consumer module gains the
provider as an import, every other record is unchanged.
This is the operation that de-orphans a should-import
module. -/
def addImport (registry : List ModuleRecord)
    (consumerId providerId : Nat) : List ModuleRecord :=
  registry.map
    (fun m : ModuleRecord =>
      if m.moduleId = consumerId
        then { m with imports := providerId :: m.imports }
        else m)

#print axioms CanonicalModelArchitecture.addImport

/-- Wiring adds no module and removes none. -/
theorem addImport_length (registry : List ModuleRecord)
    (consumerId providerId : Nat) :
    (addImport registry consumerId providerId).length = registry.length := by
  simp [addImport]

#print axioms CanonicalModelArchitecture.addImport_length

/-- Every record after wiring comes from a record before
wiring with the same id and the same defined names, and its
imports are the old imports plus possibly the new edge at
the consumer. -/
theorem mem_addImport_exists (registry : List ModuleRecord)
    (consumerId providerId : Nat) (m' : ModuleRecord)
    (hm' : m' ∈ addImport registry consumerId providerId) :
    ∃ m ∈ registry, m'.moduleId = m.moduleId ∧ m'.defines = m.defines ∧
      ∀ x ∈ m'.imports,
        x ∈ m.imports ∨ (x = providerId ∧ m.moduleId = consumerId) := by
  unfold addImport at hm'
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hm'
  by_cases h : m.moduleId = consumerId
  · refine ⟨m, hm, by simp [h], by simp [h], fun x hx => ?_⟩
    simp [h] at hx
    rcases hx with rfl | hx
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl hx
  · refine ⟨m, hm, by simp [h], by simp [h], fun x hx => ?_⟩
    simp [h] at hx
    exact Or.inl hx

#print axioms CanonicalModelArchitecture.mem_addImport_exists

/-- Every record before wiring survives wiring with the same
id and defined names, keeping its old imports, and the
consumer gains the provider. -/
theorem mem_addImport_of_mem (registry : List ModuleRecord)
    (consumerId providerId : Nat) (m : ModuleRecord)
    (hm : m ∈ registry) :
    ∃ m' ∈ addImport registry consumerId providerId,
      m'.moduleId = m.moduleId ∧ m'.defines = m.defines ∧
      (∀ x ∈ m.imports, x ∈ m'.imports) ∧
      (m.moduleId = consumerId → providerId ∈ m'.imports) := by
  unfold addImport
  refine ⟨if m.moduleId = consumerId
      then { m with imports := providerId :: m.imports } else m,
    List.mem_map.2 ⟨m, hm, rfl⟩, ?_, ?_, ?_, ?_⟩
  · by_cases h : m.moduleId = consumerId <;> simp [h]
  · by_cases h : m.moduleId = consumerId <;> simp [h]
  · intro x hx
    by_cases h : m.moduleId = consumerId <;> simp [h, hx]
  · intro h
    simp [h]

#print axioms CanonicalModelArchitecture.mem_addImport_of_mem

/-- Wiring never unwires: a wired module stays wired. -/
theorem wired_addImport_of_wired (registry : List ModuleRecord)
    (consumerId providerId wiredId : Nat)
    (hwired : Wired registry wiredId) :
    Wired (addImport registry consumerId providerId) wiredId := by
  obtain ⟨n, hn, hne, himp⟩ := hwired
  obtain ⟨n', hn', hid, -, himports, -⟩ :=
    mem_addImport_of_mem registry consumerId providerId n hn
  exact ⟨n', hn', by rw [hid]; exact hne, himports wiredId himp⟩

#print axioms CanonicalModelArchitecture.wired_addImport_of_wired

/-- The provider is wired after wiring, provided the consumer
is in the registry and is not the provider. -/
theorem provider_wired_addImport (registry : List ModuleRecord)
    (consumer provider : ModuleRecord)
    (hconsumer : consumer ∈ registry)
    (hne : consumer.moduleId ≠ provider.moduleId) :
    Wired (addImport registry consumer.moduleId provider.moduleId)
      provider.moduleId := by
  obtain ⟨c', hc', hid, -, -, hprov⟩ :=
    mem_addImport_of_mem registry consumer.moduleId provider.moduleId
      consumer hconsumer
  exact ⟨c', hc', by rw [hid]; exact hne, hprov rfl⟩

#print axioms CanonicalModelArchitecture.provider_wired_addImport

/-- The provider is no longer an orphan after wiring: its
surviving record is in the wired registry and is wired. -/
theorem provider_not_orphan_addImport (registry : List ModuleRecord)
    (consumer provider : ModuleRecord)
    (hconsumer : consumer ∈ registry) (hprovider : provider ∈ registry)
    (hne : consumer.moduleId ≠ provider.moduleId) :
    ∃ provider' ∈ addImport registry consumer.moduleId provider.moduleId,
      provider'.moduleId = provider.moduleId ∧
      ¬ IsOrphan (addImport registry consumer.moduleId provider.moduleId)
        provider' := by
  obtain ⟨provider', hprovider', hid, -, -, -⟩ :=
    mem_addImport_of_mem registry consumer.moduleId provider.moduleId
      provider hprovider
  refine ⟨provider', hprovider', hid, ?_⟩
  rw [orphan_iff_not_wired _ provider' hprovider', hid]
  intro hnot
  exact hnot
    (provider_wired_addImport registry consumer provider hconsumer hne)

#print axioms CanonicalModelArchitecture.provider_not_orphan_addImport

/-- Wiring preserves canonicity: it changes imports, not
defined names, so no duplicate name is created. -/
theorem canonical_addImport (registry : List ModuleRecord)
    (consumerId providerId : Nat)
    (hcan : CanonicalRegistry registry) :
    CanonicalRegistry (addImport registry consumerId providerId) := by
  intro m' hm' n' hn' hne name hname_m hname_n
  obtain ⟨m, hm, hid_m, hdef_m, -⟩ :=
    mem_addImport_exists registry consumerId providerId m' hm'
  obtain ⟨n, hn, hid_n, hdef_n, -⟩ :=
    mem_addImport_exists registry consumerId providerId n' hn'
  rw [hdef_m] at hname_m
  rw [hdef_n] at hname_n
  exact hcan m hm n hn (by rw [← hid_m, ← hid_n]; exact hne)
    name hname_m hname_n

#print axioms CanonicalModelArchitecture.canonical_addImport

/-- Wiring preserves acyclicity when the provider ranks below
the consumer: the new edge points to an earlier module, as
every old edge did. -/
theorem acyclic_addImport (registry : List ModuleRecord)
    (consumerId providerId : Nat) (rank : Nat → Nat)
    (hrank : ∀ m ∈ registry, ∀ p ∈ m.imports, rank p < rank m.moduleId)
    (hlt : rank providerId < rank consumerId) :
    Acyclic (addImport registry consumerId providerId) := by
  refine ⟨rank, fun m' hm' p hp => ?_⟩
  obtain ⟨m, hm, hid, -, himp⟩ :=
    mem_addImport_exists registry consumerId providerId m' hm'
  rcases himp p hp with hpold | ⟨rfl, hconsumer⟩
  · have hlt' := hrank m hm p hpold
    rw [← hid] at hlt'
    exact hlt'
  · rw [hid, hconsumer]
    exact hlt

#print axioms CanonicalModelArchitecture.acyclic_addImport

/-- **Architecture acceptance.** Wiring a provider into a
distinct consumer of a canonical registry, at a rank below
the consumer, keeps the registry canonical and acyclic,
wires the provider and de-orphans it, preserves the module
count, and the three orphan sorts still partition the
orphans. This is the acceptance test one should-import
wiring has to pass; it says nothing about the wired
module's own contents. -/
theorem architecture_acceptance (registry : List ModuleRecord)
    (consumer provider : ModuleRecord)
    (hconsumer : consumer ∈ registry) (hprovider : provider ∈ registry)
    (hne : consumer.moduleId ≠ provider.moduleId)
    (hcan : CanonicalRegistry registry)
    (rank : Nat → Nat)
    (hrank : ∀ m ∈ registry, ∀ p ∈ m.imports, rank p < rank m.moduleId)
    (hlt : rank provider.moduleId < rank consumer.moduleId) :
    CanonicalRegistry
        (addImport registry consumer.moduleId provider.moduleId) ∧
      Acyclic (addImport registry consumer.moduleId provider.moduleId) ∧
      Wired (addImport registry consumer.moduleId provider.moduleId)
        provider.moduleId ∧
      (∃ provider' ∈
          addImport registry consumer.moduleId provider.moduleId,
        provider'.moduleId = provider.moduleId ∧
        ¬ IsOrphan
            (addImport registry consumer.moduleId provider.moduleId)
            provider') ∧
      (addImport registry consumer.moduleId provider.moduleId).length
        = registry.length ∧
      countSort (addImport registry consumer.moduleId provider.moduleId)
          OrphanSort.intendedLeaf +
        countSort (addImport registry consumer.moduleId provider.moduleId)
          OrphanSort.superseded +
        countSort (addImport registry consumer.moduleId provider.moduleId)
          OrphanSort.shouldImport
        = (orphans
            (addImport registry consumer.moduleId provider.moduleId)).length :=
  ⟨canonical_addImport registry consumer.moduleId provider.moduleId hcan,
    acyclic_addImport registry consumer.moduleId provider.moduleId rank
      hrank hlt,
    provider_wired_addImport registry consumer provider hconsumer hne,
    provider_not_orphan_addImport registry consumer provider hconsumer
      hprovider hne,
    addImport_length registry consumer.moduleId provider.moduleId,
    orphan_sort_partition _⟩

#print axioms CanonicalModelArchitecture.architecture_acceptance

/-- A copy identified with its canonical object: the package
a re-routing step has to produce for each duplicated
definition before results about the copy can be read as
results about the original. -/
structure IdentifiedCopy (α : Type*) where
  canonical : α
  copy : α
  equal : copy = canonical

#print axioms CanonicalModelArchitecture.IdentifiedCopy

/-- **Transport.** Every predicate about an identified copy
is the same predicate about the canonical object. This is
the whole content of re-routing, once the equality is
proved. -/
theorem IdentifiedCopy.transport {α : Type*} (c : IdentifiedCopy α)
    (P : α → Prop) :
    (P c.copy ↔ P c.canonical) := by
  rw [c.equal]

#print axioms CanonicalModelArchitecture.IdentifiedCopy.transport

/-- Two copies of one canonical object are equal to each
other: identification is transitive through the canonical
form, so copies need not be compared pairwise. -/
theorem copies_eq {α : Type*} (c₁ c₂ : IdentifiedCopy α)
    (h : c₁.canonical = c₂.canonical) :
    c₁.copy = c₂.copy := by
  rw [c₁.equal, c₂.equal, h]

#print axioms CanonicalModelArchitecture.copies_eq

/-- **The non-survivor test.** If one point satisfies the
copy's predicate and not the canonical one, then results
proved for the copy do not all survive re-routing: the
copy was weaker or different, and the difference has to be
listed, not silently dropped. -/
theorem non_survivor_of_witness {α : Type*}
    (copyPred canonicalPred : α → Prop) (x : α)
    (hcopy : copyPred x) (hcanonical : ¬ canonicalPred x) :
    ¬ ∀ y : α, copyPred y → canonicalPred y :=
  fun h => hcanonical (h x hcopy)

#print axioms CanonicalModelArchitecture.non_survivor_of_witness

/-- The canonical price simplex: the root definition, which
Stage 242 and Stage 261 already use. -/
def canonicalSimplex (S : Type*) [Fintype S] : Set (S → ℝ) :=
  GEOverlap.priceSimplex S

#print axioms CanonicalModelArchitecture.canonicalSimplex

/-- **Copy-equality: simplex.** Stage 257's `simplex` is the
canonical simplex. The two definitions have identical
bodies under different names; this lemma is what a theorem
about one needs to become a theorem about the other. -/
theorem simplex_eq_canonical (S : Type*) [Fintype S] :
    MaximumTheorem.simplex S = canonicalSimplex S :=
  rfl

#print axioms CanonicalModelArchitecture.simplex_eq_canonical

/-- Convexity of the Stage 257 simplex, re-routed from the
root simplex theorem through the copy-equality. Stage 257
itself proves no such statement. -/
theorem simplex_convex_rerouted (S : Type*) [Fintype S] :
    Convex ℝ (MaximumTheorem.simplex S) := by
  rw [simplex_eq_canonical]
  exact GEOverlap.priceSimplex_convex (S := S)

#print axioms CanonicalModelArchitecture.simplex_convex_rerouted

/-- Compactness of the Stage 257 simplex, re-routed from the
root simplex theorem. -/
theorem simplex_compact_rerouted (S : Type*) [Fintype S] :
    IsCompact (MaximumTheorem.simplex S) := by
  rw [simplex_eq_canonical]
  exact GEOverlap.priceSimplex_compact (S := S)

#print axioms CanonicalModelArchitecture.simplex_compact_rerouted

/-- Nonemptiness of the Stage 257 simplex, re-routed from
the root simplex theorem. -/
theorem simplex_nonempty_rerouted (S : Type*) [Fintype S] [Nonempty S] :
    (MaximumTheorem.simplex S).Nonempty := by
  rw [simplex_eq_canonical]
  exact GEOverlap.priceSimplex_nonempty (S := S)

#print axioms CanonicalModelArchitecture.simplex_nonempty_rerouted

/-- The canonical value of a bundle at prices: Stage 257's
`val`, the definition Stage 261 already imports rather than
copies. -/
def canonicalVal {S : Type*} [Fintype S] (a v : S → ℝ) : ℝ :=
  MaximumTheorem.val (S := S) a v

#print axioms CanonicalModelArchitecture.canonicalVal

/-- The canonical budget set: Stage 257's boxed budget at an
endowment. -/
def canonicalBudget {S : Type*} [Fintype S]
    (M : ℝ) (ω p : S → ℝ) : Set (S → ℝ) :=
  MaximumTheorem.budget (S := S) M ω p

#print axioms CanonicalModelArchitecture.canonicalBudget

/-- **Copy-equality: budget.** The canonical budget is Stage
261's wealth-form budget `budgetW` at wealth equal to the
endowment's value. The wealth form is the generalisation;
the endowment form is its special case, and results proved
for either at that wealth are results for both. -/
theorem budget_eq_budgetW {S : Type*} [Fintype S]
    (M : ℝ) (ω p : S → ℝ) :
    canonicalBudget M ω p
      = ArrowDebreu.budgetW (S := S) M p (canonicalVal p ω) :=
  rfl

#print axioms CanonicalModelArchitecture.budget_eq_budgetW

/-- Compactness of the wealth-form budget at endowment
wealth, re-routed from Stage 257's budget compactness. -/
theorem budgetW_compact_rerouted {S : Type*} [Fintype S]
    (M : ℝ) (ω p : S → ℝ) :
    IsCompact (ArrowDebreu.budgetW (S := S) M p (canonicalVal p ω)) := by
  rw [← budget_eq_budgetW]
  exact MaximumTheorem.budget_compact (S := S) M ω p

#print axioms CanonicalModelArchitecture.budgetW_compact_rerouted

/-- Convexity of the canonical budget: Stage 261's wealth-form
convexity argument at endowment wealth, proved directly so no
nonemptiness hypothesis on the goods type is needed. -/
theorem budget_convex_rerouted {S : Type*} [Fintype S]
    (M : ℝ) (ω p : S → ℝ) :
    Convex ℝ (canonicalBudget M ω p) := by
  intro x hx y hy α β hα hβ hαβ
  have h3 : α * M + β * M = M := by
    rw [← add_mul, hαβ, one_mul]
  have h4 : α * MaximumTheorem.val p ω
      + β * MaximumTheorem.val p ω
      = MaximumTheorem.val p ω := by
    rw [← add_mul, hαβ, one_mul]
  refine ⟨fun s => ⟨?_, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hα (hx.1 s).1)
      (mul_nonneg hβ (hy.1 s).1)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hx.1 s).2 hα
    have h2 := mul_le_mul_of_nonneg_left (hy.1 s).2 hβ
    linarith
  · show MaximumTheorem.val p (α • x + β • y)
        ≤ MaximumTheorem.val p ω
    rw [MaximumTheorem.val_lin]
    have h1 := mul_le_mul_of_nonneg_left hx.2 hα
    have h2 := mul_le_mul_of_nonneg_left hy.2 hβ
    linarith

#print axioms CanonicalModelArchitecture.budget_convex_rerouted

/-- The canonical boxed budget is contained in Stage 261's
unboxed budget at the same wealth: dropping the box only
adds bundles. -/
theorem budget_subset_budgetU {S : Type*} [Fintype S]
    (M : ℝ) (ω p : S → ℝ) :
    canonicalBudget M ω p
      ⊆ ArrowDebreu.budgetU (S := S) p (canonicalVal p ω) := by
  intro x hx
  exact ⟨fun s => (hx.1 s).1, hx.2⟩

#print axioms CanonicalModelArchitecture.budget_subset_budgetU

/-- **NEGATIVE: the unboxed budget is not boxed.** At zero
prices and zero wealth the constant bundle `2` lies in
`ArrowDebreu.budgetU`, so the box bound of the canonical
budget does not survive the change to the unboxed copy. -/
theorem budgetU_not_boxed_NEGATIVE {S : Type*} [Fintype S] [Nonempty S] :
    ¬ ∀ x ∈ ArrowDebreu.budgetU (S := S) (0 : S → ℝ) 0,
      ∀ s, x s ≤ 1 := by
  obtain ⟨s0⟩ := (inferInstance : Nonempty S)
  intro h
  have hmem : (fun _ : S => (2 : ℝ))
      ∈ ArrowDebreu.budgetU (S := S) (0 : S → ℝ) 0 :=
    ⟨fun s => by norm_num, by
      simp [ArrowDebreu.budgetU, MaximumTheorem.val]⟩
  have hle := h _ hmem s0
  norm_num at hle

#print axioms CanonicalModelArchitecture.budgetU_not_boxed_NEGATIVE

/-- **NEGATIVE: the unboxed budget is unbounded.** At zero
prices, bundles of every size lie in `ArrowDebreu.budgetU`,
so no compactness argument for the boxed budget transfers
to the unboxed copy. Together with
`budget_subset_budgetU` this is the non-survivor entry for
the budget family: containment one way, equality no. -/
theorem budgetU_unbounded_NEGATIVE {S : Type*} [Fintype S] [Nonempty S]
    (M : ℝ) :
    ∃ x ∈ ArrowDebreu.budgetU (S := S) (0 : S → ℝ) 0,
      ∃ s, M < x s := by
  obtain ⟨s0⟩ := (inferInstance : Nonempty S)
  refine ⟨fun _ : S => max M 0 + 1, ⟨fun s => ?_, ?_⟩, s0, ?_⟩
  · have h := le_max_right M (0 : ℝ)
    linarith
  · simp [ArrowDebreu.budgetU, MaximumTheorem.val]
  · have h := le_max_left M (0 : ℝ)
    linarith

#print axioms CanonicalModelArchitecture.budgetU_unbounded_NEGATIVE

/-- **NEGATIVE: boxed and unboxed budgets differ.** The
canonical budget at box `1` is not the unboxed budget at
the same wealth, so the two copies are not identified and
no transport between them is available. -/
theorem budget_not_eq_budgetU_NEGATIVE {S : Type*} [Fintype S]
    [Nonempty S] :
    canonicalBudget 1 (fun _ : S => (0 : ℝ)) 0
      ≠ ArrowDebreu.budgetU (S := S) 0
          (canonicalVal 0 (fun _ : S => (0 : ℝ))) := by
  obtain ⟨s0⟩ := (inferInstance : Nonempty S)
  intro heq
  have hmem : (fun _ : S => (2 : ℝ))
      ∈ ArrowDebreu.budgetU (S := S) 0
          (canonicalVal 0 (fun _ : S => (0 : ℝ))) :=
    ⟨fun s => by norm_num, by
      simp [canonicalVal, MaximumTheorem.val]⟩
  rw [← heq] at hmem
  have hle := (hmem.1 s0).2
  norm_num at hle

#print axioms CanonicalModelArchitecture.budget_not_eq_budgetU_NEGATIVE

/-- **Copy-equality: price adjustment.** Stage 242's
`priceAdjust` is the root `auctioneer` correspondence at
constant excess demand: two names, in two modules, for the
simplex prices maximising the value of a fixed vector. -/
theorem priceAdjust_eq_auctioneer {S : Type*} [Fintype S] [Nonempty S]
    (x : S → ℝ) (p : GEOverlap.priceSimplex S) :
    SetValuedGND.priceAdjust (S := S) x
      = GEOverlap.auctioneer (S := S) (fun _ : GEOverlap.priceSimplex S => x) p :=
  rfl

#print axioms CanonicalModelArchitecture.priceAdjust_eq_auctioneer

/-- **Copy-equality: price adjustment as argmax.** Stage
242's `priceAdjust` is also Stage 257's `argmax` of value
over the canonical simplex, so the maximum-theorem
machinery and the auctioneer machinery are about one
correspondence. -/
theorem priceAdjust_eq_argmax {S : Type*} [Fintype S] [Nonempty S]
    (x p0 : S → ℝ) :
    SetValuedGND.priceAdjust (S := S) x
      = MaximumTheorem.argmax
          (fun pr : (S → ℝ) × (S → ℝ) => canonicalVal pr.2 x)
          (fun _ : S → ℝ => GEOverlap.priceSimplex S) p0 := by
  ext q
  constructor <;> intro h <;> exact ⟨h.1, h.2⟩

#print axioms CanonicalModelArchitecture.priceAdjust_eq_argmax

/-- Nonemptiness of the auctioneer form, re-routed from
Stage 242's price-adjustment nonemptiness. -/
theorem auctioneer_nonempty_rerouted {S : Type*} [Fintype S]
    [Nonempty S] (x : S → ℝ) (p : GEOverlap.priceSimplex S) :
    (GEOverlap.auctioneer (S := S) (fun _ : GEOverlap.priceSimplex S => x) p).Nonempty := by
  rw [← priceAdjust_eq_auctioneer]
  exact SetValuedGND.priceAdjust_nonempty (S := S) x

#print axioms CanonicalModelArchitecture.auctioneer_nonempty_rerouted

/-- Canonical interface: supply is `argmax` of value over the
production set (Stage 257's definition, recorded). -/
theorem supply_eq_argmax {S : Type*} [Fintype S]
    (Y : Set (S → ℝ)) (p : S → ℝ) :
    MaximumTheorem.supply (S := S) Y p
      = MaximumTheorem.argmax
          (fun pr : (S → ℝ) × (S → ℝ) => canonicalVal pr.1 pr.2)
          (fun _ : S → ℝ => Y) p :=
  rfl

#print axioms CanonicalModelArchitecture.supply_eq_argmax

/-- Canonical interface: demand is `argmax` of utility over
the canonical budget correspondence (Stage 257's definition,
recorded). -/
theorem demand_eq_argmax {S : Type*} [Fintype S]
    (U : (S → ℝ) → ℝ) (M : ℝ) (ω : S → ℝ)
    (p : ↥(MaximumTheorem.simplex S)) :
    MaximumTheorem.demand (S := S) U M ω p
      = MaximumTheorem.argmax
          (fun pr : ↥(MaximumTheorem.simplex S) × (S → ℝ) => U pr.2)
          (fun a : ↥(MaximumTheorem.simplex S) =>
            canonicalBudget M ω a.1) p :=
  rfl

#print axioms CanonicalModelArchitecture.demand_eq_argmax

/-- A strictly positive endowment has positive value at every
canonical simplex price (Stage 257, cited at the canonical
names). -/
theorem val_pos_canonical {S : Type*} [Fintype S]
    (a : S → ℝ) (ha : a ∈ canonicalSimplex S) (ω : S → ℝ)
    (hω : ∀ s, 0 < ω s) :
    0 < canonicalVal a ω :=
  MaximumTheorem.val_pos (S := S) a ha ω hω

#print axioms CanonicalModelArchitecture.val_pos_canonical

/-- The toolkit record: Stage 257, defining the canonical
names, imported by the consumer below. -/
def toolkitRecord : ModuleRecord where
  moduleId := 257
  stage := 257
  imports := []
  defines := ["MaximumTheorem.argmax", "MaximumTheorem.val",
    "MaximumTheorem.simplex", "MaximumTheorem.budget",
    "MaximumTheorem.demand"]
  declaredSort := OrphanSort.intendedLeaf

#print axioms CanonicalModelArchitecture.toolkitRecord

/-- The consumer record: Stage 261, importing the toolkit
and defining the two budget variants. -/
def consumerRecord : ModuleRecord where
  moduleId := 261
  stage := 261
  imports := [257]
  defines := ["ArrowDebreu.budgetW", "ArrowDebreu.budgetU"]
  declaredSort := OrphanSort.intendedLeaf

#print axioms CanonicalModelArchitecture.consumerRecord

/-- The audit model record: Stage 1247, importing the toolkit
in the model,
imported by nothing, declared should-import -- its vacuity
result is cited by the capstone boundaries without an
import. -/
def auditRecord : ModuleRecord where
  moduleId := 1247
  stage := 1247
  imports := [257]
  defines := ["SuppliedConsistencyAudit.hcons_unsatisfiable"]
  declaredSort := OrphanSort.shouldImport

#print axioms CanonicalModelArchitecture.auditRecord

/-- The capstone model record: Stage 1290, importing the
consumer in the model,
imported by nothing, an intended leaf. -/
def capstoneRecord : ModuleRecord where
  moduleId := 1290
  stage := 1290
  imports := [261]
  defines := ["FinalCapstone.final_capstone"]
  declaredSort := OrphanSort.intendedLeaf

#print axioms CanonicalModelArchitecture.capstoneRecord

/-- The clean four-module registry of the witness: toolkit,
consumer, should-import audit, capstone leaf. No name is
defined twice; the orphans are the audit and the capstone. -/
def cleanRegistry : List ModuleRecord :=
  [toolkitRecord, consumerRecord, auditRecord, capstoneRecord]

#print axioms CanonicalModelArchitecture.cleanRegistry

/-- The duplicated registry: Stage 257 and the Stage 278
copy both define `MaximumTheorem.demand`, the copy under
the same fully qualified name as the original. -/
def duplicateRegistry : List ModuleRecord :=
  [toolkitRecord,
    { moduleId := 278
      stage := 278
      imports := []
      defines :=
        ["MaximumTheorem.demand", "ArrowDebreu.Economy.exact_equilibrium"]
      declaredSort := OrphanSort.superseded }]

#print axioms CanonicalModelArchitecture.duplicateRegistry

/-- **NEGATIVE: the inlined copy is a duplicate name.** In
the duplicated registry `MaximumTheorem.demand` is defined
by two distinct modules and the registry is not canonical.
No equality lemma between the two can be stated while they
share one fully qualified name; deleting or renaming the
copy is a precondition of re-routing, not a consequence
of it. -/
theorem duplicate_registry_NEGATIVE :
    DuplicateName duplicateRegistry "MaximumTheorem.demand" ∧
      ¬ CanonicalRegistry duplicateRegistry := by
  have hdup : DuplicateName duplicateRegistry "MaximumTheorem.demand" :=
    ⟨toolkitRecord, by decide,
      { moduleId := 278
        stage := 278
        imports := []
        defines :=
          ["MaximumTheorem.demand", "ArrowDebreu.Economy.exact_equilibrium"]
        declaredSort := OrphanSort.superseded },
      by decide, by decide, by decide, by decide⟩
  exact ⟨hdup, duplicate_not_canonical duplicateRegistry _ hdup⟩

#print axioms CanonicalModelArchitecture.duplicate_registry_NEGATIVE

/-- The clean registry is canonical, its orphans are exactly
the should-import audit and the capstone leaf, and the sort
counts are one intended leaf, no superseded, one
should-import. -/
theorem cleanRegistry_counts :
    CanonicalRegistry cleanRegistry ∧
      (orphans cleanRegistry).length = 2 ∧
      countSort cleanRegistry OrphanSort.intendedLeaf = 1 ∧
      countSort cleanRegistry OrphanSort.superseded = 0 ∧
      countSort cleanRegistry OrphanSort.shouldImport = 1 := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  unfold CanonicalRegistry
  decide

#print axioms CanonicalModelArchitecture.cleanRegistry_counts

/-- **Non-vacuity witness.** The headline hypotheses hold at
the clean registry with consumer Stage 1290, provider Stage
1247 and rank the module id itself: wiring the audit into
the capstone passes architecture acceptance. At two goods,
price `(1, 0)` is in the canonical simplex, the value of
`(2, 1)` at that price is `2`, bundle `(1, 1)` is in the
canonical budget at box `2` and endowment `(1, 1)`, and
`(1, 0)` is the price-adjusting price for excess demand
`(2, 1)`. The duplicate-name and unboxed-budget NEGATIVE
legs hold at the same registry and numbers. -/
theorem witness_1362 :
    (CanonicalRegistry
        (addImport cleanRegistry capstoneRecord.moduleId
          auditRecord.moduleId) ∧
      Acyclic
        (addImport cleanRegistry capstoneRecord.moduleId
          auditRecord.moduleId) ∧
      Wired (addImport cleanRegistry capstoneRecord.moduleId
          auditRecord.moduleId) auditRecord.moduleId ∧
      (∃ provider' ∈
          addImport cleanRegistry capstoneRecord.moduleId
            auditRecord.moduleId,
        provider'.moduleId = auditRecord.moduleId ∧
        ¬ IsOrphan
            (addImport cleanRegistry capstoneRecord.moduleId
              auditRecord.moduleId)
            provider') ∧
      (addImport cleanRegistry capstoneRecord.moduleId
          auditRecord.moduleId).length = cleanRegistry.length ∧
      countSort
          (addImport cleanRegistry capstoneRecord.moduleId
            auditRecord.moduleId) OrphanSort.intendedLeaf +
        countSort
          (addImport cleanRegistry capstoneRecord.moduleId
            auditRecord.moduleId) OrphanSort.superseded +
        countSort
          (addImport cleanRegistry capstoneRecord.moduleId
            auditRecord.moduleId) OrphanSort.shouldImport
        = (orphans
            (addImport cleanRegistry capstoneRecord.moduleId
              auditRecord.moduleId)).length) ∧
    (![1, 0] : Fin 2 → ℝ) ∈ canonicalSimplex (Fin 2) ∧
    canonicalVal (![1, 0] : Fin 2 → ℝ) (![2, 1] : Fin 2 → ℝ) = 2 ∧
    (![1, 1] : Fin 2 → ℝ)
      ∈ canonicalBudget 2 (![1, 1] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ) ∧
    (![1, 0] : Fin 2 → ℝ)
      ∈ SetValuedGND.priceAdjust (S := Fin 2) (![2, 1] : Fin 2 → ℝ) ∧
    DuplicateName duplicateRegistry "MaximumTheorem.demand" ∧
    ¬ ∀ x ∈ ArrowDebreu.budgetU (S := Fin 2) (0 : Fin 2 → ℝ) 0,
      ∀ s, x s ≤ 1 := by
  have haccept := architecture_acceptance cleanRegistry capstoneRecord
    auditRecord (by decide) (by decide) (by decide)
    cleanRegistry_counts.1 (fun n : Nat => n) (by decide) (by decide)
  have hsimplex : (![1, 0] : Fin 2 → ℝ) ∈ canonicalSimplex (Fin 2) := by
    refine ⟨fun s => ?_, ?_⟩
    · fin_cases s <;> simp
    · simp [Fin.sum_univ_two]
  refine ⟨haccept, hsimplex, ?_, ?_, ?_,
    duplicate_registry_NEGATIVE.1, budgetU_not_boxed_NEGATIVE⟩
  · simp [canonicalVal, MaximumTheorem.val, Fin.sum_univ_two]
  · refine ⟨fun s => ?_, ?_⟩
    · fin_cases s <;> simp
    · simp [canonicalVal, MaximumTheorem.val, Fin.sum_univ_two]
  · refine ⟨hsimplex, fun q hq => ?_⟩
    have hsum : q 0 + q 1 = 1 := by
      have h := hq.2
      simp [Fin.sum_univ_two] at h
      exact h
    have h0 : 0 ≤ q 0 := hq.1 0
    have h1 : 0 ≤ q 1 := hq.1 1
    simp [Fin.sum_univ_two]
    linarith

#print axioms CanonicalModelArchitecture.witness_1362

end CanonicalModelArchitecture
