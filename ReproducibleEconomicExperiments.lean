/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/

/-!
# Reproducible economic experiments (Stage 1361)

Milestone 9 (robustness and empirical) closes here. Stages
1095, 1096 and 1098 kept data and simulation on a side branch
outside the theorem library, and the Stage 1099 boundary keeps
empirical checking outside "proved". What was missing is the
specification that makes a simulation experiment reproducible:
exactly what must be recorded so that a second run is the same
experiment, and exactly what a successful replay does and does
not establish. This stage states that specification inside Lean
and proves the determinism half of it. The experiment harness
itself — runner, file format, revision checking against a real
repository — stays outside the theorem library, as the closure
map records; nothing here runs an experiment on real data.

An experiment is a pure transition applied to a recorded
specification. The specification carries the model version
(including a revision string), the parameters, the shock, the
seed interface (seed, generator name, interface version), the
horizon, and the initial state. Arithmetic is exact integer
arithmetic in basis points, so a replay is a recomputation,
not an approximation: two replays of one specification under
one pure transition agree state by state, with no tolerance.

**Results.**

* `ExperimentSpec`: the recorded specification, with
  `ModelVersion`, `Parameters`, `ShockSpec` and `SeedInterface`
  as separate structures, each field on its own line.
  `spec_ext`: two specifications with every field equal are the
  same specification — the field list is complete, so recording
  the fields records the experiment.
* `runExperiment` / `runFrom`: the trace of a pure transition
  `step : ExperimentSpec → Nat → EconState → EconState` over the
  recorded horizon. `trace_length`: the trace has `horizon + 1`
  states. `trace_head`: it starts at the recorded initial state.
* `spec_eq_trace_eq` and `step_agree_trace_eq` (determinism):
  equal specifications give equal traces, and two transitions
  agreeing at every period and state give equal traces. A pure
  transition has no hidden input: replaying the recorded
  specification reproduces the recorded trace exactly.
* `RecordedRun` and `replayCheck`: a recorded run is a
  specification beside its trace; the check recomputes the
  trace and compares. `replayCheck_eq_true_iff`: the check
  passes exactly when the recorded trace is the recomputed one.
  `recorded_run_replays`: a recorded trace equal to the
  recomputed trace passes the check, and replaying the recorded
  specification reproduces the recorded trace.
* `economyStep`: a concrete transition — capital grows and
  depreciates in basis points, a shock subtracts while active,
  reserves accumulate a basis-point share of capital plus the
  seed draw `seed % 100`, so the seed interface is consumed,
  not merely recorded.
* `replay_not_truth` (NEGATIVE): replay is not truth, in three
  legs. (i) A second transition agrees with `economyStep` on
  the whole witness trace yet differs off the visited path, so
  trace equality does not identify the transition — a replay
  certifies the visited states, nothing off-path. (ii) Capital
  stays at or above `10000` on the whole recorded trace of the
  crash variant and falls to `0` one step past the horizon, so
  a property of a finite trace is not a property of the economy
  — simulation is not proof. (iii) The seed alone does not
  determine the trace (same seed, different shock, different
  trace), the seed does matter where the transition consumes
  it (seed `43` against `42`, different trace), and the model
  version is provenance metadata the concrete transition does
  not read (version bumped, trace unchanged), so equal outputs
  do not certify equal versions.
* `experiment_witness`: non-vacuity at numbers. Version
  `2.3.0`, growth `2000` bps, depreciation `1000` bps, reserve
  share `1000` bps, shock `1100` at period `1` for one period,
  seed `42`, horizon `3`, initial capital `10000` and reserves
  `1000`. The trace is capital `10000, 11000, 11000, 12100`
  with reserves `1000, 2042, 3184, 4326`, and the recorded run
  passes `replayCheck`.

**Built on.** The closure map row for 1361: new, with
1095/1096/1098 as a data/simulation side branch only and the
gap a versioned experiment harness outside the theorem
library. The Stage 1099 boundary (empirical checking outside
"proved") and the Stage 1360 discipline (consistent is not
confirmed) govern the labelling. This module imports nothing:
the specification and determinism statements are stated over
an abstract pure transition, so any stage's transition can be
recorded and replayed under them without this module depending
on that stage.

**Status: PARTIAL.** The specification, determinism, replay
check and NEGATIVE boundaries are proved here. The harness
that would use them — an experiment runner, a serialised
specification format, checking the revision string against a
real repository, floating-point or external simulation code —
is outside the theorem library and is not built or claimed
here. Exact integer arithmetic is a modelling choice of this
stage: a transition using rounding or floating point would
need its own replay discipline, and determinism here says
nothing about it.

**Not claimed.** No experiment has been run on real data, and
no trace here describes any named economy. A passing replay
does not show the model is true, the parameters are the real
ones, the shock occurred, or the property observed on the
trace holds off the trace or past the horizon. The revision
string is recorded, not verified: nothing here checks that a
recorded version matches any repository state. Seed recording
does not make a stochastic model deterministic; it makes the
draws a pure function of the specification only where the
transition actually consumes the seed through the interface.
-/

namespace ReproducibleEconomicExperiments

/-- Model version recorded with an experiment: semantic version
beside a revision string naming the exact model source. The
revision is recorded, not verified, by this stage. -/
structure ModelVersion where
  major : Nat
  minor : Nat
  patch : Nat
  revision : String
deriving DecidableEq, Repr

#print axioms ReproducibleEconomicExperiments.ModelVersion

/-- Economic parameters of an experiment, in basis points so
that the transition arithmetic is exact integer arithmetic. -/
structure Parameters where
  growthBps : Nat
  depreciationBps : Nat
  reserveBps : Nat
deriving DecidableEq, Repr

#print axioms ReproducibleEconomicExperiments.Parameters

/-- Shock recorded with an experiment: a subtraction of
`magnitude` from capital in each period from `startPeriod`
for `duration` periods. -/
structure ShockSpec where
  magnitude : Nat
  startPeriod : Nat
  duration : Nat
deriving DecidableEq, Repr

#print axioms ReproducibleEconomicExperiments.ShockSpec

/-- Seed interface recorded with an experiment: the seed, the
name of the generator that turns it into draws, and the
interface version. Recording the seed without the generator
and its version does not record the draws. -/
structure SeedInterface where
  seed : Nat
  generator : String
  interfaceVersion : Nat
deriving DecidableEq, Repr

#print axioms ReproducibleEconomicExperiments.SeedInterface

/-- Economic state carried along a trace: capital and
reserves, in the same exact integer units as the parameters. -/
structure EconState where
  capital : Nat
  reserves : Nat
deriving DecidableEq, Repr

#print axioms ReproducibleEconomicExperiments.EconState

/-- The recorded specification of one experiment. Every input
a pure transition may read is a field here: model version,
parameters, shock, seed interface, horizon, initial state. -/
structure ExperimentSpec where
  modelVersion : ModelVersion
  parameters : Parameters
  shock : ShockSpec
  seedInterface : SeedInterface
  horizon : Nat
  initialState : EconState
deriving DecidableEq, Repr

#print axioms ReproducibleEconomicExperiments.ExperimentSpec

/-- **The field list is complete.** Two specifications whose
model version, parameters, shock, seed interface, horizon and
initial state all agree are the same specification, so
recording every field records the experiment. -/
theorem spec_ext {spec₁ spec₂ : ExperimentSpec}
    (hVersion : spec₁.modelVersion = spec₂.modelVersion)
    (hParameters : spec₁.parameters = spec₂.parameters)
    (hShock : spec₁.shock = spec₂.shock)
    (hSeed : spec₁.seedInterface = spec₂.seedInterface)
    (hHorizon : spec₁.horizon = spec₂.horizon)
    (hInitial : spec₁.initialState = spec₂.initialState) :
    spec₁ = spec₂ := by
  cases spec₁
  cases spec₂
  simp_all

#print axioms ReproducibleEconomicExperiments.spec_ext

/-- Trace of a pure transition from period `t` and state `s`
for `n` further periods: `n + 1` states, starting with `s`.
The transition reads only the specification, the period and
the state; there is no other input to record. -/
def runFrom (step : ExperimentSpec → Nat → EconState → EconState)
    (spec : ExperimentSpec) : Nat → EconState → Nat → List EconState
  | _, s, 0 => [s]
  | t, s, n + 1 => s :: runFrom step spec (t + 1) (step spec t s) n

#print axioms ReproducibleEconomicExperiments.runFrom

/-- The trace of an experiment: its transition run from
period `0` at the recorded initial state for the recorded
horizon. -/
def runExperiment
    (step : ExperimentSpec → Nat → EconState → EconState)
    (spec : ExperimentSpec) : List EconState :=
  runFrom step spec 0 spec.initialState spec.horizon

#print axioms ReproducibleEconomicExperiments.runExperiment

/-- Trace length from any starting period and state. -/
theorem runFrom_length
    (step : ExperimentSpec → Nat → EconState → EconState)
    (spec : ExperimentSpec) :
    ∀ (n t : Nat) (s : EconState),
      (runFrom step spec t s n).length = n + 1
  | 0, _, _ => rfl
  | n + 1, t, s => by
      show (s :: runFrom step spec (t + 1) (step spec t s) n).length
        = n + 1 + 1
      rw [List.length_cons, runFrom_length step spec n (t + 1)
        (step spec t s)]

#print axioms ReproducibleEconomicExperiments.runFrom_length

/-- **Trace length.** An experiment trace has `horizon + 1`
states: the initial state and one successor per period. -/
theorem trace_length
    (step : ExperimentSpec → Nat → EconState → EconState)
    (spec : ExperimentSpec) :
    (runExperiment step spec).length = spec.horizon + 1 :=
  runFrom_length step spec spec.horizon 0 spec.initialState

#print axioms ReproducibleEconomicExperiments.trace_length

/-- Trace head from any starting period and state. -/
theorem runFrom_head
    (step : ExperimentSpec → Nat → EconState → EconState)
    (spec : ExperimentSpec) :
    ∀ (n t : Nat) (s : EconState),
      (runFrom step spec t s n).head? = some s
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

#print axioms ReproducibleEconomicExperiments.runFrom_head

/-- **Trace head.** An experiment trace starts at the recorded
initial state. -/
theorem trace_head
    (step : ExperimentSpec → Nat → EconState → EconState)
    (spec : ExperimentSpec) :
    (runExperiment step spec).head? = some spec.initialState :=
  runFrom_head step spec spec.horizon 0 spec.initialState

#print axioms ReproducibleEconomicExperiments.trace_head

/-- **Determinism in the specification.** Equal recorded
specifications replay to equal traces under any pure
transition. Together with `spec_ext`, recording every field
is enough to reproduce the experiment. -/
theorem spec_eq_trace_eq
    (step : ExperimentSpec → Nat → EconState → EconState)
    {spec₁ spec₂ : ExperimentSpec} (h : spec₁ = spec₂) :
    runExperiment step spec₁ = runExperiment step spec₂ := by
  rw [h]

#print axioms ReproducibleEconomicExperiments.spec_eq_trace_eq

/-- Two transitions agreeing at every period and state produce
the same trace from any starting period and state. -/
theorem runFrom_step_agree
    {step₁ step₂ : ExperimentSpec → Nat → EconState → EconState}
    (spec : ExperimentSpec)
    (h : ∀ (t : Nat) (s : EconState), step₁ spec t s = step₂ spec t s) :
    ∀ (n t : Nat) (s : EconState),
      runFrom step₁ spec t s n = runFrom step₂ spec t s n
  | 0, _, _ => rfl
  | n + 1, t, s => by
      show s :: runFrom step₁ spec (t + 1) (step₁ spec t s) n
        = s :: runFrom step₂ spec (t + 1) (step₂ spec t s) n
      rw [h t s, runFrom_step_agree spec h n (t + 1) (step₂ spec t s)]

#print axioms ReproducibleEconomicExperiments.runFrom_step_agree

/-- **Determinism in the transition.** Transitions agreeing
everywhere replay a specification to the same trace. A pure
transition has no hidden input, so a replay is a recomputation
of the recorded experiment, not a new experiment. -/
theorem step_agree_trace_eq
    {step₁ step₂ : ExperimentSpec → Nat → EconState → EconState}
    (spec : ExperimentSpec)
    (h : ∀ (t : Nat) (s : EconState), step₁ spec t s = step₂ spec t s) :
    runExperiment step₁ spec = runExperiment step₂ spec :=
  runFrom_step_agree spec h spec.horizon 0 spec.initialState

#print axioms ReproducibleEconomicExperiments.step_agree_trace_eq

/-- A recorded run: the specification beside the trace claimed
for it. Recording the trace without the specification, or the
specification without the trace, leaves nothing to replay. -/
structure RecordedRun where
  spec : ExperimentSpec
  trace : List EconState
deriving DecidableEq, Repr

#print axioms ReproducibleEconomicExperiments.RecordedRun

/-- Replay check: recompute the trace from the recorded
specification under the transition and compare exactly. -/
def replayCheck
    (step : ExperimentSpec → Nat → EconState → EconState)
    (recorded : RecordedRun) : Bool :=
  decide (recorded.trace = runExperiment step recorded.spec)

#print axioms ReproducibleEconomicExperiments.replayCheck

/-- **The replay check means recomputation.** It passes
exactly when the recorded trace is the trace recomputed from
the recorded specification — no tolerance, no partial match. -/
theorem replayCheck_eq_true_iff
    (step : ExperimentSpec → Nat → EconState → EconState)
    (recorded : RecordedRun) :
    replayCheck step recorded = true
      ↔ recorded.trace = runExperiment step recorded.spec := by
  simp [replayCheck]

#print axioms ReproducibleEconomicExperiments.replayCheck_eq_true_iff

/-- **A recorded run replays.** When the recorded trace is the
trace recomputed from the recorded specification, the replay
check passes and replaying the specification reproduces the
recorded trace exactly. -/
theorem recorded_run_replays
    (step : ExperimentSpec → Nat → EconState → EconState)
    (recorded : RecordedRun)
    (h : recorded.trace = runExperiment step recorded.spec) :
    replayCheck step recorded = true ∧
    runExperiment step recorded.spec = recorded.trace :=
  ⟨(replayCheck_eq_true_iff step recorded).mpr h, h.symm⟩

#print axioms ReproducibleEconomicExperiments.recorded_run_replays

/-- Shock subtraction at period `t`: the recorded magnitude
while the shock is active, zero otherwise. -/
def shockAt (spec : ExperimentSpec) (t : Nat) : Nat :=
  if spec.shock.startPeriod ≤ t
      ∧ t < spec.shock.startPeriod + spec.shock.duration
    then spec.shock.magnitude
    else 0

#print axioms ReproducibleEconomicExperiments.shockAt

/-- Concrete pure transition. Capital grows and depreciates
in basis points and loses the active shock; reserves gain a
basis-point share of capital plus the seed draw `seed % 100`,
so the seed interface is consumed. The model version is not
read: it is provenance metadata, a boundary stated in
`replay_not_truth`. -/
def economyStep (spec : ExperimentSpec) (t : Nat) (s : EconState) :
    EconState where
  capital := s.capital
    + s.capital * spec.parameters.growthBps / 10000
    - s.capital * spec.parameters.depreciationBps / 10000
    - shockAt spec t
  reserves := s.reserves
    + s.capital * spec.parameters.reserveBps / 10000
    + spec.seedInterface.seed % 100

#print axioms ReproducibleEconomicExperiments.economyStep

/-- Witness experiment: version `2.3.0`, growth `2000` bps,
depreciation `1000` bps, reserve share `1000` bps, shock
`1100` at period `1` for one period, seed `42` under the
seed-mod-100 interface, horizon `3`, initial capital `10000`
and reserves `1000`. -/
def witnessSpec : ExperimentSpec where
  modelVersion :=
    { major := 2
      minor := 3
      patch := 0
      revision := "stage-1361-witness" }
  parameters :=
    { growthBps := 2000
      depreciationBps := 1000
      reserveBps := 1000 }
  shock :=
    { magnitude := 1100
      startPeriod := 1
      duration := 1 }
  seedInterface :=
    { seed := 42
      generator := "seed-mod-100-reserve-draw"
      interfaceVersion := 1 }
  horizon := 3
  initialState :=
    { capital := 10000
      reserves := 1000 }

#print axioms ReproducibleEconomicExperiments.witnessSpec

/-- Crash variant of the witness: the same experiment with a
shock of `20000` starting at period `3`, one period past the
recorded horizon, in place of the witness shock. Capital rises
through the whole recorded trace; the first unrecorded
successor collapses. -/
def crashSpec : ExperimentSpec :=
  { witnessSpec with
    shock :=
      { magnitude := 20000
        startPeriod := 3
        duration := 1 } }

#print axioms ReproducibleEconomicExperiments.crashSpec

/-- Off-path variant transition: `economyStep` on every state
the witness visits, collapsing to zero capital and reserves
below capital `10000`, which the witness never visits. Its
witness trace equals the `economyStep` trace while the
transitions differ. -/
def offPathStep (spec : ExperimentSpec) (t : Nat) (s : EconState) :
    EconState :=
  if s.capital < 10000 then ⟨0, 0⟩ else economyStep spec t s

#print axioms ReproducibleEconomicExperiments.offPathStep

/-- **NEGATIVE: replay is not truth.** (i) Trace equality does
not identify the transition: `offPathStep` reproduces the
witness trace exactly and differs from `economyStep` at
capital `1`, so a replay certifies the visited states and
nothing off the visited path. (ii) Simulation is not proof:
capital is at or above `10000` at every state of the crash
variant's recorded trace and is `0` one step past the horizon,
so a property of a finite trace is not a property of the
economy. (iii) The seed alone does not determine the trace:
the same seed with the shock removed gives a different trace.
The seed does matter where consumed: seed `43` against `42`
gives a different trace. And equal outputs do not certify
equal versions: bumping the model version leaves the concrete
trace unchanged, because the transition does not read the
version field. -/
theorem replay_not_truth :
    (runExperiment offPathStep witnessSpec
        = runExperiment economyStep witnessSpec ∧
      offPathStep witnessSpec 0 ⟨1, 0⟩
        ≠ economyStep witnessSpec 0 ⟨1, 0⟩) ∧
    ((∀ s ∈ runExperiment economyStep crashSpec,
        10000 ≤ s.capital) ∧
      (economyStep crashSpec 3 ⟨13310, 4436⟩).capital = 0) ∧
    (runExperiment economyStep
        { witnessSpec with
          shock :=
            { magnitude := 0
              startPeriod := 1
              duration := 1 } }
        ≠ runExperiment economyStep witnessSpec ∧
      runExperiment economyStep
        { witnessSpec with
          seedInterface :=
            { seed := 43
              generator := "seed-mod-100-reserve-draw"
              interfaceVersion := 1 } }
        ≠ runExperiment economyStep witnessSpec ∧
      { witnessSpec with
        modelVersion :=
          { major := 2
            minor := 3
            patch := 1
            revision := "stage-1361-witness-bumped" } }
        ≠ witnessSpec ∧
      runExperiment economyStep
        { witnessSpec with
          modelVersion :=
            { major := 2
              minor := 3
              patch := 1
              revision := "stage-1361-witness-bumped" } }
        = runExperiment economyStep witnessSpec) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms ReproducibleEconomicExperiments.replay_not_truth

/-- **Non-vacuity witness.** The witness experiment at its
recorded numbers: trace capital `10000, 11000, 11000, 12100`
with reserves `1000, 2042, 3184, 4326` — growth net of
depreciation adds `1000` in period `0`, the shock of `1100`
exactly offsets the net gain in period `1`, and the seed draw
adds `42` to reserves each period beside the reserve share.
The recorded run passes the replay check. The crash variant,
whose shock starts one period past the horizon, records
capital `10000, 11000, 12100, 13310` with reserves
`1000, 2042, 3184, 4436`: rising through the whole recorded
trace, one step before the collapse in `replay_not_truth`. -/
theorem experiment_witness :
    runExperiment economyStep witnessSpec
      = [⟨10000, 1000⟩, ⟨11000, 2042⟩, ⟨11000, 3184⟩,
          ⟨12100, 4326⟩] ∧
    (runExperiment economyStep witnessSpec).length = 4 ∧
    replayCheck economyStep
      ⟨witnessSpec, runExperiment economyStep witnessSpec⟩ = true ∧
    runExperiment economyStep crashSpec
      = [⟨10000, 1000⟩, ⟨11000, 2042⟩, ⟨12100, 3184⟩,
          ⟨13310, 4436⟩] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

#print axioms ReproducibleEconomicExperiments.experiment_witness


/-- **Headline witness.** The replay result applied to the
recorded witness run. The recorded trace is the recomputed
trace. The check passes. -/
theorem recorded_run_replays_witness :
    replayCheck economyStep
        ⟨witnessSpec, runExperiment economyStep witnessSpec⟩
        = true :=
  (recorded_run_replays economyStep
    ⟨witnessSpec, runExperiment economyStep witnessSpec⟩ rfl).1

#print axioms ReproducibleEconomicExperiments.recorded_run_replays_witness

/-- **NEGATIVE.** The same specification with a wrong recorded
trace fails the replay check. One recorded state is altered.
Recomputation does not match it. -/
theorem wrong_trace_not_replay_NEGATIVE :
    replayCheck economyStep
        ⟨witnessSpec, [⟨10000, 1000⟩, ⟨11000, 2043⟩,
          ⟨11000, 3184⟩, ⟨12100, 4326⟩]⟩ = false := by
  decide

#print axioms ReproducibleEconomicExperiments.wrong_trace_not_replay_NEGATIVE

end ReproducibleEconomicExperiments
