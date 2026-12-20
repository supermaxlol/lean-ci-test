/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import RetrievalAndCitationTrace1931

/-!
# Tool execution provenance (Stage 1932, Wave VII)

Plan: record calls to external tools, their inputs and their
returned outputs. A tool call names tool, input code, returned
value and nonce; its encoding is committed through the Stage 1890
interface. The canonical call is the quantisation tool on the Wave
VI dot product 57 returning the executed output 5, bound to the
canonical request nonce 77. Altering the returned value or replaying
under a fresh nonce fails the opening. Recording a tool output does
not establish the tool computed correctly (NEGATIVE); tool identity
governance and side-effect auditing are OPEN.

**Status: PARTIAL.** Counts 0/2/10 unchanged. Merged to main;
not a tagged release.
-/

namespace VerifiableAI

open InstitutionalAccessControl

structure ToolCall where
  toolId : Nat
  inputCode : Nat
  outputValue : Nat
  nonce : Nat
  deriving DecidableEq, Repr

def encodeToolCall (c : ToolCall) : Nat :=
  ((c.toolId * 1000 + c.inputCode) * 100 + c.outputValue) * 1000 +
    c.nonce

def toolCallCommitment (c : ToolCall) : Nat :=
  identityCommitment.commit (encodeToolCall c) 0

def verifyToolCallOpening (com : Nat) (c : ToolCall) : Bool :=
  identityCommitment.verifyOpen com (encodeToolCall c) 0

/-- Canonical tool call: tool 3, input 57 (the Stage 1924 dot
product), returned 5, nonce 77 (the Stage 1923 request nonce). -/
def canonicalToolCall : ToolCall :=
  { toolId := 3, inputCode := 57, outputValue := 5, nonce := 77 }

/-- Headline (PARTIAL as a stage): the canonical call opens its
commitment, its input is the composed Wave VI dot product and its
output the executed output; a tampered return value, a fresh nonce
(replay) and a substituted tool each fail the opening. -/
theorem toolExecutionProvenance1932_canonical_check_PARTIAL :
    verifyToolCallOpening (toolCallCommitment canonicalToolCall)
        canonicalToolCall = true ∧
    canonicalToolCall.inputCode =
      dotProduct canonicalManifest.weights canonicalRequest.tokens ∧
    canonicalToolCall.outputValue =
      execute canonicalManifest canonicalRequest canonicalSemantics ∧
    canonicalToolCall.nonce = canonicalRequest.nonce ∧
    verifyToolCallOpening (toolCallCommitment canonicalToolCall)
        { canonicalToolCall with outputValue := 6 } = false ∧
    verifyToolCallOpening (toolCallCommitment canonicalToolCall)
        { canonicalToolCall with nonce := 78 } = false ∧
    verifyToolCallOpening (toolCallCommitment canonicalToolCall)
        { canonicalToolCall with toolId := 4 } = false := by
  decide

/-- Witness (Test A): tool output, source A stated value and
executed output agree on the one canonical path. -/
theorem witness_1932 :
    canonicalToolCall.outputValue = canonicalSourceA.statedValue ∧
    traceValid canonicalSnapshot canonicalTrace = true ∧
    verifyToolCallOpening (toolCallCommitment canonicalToolCall)
        canonicalToolCall = true := by
  decide

/-- NEGATIVE (Test B, correctness leg dropped): a call returning
the wrong value 9 records and opens exactly as well as the
canonical call, and under the Stage 1890 constant commitment the
tampered call opens the canonical commitment. Provenance of a tool
call establishes what was recorded as returned, not that the tool
was correct; without binding, alteration is undetectable. -/
theorem tool_record_not_correctness_NEGATIVE :
    verifyToolCallOpening
        (toolCallCommitment { canonicalToolCall with
          outputValue := 9 })
        { canonicalToolCall with outputValue := 9 } = true ∧
    (9 : Nat) ≠
      execute canonicalManifest canonicalRequest canonicalSemantics ∧
    constantCommitment.verifyOpen 0 (encodeToolCall canonicalToolCall)
        0 = true ∧
    constantCommitment.verifyOpen 0
        (encodeToolCall { canonicalToolCall with outputValue := 6 })
        0 = true := by
  decide

/-- Hollow audit (Test D): flipping input or output flips the
commitment; the record is computed from the call. -/
theorem tool_call_not_supplied_hollow :
    toolCallCommitment canonicalToolCall ≠
      toolCallCommitment { canonicalToolCall with inputCode := 58 } ∧
    toolCallCommitment canonicalToolCall ≠
      toolCallCommitment { canonicalToolCall with outputValue := 6 } := by
  decide

#print axioms VerifiableAI.toolExecutionProvenance1932_canonical_check_PARTIAL
#print axioms VerifiableAI.tool_record_not_correctness_NEGATIVE
#print axioms VerifiableAI.witness_1932

end VerifiableAI
