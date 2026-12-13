/-
  NRS_484B_600_1e — NRS-484B-600-1e

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    s1 (subject): 1. It is unlawful for any person to drive or operate a vehicle of any kind or character
    s2 (boilerplate): at:
    s3 (condition): (e) In any event,
    s4 (obligation): a rate of speed greater than 80 miles per hour.

  Elements (span → atoms, derived):
    s1: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    s4: atoms ['kin.speed'], derived []

  Literals the text states (each written through its Units constructor):
    s4: 80 mph — 80 miles per hour

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_600_1e

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

def zeroMetres : Term := .lit Q.zero .metre

/-
  How each span is written:
    s1 (subject): the class of `x` is the admitted aggregate, `ru_aggregate x
      "DEF-NRS-484A-320::vehicle"`, claimed whole. "drive or operate" is the record's observable
      reading (agency): the duty binds the vehicle's own speed; nothing further is written.
    s2 (boilerplate): nothing.
    s3 (condition): "In any event" is the record's residue (no condition): applicability is `tt`,
      the rule is judged at every observation at which `x` is a vehicle.
    s4 (obligation): "unlawful … at a rate of speed greater than 80 miles per hour" — compliant
      where `kin_speed x ≤ 80 mph` (exactly 80 mph is not greater, so lawful), the literal written
      through `Units.mph 80`.
  No choice beyond the record was needed: no narrowing is declared.
-/

/-- The literal the text states (s4): 80 miles per hour. -/
def limit80mph : Term := .lit (Units.mph 80) .metrePerSecond

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-320::vehicle"] []

/-- Applicability: s3 (condition): (e) In any event, — a residue: no condition. -/
def applicability : Formula := .tt

/-- Obligation: s4 (obligation): a rate of speed greater than 80 miles per hour is unlawful. -/
def obligation : Formula := .cmp (.measure "kin_speed" [vX]) .le limit80mph

def rule : Rule :=
  { id := "NRS_484B_600_1e"
    laws := ["NRS-484B-600-1e"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := []
    intentions := []
    facts := []
    operationalizations := []
    residues := ["'In any event' states no condition: the limit holds whatever the posted limit, the conditions or the other paragraphs provide, so the duty is the same whether or not these words hold."]  -- the node's, verbatim; not yours to change
    narrowings := []  -- one { span := "<span id>", why := "<why>", kind := "reading" } per reading you chose on a carried span (kind no_atom / no_operator where the words cannot be stated), explained in the header; the record's own narrowings are not restated
    surrogate := false
    abstractions := [] }  -- the record's approved abstractions: the rule is partial coverage where any is listed

end TrafficSpec.Rules.NRS_484B_600_1e
