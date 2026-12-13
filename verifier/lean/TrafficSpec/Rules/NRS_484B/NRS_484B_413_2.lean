/-
  NRS_484B_413_2 — NRS-484B-413-2

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    s1 (obligation): 2. A signal of intention to turn right or left, or otherwise turn a vehicle from a direct course, shall be given continuously during not less than the last 100 feet traveled
    s2 (condition): in a business or residential district and not less than the last 300 feet traveled in any other area
    s3 (trigger): prior to changing the course
    s4 (subject): of a vehicle.
    s5 (condition): This rule shall be observed, regardless of the weather.

  Elements (span → atoms, derived):
    s1: atoms ['sig.turn_indicator', 'sig.hand_signal', 'kin.path_length', 'ru.aggregate=DEF-NRS-484A-320::vehicle'], derived ['drv.motion.heading_across_carrier']
    s3: atoms ['rel.occupies', 'st.lane', 'st.roadway'], derived ['drv.motion.heading_across_carrier']
    s4: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []

  Literals the text states (each written through its Units constructor):
    s1: 100 ft — 100 feet
    s2: 300 ft — 300 feet

  No magnitude below is this file's own: parameters name the reading, literals are the text's.

  How each span is written:
    s4: the class of x is `ru_aggregate x "DEF-NRS-484A-320::vehicle"`.
    s3: for a region r of kind lane, or of kind roadway (two quantifiers, the kinds as named), x
        occupies r here and did at the observation before (`rel_occupies` and not `rises` of it),
        and `rises (heading_across_carrier(x, r) > p)` (left) or
        `rises (heading_across_carrier(x, r) < -p)` (right), p = p.course_change_heading_component.
    s1 + s2: the obligation re-binds every lane and every roadway with the applicability's whole
        selection (occupancy here and before, and the side of the departure); for a left departure
        the left signal (`sig_turn_indicator` left or `sig_hand_signal` left) holds over
        `.path 300 ft` of x, or `asm.business_or_residential_district` and it holds over
        `.path 100 ft`; for a right departure the same with the right signal. The `.path` windows
        read kin.path_length.
    s5: residue (no weather atom read).
  No choice beyond the record: its own narrowing (s1, reading) is the plan's and not restated.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_413_2

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pCourseChangeHeadingComponent : Term := .param "p.course_change_heading_component"

def zeroMetres : Term := .lit Q.zero .metre

/-- The text's distances (s1: 100 feet; s2: 300 feet). -/
def ft100 : Term := .lit (Units.feet 100) .metre
def ft300 : Term := .lit (Units.feet 300) .metre

def vR : Arg := .var "r"

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle (s4) -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-320::vehicle"] []

/-- s3: x's footprint overlaps r here and at the observation before (occupancy not rising here). -/
def onCarrier : Formula :=
  .and (.atom "rel_occupies" [vX, vR] []) (.not (.rises (.atom "rel_occupies" [vX, vR] [])))

/-- drv.motion.heading_across_carrier(x, r): the component of x's heading across r's direction. -/
def across : Term := .quantity "drv_motion_heading_across_carrier" [vX, vR] []

/-- s3: a departure to the left from r's direction begins here. -/
def departLeft : Formula := .rises (.cmp across .gt pCourseChangeHeadingComponent)

/-- s3: a departure to the right from r's direction begins here. -/
def departRight : Formula := .rises (.cmp across .lt (.neg pCourseChangeHeadingComponent))

/-- s1: a signal of intention to turn to `side` (turn indicator or arm signal). -/
def signal (side : String) : Formula :=
  .or (.atom "sig_turn_indicator" [vX, .lit side] []) (.atom "sig_hand_signal" [vX, .lit side] [])

/-- s1/s2: the signal given at every observation of the last 300 ft travelled, or, where the reading
    declares a business or residential district, of the last 100 ft travelled. -/
def signalled (side : String) : Formula :=
  .or (.holdsFor .path ft300 "x" (signal side))
      (.and (.asm "asm.business_or_residential_district") (.holdsFor .path ft100 "x" (signal side)))

/-- The applicability's selection on one carrier `r`, with the duty it raises. -/
def dutyOn : Formula :=
  .and (.implies (.and onCarrier departLeft) (signalled "left"))
       (.implies (.and onCarrier departRight) (signalled "right"))

/-- Applicability: s3 (trigger) on a lane or a roadway; s4 (subject) in the class; s2 is read in the
    obligation (the assumption selects the window); s5 is a residue. -/
def applicability : Formula :=
  .or (.existsRegion (.lit "lane") "r" (.and onCarrier (.or departLeft departRight)))
      (.existsRegion (.lit "roadway") "r" (.and onCarrier (.or departLeft departRight)))

/-- Obligation: s1 with s2, for every lane or roadway re-bound with the applicability's whole
    selection. -/
def obligation : Formula :=
  .and (.forallRegion (.lit "lane") "r" dutyOn)
       (.forallRegion (.lit "roadway") "r" dutyOn)

def rule : Rule :=
  { id := "NRS_484B_413_2"
    laws := ["NRS-484B-413-2"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := ["asm.business_or_residential_district"]
    intentions := []
    facts := []
    operationalizations := []
    residues := ["The words state that no weather condition narrows or lifts the duty: the signal is owed whether or not it rains, snows or is foggy, so the duty is the same whether or not these words hold and no weather atom is read."]  -- the node's, verbatim; not yours to change
    narrowings := []  -- one { span := "<span id>", why := "<why>", kind := "reading" } per reading you chose on a carried span (kind no_atom / no_operator where the words cannot be stated), explained in the header; the record's own narrowings are not restated
    surrogate := false
    abstractions := [] }  -- the record's approved abstractions: the rule is partial coverage where any is listed

end TrafficSpec.Rules.NRS_484B_413_2
