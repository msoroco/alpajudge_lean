/-
  NRS_484B_220_1 — NRS-484B-220-1

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    d0 (boilerplate): 1.
    d1 (trigger): Upon a highway designated and signposted for one-way traffic
    d2 (subject): a vehicle
    d3 (obligation): shall be driven only in the direction designated

  Elements (span → atoms, derived):
    d1: atoms ['st.one_way_roadway', 'dev.regulatory_sign', 'dev.governs', 'rel.occupies'], derived []
    d2: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    d3: atoms ['st.lane_direction'], derived ['drv.motion.speed_along_carrier']

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_220_1

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pSpeedResolution : Term := .param "p.speed_resolution"

def zeroMetres : Term := .lit Q.zero .metre

/-
  How each span is written.
    d2: `ru_aggregate x "DEF-NRS-484A-320::vehicle"`, the admitted aggregate, as x's class.
    d1: the selection of the one-way roadway r: a structure of kind `one_way_roadway`
        (st.one_way_roadway, the region quantifier's kind) that x's footprint overlaps
        (rel_occupies x r) and that some device of kind `regulatory_sign` (dev.regulatory_sign,
        the device quantifier's kind) with code `one_way` governs (dev_governs d r).
        The rule applies where some such r exists.
    d3: for every r of that same selection (written again in full, rule 3c), x's signed speed
        along r's designated direction (drv.motion.speed_along_carrier x r, which reads
        st.lane_direction and kin.velocity) is at least minus p.speed_resolution.
  No choice beyond the record's: no narrowing is declared.
-/

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-320::vehicle"] []

/-- r is signposted for one-way traffic: a regulatory sign of code one_way governs it. -/
def signposted (r : String) : Formula :=
  .existsDevice (.lit "regulatory_sign") "d"
    (.and (.atom "dev_regulatory_sign_code" [.var "d", .lit "one_way"] [])
          (.atom "dev_governs" [.var "d", .var r] []))

/-- The selection of r (d1): x is upon r, and r is signposted for one-way traffic. -/
def selected (r : String) : Formula :=
  .and (.atom "rel_occupies" [vX, .var r] []) (signposted r)

/-- Applicability: d1 (trigger): Upon a highway designated and signposted for one-way traffic -/
def applicability : Formula :=
  .existsRegion (.lit "one_way_roadway") "r" (selected "r")

/-- Obligation: d3 (obligation): shall be driven only in the direction designated -/
def obligation : Formula :=
  .forallRegion (.lit "one_way_roadway") "r"
    (.implies (selected "r")
      (.cmp (.quantity "drv_motion_speed_along_carrier" [vX, .var "r"] [])
            .ge (.neg pSpeedResolution)))

def rule : Rule :=
  { id := "NRS_484B_220_1"
    laws := ["NRS-484B-220-1"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    purposes := [.deviceInstruction]
    assumptions := []
    intentions := []
    facts := []
    operationalizations := []
    residues := []  -- the node's, verbatim; not yours to change
    narrowings := []  -- one { span := "<span id>", why := "<why>", kind := "reading" } per reading you chose on a carried span (kind no_atom / no_operator where the words cannot be stated), explained in the header; the record's own narrowings are not restated
    surrogate := false
    abstractions := [] }  -- the record's approved abstractions: the rule is partial coverage where any is listed

end TrafficSpec.Rules.NRS_484B_220_1
