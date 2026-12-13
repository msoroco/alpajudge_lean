/-
  NRS_484B_127_3 — NRS-484B-127-3

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    h0 (boilerplate): 3.
    h1 (subject): Motor vehicles being driven
    h2 (condition): upon any highway
    h3 (condition): outside of a business district
    h4 (condition): in a caravan or motorcade
    h5 (condition): whether or not towing other vehicles
    h6 (obligation): shall be operated to allow
    h7 (standard): sufficient space
    h8 (condition): between each such vehicle or combination of vehicles
    h9 (standard): so as to enable any other vehicle or combination of vehicles to enter and occupy such space without danger

  Elements (span → atoms, derived):
    h1: atoms ['ru.aggregate=DEF-NRS-484A-130::motor_vehicle'], derived []
    h2: atoms ['st.highway', 'rel.occupies'], derived []
    h6: atoms ['rel.surface_gap'], derived []
    h8: atoms ['ru.aggregate=DEF-NRS-484A-130::motor_vehicle', 'ru.aggregate=DEF-NRS-484A-050::combination_of_vehicles'], derived ['drv.interaction.following']

  How each is written:
    h1: binder x's class `ru_aggregate x "DEF-NRS-484A-130::motor_vehicle"`; 'being driven' is the
        record's observable reading (agency), no formula of its own.
    h2: `existsRegion highway w (rel_occupies x w)` in the applicability: the whole way, not the roadway.
    h3: `asm asm.outside_business_district` in the applicability.
    h4: `fact fact.travelling_in_same_organized_group [x, y]`, joined with the member y of h8.
    h5: residue (adds no condition).
    h8: `existsUser y` in the applicability: y is not x, y is of the motor-vehicle or the
        combination-of-vehicles aggregate, x follows y (drv.interaction.following with
        p.same_direction_tolerance), and the fact holds for (x, y).
    h6/h7/h9: obligation `forallUser y` (the same selection as h8 + h4) implies
        rel_surface_gap(x, y) ≥ p.caravan_entry_vehicle_length + kin_speed(x) · p.caravan_entry_headway.
        rel_surface_gap is read without a component: the distance between the nearest points of the
        two bodies, as its contract and the node state it.
  Choices the text did not dictate: none beyond the record's own narrowings.

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_127_3

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pCaravanEntryHeadway : Term := .param "p.caravan_entry_headway"
def pCaravanEntryVehicleLength : Term := .param "p.caravan_entry_vehicle_length"
def pSameDirectionTolerance : Term := .param "p.same_direction_tolerance"

def zeroMetres : Term := .lit Q.zero .metre

/-- The caravan member quantified inside the rule (h8). -/
def vY : Arg := .var "y"

/-- h1: x is of the motor-vehicle aggregate (DEF-NRS-484A-130::motor_vehicle). -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit "DEF-NRS-484A-130::motor_vehicle"] []

/-- h2: x's footprint overlaps some highway (st.highway, the whole way between its boundary lines). -/
def onHighway : Formula :=
  .existsRegion (.lit "highway") "w" (.atom "rel_occupies" [vX, .var "w"] [])

/-- h8, h4: y is another road user, a motor vehicle or a combination of vehicles, that x follows in
    its lane (drv.interaction.following) and that the source declares a member of one organized
    group travelling with x (fact.travelling_in_same_organized_group, in the order x, y). -/
def caravanMemberAhead : Formula :=
  .and (.not (.same vX vY))
    (.and (.or (.atom "ru_aggregate" [vY, .lit "DEF-NRS-484A-130::motor_vehicle"] [])
               (.atom "ru_aggregate" [vY, .lit "DEF-NRS-484A-050::combination_of_vehicles"] []))
      (.and (.derived "drv_interaction_following" [vX, vY] [pSameDirectionTolerance])
            (.fact "fact.travelling_in_same_organized_group" [vX, vY])))

/-- Applicability: h2 (upon any highway); h3 (outside of a business district, the reading's
    assumption); h4 + h8 (some member of x's caravan travelling ahead of x in its lane); h5 adds no
    condition (residue). -/
def applicability : Formula :=
  .and onHighway
    (.and (.asm "asm.outside_business_district")
      (.existsUser "y" caravanMemberAhead))

/-- h7 / h9 operationalization: the entry-gap bound, the design vehicle length plus x's speed times
    the entry headway. -/
def entryGapBound : Term :=
  .add pCaravanEntryVehicleLength (.mul (.measure "kin_speed" [vX]) pCaravanEntryHeadway)

/-- Obligation: h6 (shall be operated to allow) the space rel.surface_gap(x, y), the distance between
    the nearest points of the two bodies, to each such member y; h7/h9 bound it below by the
    entry-gap bound. -/
def obligation : Formula :=
  .forallUser "y"
    (.implies caravanMemberAhead
      (.cmp (.measure "rel_surface_gap" [vX, vY]) .ge entryGapBound))

def rule : Rule :=
  { id := "NRS_484B_127_3"
    laws := ["NRS-484B-127-3"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := ["asm.outside_business_district"]
    intentions := []
    facts := ["fact.travelling_in_same_organized_group"]
    operationalizations :=
      [ { standard := "sufficient space"
          concepts := ["kin.speed", "rel.surface_gap"]
          params := ["p.caravan_entry_vehicle_length", "p.caravan_entry_headway"]
          convention := "entry-gap bound: the surface gap between consecutive caravan members is at least the design vehicle length plus the follower's speed (kin.speed) times the entry headway, the time headway an entering vehicle needs ahead of and behind it"
          surrogate := true }
      , { standard := "enable any other vehicle or combination of vehicles to enter and occupy such space without danger"
          concepts := ["kin.speed", "rel.surface_gap"]
          params := ["p.caravan_entry_vehicle_length", "p.caravan_entry_headway"]
          convention := "the same entry-gap bound read as what 'sufficient' must achieve: room for the design vehicle's length (p.caravan_entry_vehicle_length) and, at the follower's speed, the headway (p.caravan_entry_headway) that lets it occupy the space without a conflict"
          surrogate := true } ]
    residues := ["'whether or not towing other vehicles' says the duty is the same for a member that tows and one that does not; it adds no condition."]  -- the node's, verbatim; not yours to change
    narrowings := []  -- one { span := "<span id>", why := "<why>", kind := "reading" } per reading you chose on a carried span (kind no_atom / no_operator where the words cannot be stated), explained in the header; the record's own narrowings are not restated
    surrogate := true
    abstractions := [] }  -- the record's approved abstractions: the rule is partial coverage where any is listed

end TrafficSpec.Rules.NRS_484B_127_3
