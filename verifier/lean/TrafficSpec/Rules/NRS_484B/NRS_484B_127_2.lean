/-
  NRS_484B_127_2 — NRS-484B-127-2

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    b0 (boilerplate): 2.
    b1 (subject): The driver of any truck or combination of vehicles
    b2 (condition): 80 inches or more in overall width
    b3 (condition): which is following
    b4 (condition): a truck, or combination of vehicles 80 inches or more in overall width
    b5 (standard): shall, whenever conditions permit
    b6 (obligation): leave a space of 500 feet so that an overtaking vehicle may enter and occupy such space without danger
    b7 (exception): but this shall not prevent a truck or combination of vehicles from overtaking and passing any vehicle or combination of vehicles
    b8 (exception): This subsection does not apply to any vehicle or combination of vehicles while moving on a highway on which there are two or more lanes available for traffic moving in the same direction

  Elements (span → atoms, derived):
    b1: atoms ['ru.aggregate=DEF-NRS-484A-305::truck', 'ru.aggregate=DEF-NRS-484A-050::combination_of_vehicles'], derived []
    b2: atoms ['kin.extent'], derived []
    b3: atoms [], derived ['drv.interaction.following']
    b4: atoms ['ru.aggregate=DEF-NRS-484A-305::truck', 'ru.aggregate=DEF-NRS-484A-050::combination_of_vehicles', 'kin.extent'], derived []
    b6: atoms ['rel.surface_gap'], derived []
    b7: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle', 'ru.aggregate=DEF-NRS-484A-050::combination_of_vehicles'], derived ['drv.interaction.overtaking']
    b8: atoms ['st.lane', 'st.lane_adjacency', 'rel.occupies'], derived ['drv.motion.halted']

  How each span is written:
    b1  `clsX`: x is of the truck aggregate or of the combination-of-vehicles aggregate
        (`ru_aggregate` with each admitted id). 'driver' is the record's observable reading.
    b2  `wide x`: the full width `kin_extent [x, "width"]` (twice the half-width) at least 80 in.
    b3  `drv_interaction_following [x, y]` with p.same_direction_tolerance.
    b4  `lead y`: y other than x, of the truck or combination-of-vehicles aggregate, full width at
        least 80 in, and followed by x; the applicability asks that some such y exists.
    b5+b6  obligation: for every such y, not (holdsFor .time p.truck_space_recovery_time "x"
        (x follows y and rel_surface_gap(x, y) < 500 ft)). The gap is the nearest-point distance
        between the bodies (no component selected).
    b7  (lifts_duty, negated in the applicability) some road user z other than x, of the vehicle
        or combination-of-vehicles aggregate, that x is overtaking
        (`drv_interaction_overtaking [x, z]` with p.same_direction_tolerance, p.speed_resolution).
    b8  (lifts_duty, negated in the applicability) x not at rest (not `drv_motion_halted [x]`
        with p.speed_resolution) and x occupies (`rel_occupies`) a region of kind lane (st.lane,
        the quantifier's kind) whose count of lanes in its direction
        (`st_lane_adjacency_count`, st.lane_adjacency) is at least 2.

  Choices the record left open: none beyond the record's own narrowings; no narrowing declared.

  Literals the text states (each written through its Units constructor):
    b2: 80 in — 80 inches
    b4: 80 in — 80 inches
    b6: 500 ft — 500 feet
    b8: 2 count — two or more

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_127_2

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"
/-- Quantified variables: the followed road user, the overtaken road user, x's lane. -/
def vY : Arg := .var "y"
def vZ : Arg := .var "z"
def vR : Arg := .var "r"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pSameDirectionTolerance : Term := .param "p.same_direction_tolerance"
def pSpeedResolution : Term := .param "p.speed_resolution"
def pTruckSpaceRecoveryTime : Term := .param "p.truck_space_recovery_time"

def zeroMetres : Term := .lit Q.zero .metre

/-- The text's literals. -/
def eightyInches : Term := .lit (Units.inches 80) .metre        -- b2, b4
def fiveHundredFeet : Term := .lit (Units.feet 500) .metre      -- b6
def twoLanes : Term := .lit (Q.ofInt 2) .count                  -- b8

/-- The admitted aggregates. -/
def aggTruck : String := "DEF-NRS-484A-305::truck"
def aggCombination : String := "DEF-NRS-484A-050::combination_of_vehicles"
def aggVehicle : String := "DEF-NRS-484A-320::vehicle"

def ofAggregate (v : Arg) (id : String) : Formula := .atom "ru_aggregate" [v, .lit id] []

/-- Of the truck or the combination-of-vehicles aggregate (b1, b4). -/
def truckOrCombination (v : Arg) : Formula :=
  .or (ofAggregate v aggTruck) (ofAggregate v aggCombination)

/-- Full width at least 80 in (b2, b4). -/
def wide (v : Arg) : Formula :=
  .cmp (.measure "kin_extent" [v, .lit "width"]) .ge eightyInches

/-- x follows v (b3). -/
def follows (v : Arg) : Formula :=
  .derived "drv_interaction_following" [vX, v] [pSameDirectionTolerance]

/-- y is a followed road user the duty concerns (b3, b4). -/
def lead : Formula :=
  .and (.not (.same vX vY))
    (.and (truckOrCombination vY)
      (.and (wide vY) (follows vY)))

/-- b7: x is overtaking some vehicle or combination of vehicles other than itself. -/
def overtakingSome : Formula :=
  .existsUser "z"
    (.and (.not (.same vX vZ))
      (.and (.or (ofAggregate vZ aggVehicle) (ofAggregate vZ aggCombination))
        (.derived "drv_interaction_overtaking" [vX, vZ] [pSameDirectionTolerance, pSpeedResolution])))

/-- b8: x moving, in a lane whose count of lanes in its direction is two or more. -/
def movingOnMultiLane : Formula :=
  .and (.not (.derived "drv_motion_halted" [vX] [pSpeedResolution]))
    (.existsRegion (.lit "lane") "r"
      (.and (.atom "rel_occupies" [vX, vR] [])
        (.cmp (.measure "st_lane_adjacency_count" [vR]) .ge twoLanes)))

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-305::truck, ru.aggregate=DEF-NRS-484A-050::combination_of_vehicles -/
def clsX : Formula := truckOrCombination vX

/-- Applicability: b2 (condition): 80 inches or more in overall width; b3 (condition): which is following; b4 (condition): a truck, or combination of vehicles 80 inches or more in overall width; b7 (exception, lifts_duty: negated): but this shall not prevent a truck or combination of vehicles from overtaking and passing any vehicle or combination of vehicles; b8 (exception, lifts_duty: negated): This subsection does not apply to any vehicle or combination of vehicles while moving on a highway on which there are two or more lanes available for traffic moving in the same direction -/
def applicability : Formula :=
  .and (wide vX)
    (.and (.existsUser "y" lead)
      (.and (.not overtakingSome)
        (.not movingOnMultiLane)))

/-- Obligation: b5 (standard): shall, whenever conditions permit; b6 (obligation): leave a space of 500 feet so that an overtaking vehicle may enter and occupy such space without danger -/
def obligation : Formula :=
  .forallUser "y"
    (.implies lead
      (.not (.holdsFor .time pTruckSpaceRecoveryTime "x"
        (.and (follows vY)
          (.cmp (.measure "rel_surface_gap" [vX, vY]) .lt fiveHundredFeet)))))

def rule : Rule :=
  { id := "NRS_484B_127_2"
    laws := ["NRS-484B-127-2"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := []
    intentions := []
    facts := []
    operationalizations :=
      [ { standard := "whenever conditions permit"
          concepts := ["drv.interaction.following", "kin.time", "rel.surface_gap"]
          params := ["p.truck_space_recovery_time"]
          convention := "space-recovery time: a shortfall of the space counts as one conditions permitted x to correct only once it has lasted, while x follows y, for the whole window of length p.truck_space_recovery_time behind the judged observation (holdsFor .time); a shorter shortfall (a cut-in, the lead vehicle's deceleration) is one conditions did not yet permit to correct"
          surrogate := false } ]
    residues := []
    narrowings := []
    surrogate := false
    abstractions := [] }

end TrafficSpec.Rules.NRS_484B_127_2
