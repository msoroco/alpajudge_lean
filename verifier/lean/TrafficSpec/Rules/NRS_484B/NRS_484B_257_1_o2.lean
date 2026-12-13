/-
  NRS_484B_257_1_o2 — NRS-484B-257-1

  THE READING (the blueprint's; the coding session records here, per span, how each element,
  operationalization and composition below is written, and every choice the text did not dictate).

  Spans:
    e1 (exception): Except when traffic is being controlled by a police officer
    e2 (exception): or a traffic-control signal:
    e3 (boilerplate): 1.
    e4 (trigger): When proper signs have been erected,
    e5 (subject): the driver of a vehicle
    e6 (sibling): shall stop or yield
    e7 (sibling): at a clearly marked stop line
    e8 (sibling): or, if there is none, before entering the crosswalk on the near side of the intersection
    e9 (sibling): or, if there is none, then at the point nearest the intersection where the driver has a view of approaching traffic on the through highway.
    f1 (condition): After having stopped or, in the event of a yield sign, slowed or stopped,
    f2 (subject): the driver
    f3 (obligation): shall yield
    f4 (standard): the right-of-way
    f5 (condition): to other vehicles which have entered the intersection
    f6 (condition): from such through highway
    f7 (standard): or which are approaching so closely on such through highway as to constitute an immediate hazard during the time such driver is moving across or within the intersection.

  Elements (span → atoms, derived):
    e1: atoms ['dev.human_direction', 'dev.governs', 'ru.aggregate=DEF-NRS-484A-285::traffic', 'st.lane_enters', 'st.travel_region', 'st.intersection'], derived []
    e2: atoms ['dev.traffic_signal', 'dev.governs', 'dev.inoperative'], derived []
    e4: atoms ['dev.stop_sign', 'dev.yield_sign', 'dev.governs', 'st.lane_enters', 'st.travel_region', 'rel.occupies', 'st.intersection'], derived []
    e5: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    f1: atoms ['kin.accel_longitudinal', 'dev.stop_sign', 'dev.yield_sign', 'dev.governs', 'st.stop_line', 'st.crosswalk', 'st.entrance_of', 'st.region_geometry', 'prim.region_offset_along', 'st.sight_along_way', 'st.highway', 'st.on_way', 'rel.occupies', 'st.lane_enters', 'st.travel_region', 'st.intersection'], derived ['drv.motion.halted']
    f2: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle'], derived []
    f3: atoms ['rel.occupies', 'st.intersection'], derived []
    f5: atoms ['ru.aggregate=DEF-NRS-484A-320::vehicle', 'rel.occupies', 'st.intersection', 'st.lane_enters', 'st.travel_region'], derived []
    f6: atoms ['st.highway', 'st.on_way', 'dev.stop_sign', 'dev.yield_sign', 'dev.governs', 'st.lane_enters', 'st.travel_region'], derived []

  How each is written.
    e5/f2  the class of x: `ru_aggregate x DEF-NRS-484A-320::vehicle`.
    e4     the selection of (i, c): x's entry into intersection i (`rises (rel_occupies x i)`), x
           occupying carrier c (`travel_region`) at the entry or at the observation before it
           (`rel_occupies x c ∨ rises (¬ rel_occupies x c)`: the second disjunct is "not now, and at
           the previous observation"), `st_lane_enters c i`, and a stop sign or a yield sign governing
           c (`dev_governs`).
    e1     `ru_aggregate x DEF-NRS-484A-285::traffic` and a `human_direction` device of role
           police_officer governing c or i; negated in the selection (lifts_duty). It speaks of the
           selected c and i, so it is part of the selection the obligation repeats.
    e2     a `traffic_signal` governing c or i that is in operation (`dev_inoperative` false and not
           showing `dark`); negated in the selection (lifts_duty).
    f1     the search "run back from x's entry through c": `since (occ x c ∨ occ x i) (occ x c ∧ act)`
           — at some observation, x on c doing the act, and x on c or in i at every observation from
           then to the entry. The act is a rest (`drv_motion_halted x p.speed_resolution`) at the
           place, or, where no stop sign governs c (so, by the selection, a yield sign does), a
           slowing (`kin_accel_longitudinal x < −p.decel_resolution`) not past the place. The place,
           in the order the words give it:
             (a) a stop line s marking c (`st_entrance_of s c`) marked on the pavement
                 (`st_stop_line_marked_by s pavement`): not past it is the reference point not beyond
                 it along c (`prim_region_offset_along x s c ≥ 0`); at it is that and the body within
                 p.stop_point_tolerance of it (`st_region_geometry_distance x s`);
             (b) where no such line exists, a crosswalk w marking c: not past it is x not in it and
                 the reference point not beyond it along c; at it is that and the body within
                 p.stop_point_tolerance of it;
             (c) where neither exists, x outside i: not past is x not in i; at it is that, the body
                 within p.stop_point_tolerance of i, and `st_sight_along_way x h` at least
                 p.stop_view_sight_distance along every highway h on which i lies and c does not.
    f6     the through highway h: `st_highway h`, `st_on_way i h`, not `st_on_way c h`, and no
           carrier c2 on h with `st_lane_enters c2 i` governed by a stop or a yield sign.
    f5/f4  (i) y in i at the entry, having occupied i continuously since it occupied a carrier c_y
           of h entering i (`since (occ y i) (occ y c_y)`), with
           `prim_closest_approach_within x y p.conflict_horizon` and
           `prim_closest_approach_distance x y p.conflict_horizon < p.conflict_clearance`.
    f7     (ii) y on c_y and not in i with `prim_region_gap_along y i c_y < kin_speed y ·
           p.minor_entry_critical_gap`.
    f3     the obligation is judged at the entry: for every intersection i and every carrier c the
           selection (with both exceptions and the search) picks, no vehicle y other than x is in
           case (i) or (ii) — owed through every carrier x occupies.

  No magnitude below is this file's own: parameters name the reading, literals are the text's.
-/
import TrafficSpec.Core.Language.Rule

namespace TrafficSpec.Rules.NRS_484B_257_1_o2

/-- The binders, as arguments (order and names are the node's). -/
def vX : Arg := .var "x"

/-- The reading's parameters; no value of any of them lives in this file. -/
def pConflictClearance : Term := .param "p.conflict_clearance"
def pConflictHorizon : Term := .param "p.conflict_horizon"
def pDecelResolution : Term := .param "p.decel_resolution"
def pMinorEntryCriticalGap : Term := .param "p.minor_entry_critical_gap"
def pSpeedResolution : Term := .param "p.speed_resolution"
def pStopPointTolerance : Term := .param "p.stop_point_tolerance"
def pStopViewSightDistance : Term := .param "p.stop_view_sight_distance"

def zeroMetres : Term := .lit Q.zero .metre

def vehicleAggregate : String := "DEF-NRS-484A-320::vehicle"
def trafficAggregate : String := "DEF-NRS-484A-285::traffic"

/-- Road user `u` occupies region `r`. -/
def occ (u r : String) : Formula := .atom "rel_occupies" [.var u, .var r] []
/-- Carrier `c` is an approach to intersection `i`. -/
def enters (c i : String) : Formula := .atom "st_lane_enters" [.var c, .var i] []
/-- Region `r` lies on highway `h`. -/
def onWay (r h : String) : Formula := .atom "st_on_way" [.var r, .var h] []
/-- Device `d` governs region `r`. -/
def gov (d r : String) : Formula := .atom "dev_governs" [.var d, .var r] []
/-- Some device of the kind governs region `r`. -/
def signed (kind d r : String) : Formula := .existsDevice (.lit kind) d (gov d r)
/-- The body of x within p.stop_point_tolerance of region `r`. -/
def nearX (r : String) : Formula :=
  .cmp (.measure "st_region_geometry_distance" [vX, .var r]) .le pStopPointTolerance
/-- x's reference point not beyond region `r` along carrier `c`. -/
def notBeyond (r c : String) : Formula :=
  .cmp (.quantity "prim_region_offset_along" [vX, .var r, .var c] []) .ge zeroMetres

/-- Class of `x`: ru.aggregate=DEF-NRS-484A-320::vehicle -/
def clsX : Formula := .atom "ru_aggregate" [vX, .lit vehicleAggregate] []

/-- e4: x enters i, occupying at the entry or at the observation before a carrier c that enters i
    and that a stop sign or a yield sign governs. -/
def selection (i c : String) : Formula :=
  .and (.rises (occ "x" i))
    (.and (.or (occ "x" c) (.rises (.not (occ "x" c))))
      (.and (enters c i)
        (.or (signed "stop_sign" "d_stop" c) (signed "yield_sign" "d_yield" c))))

/-- e1: traffic (x's own) controlled by a police officer governing c or i. -/
def policeControl (i c : String) : Formula :=
  .and (.atom "ru_aggregate" [vX, .lit trafficAggregate] [])
    (.existsDevice (.lit "human_direction") "d_police"
      (.and (.atom "dev_human_direction_role" [.var "d_police", .lit "police_officer"] [])
        (.or (gov "d_police" c) (gov "d_police" i))))

/-- e2: an operating traffic-control signal governing c or i. -/
def signalControl (i c : String) : Formula :=
  .existsDevice (.lit "traffic_signal") "d_signal"
    (.and (.or (gov "d_signal" c) (gov "d_signal" i))
      (.and (.not (.atom "dev_inoperative" [.var "d_signal"] []))
        (.not (.atom "dev_traffic_signal_shows" [.var "d_signal", .lit "dark"] []))))

/-- f1: x at rest. -/
def rest : Formula := .derived "drv_motion_halted" [vX] [pSpeedResolution]

/-- f1: a slowing, which counts where no stop sign governs c (by the selection, under a yield sign). -/
def slow (c : String) : Formula :=
  .and (.not (signed "stop_sign" "d_stop_act" c))
    (.cmp (.measure "kin_accel_longitudinal" [vX]) .lt (.neg pDecelResolution))

/-- A pavement-marked stop line marks c. -/
def hasLine (c : String) : Formula :=
  .existsRegion (.lit "stop_line") "s_any"
    (.and (.atom "st_entrance_of" [.var "s_any", .var c] [])
      (.atom "st_stop_line_marked_by" [.var "s_any", .lit "pavement"] []))

/-- A crosswalk marks c. -/
def hasCrosswalk (c : String) : Formula :=
  .existsRegion (.lit "crosswalk") "w_any" (.atom "st_entrance_of" [.var "w_any", .var c] [])

/-- (a) the act at the clearly marked stop line. -/
def lineAct (c : String) : Formula :=
  .existsRegion (.lit "stop_line") "s"
    (.and (.atom "st_entrance_of" [.var "s", .var c] [])
      (.and (.atom "st_stop_line_marked_by" [.var "s", .lit "pavement"] [])
        (.and (notBeyond "s" c)
          (.or (slow c) (.and rest (nearX "s"))))))

/-- (b) where there is no such line, the act before entering the near crosswalk. -/
def crosswalkAct (c : String) : Formula :=
  .and (.not (hasLine c))
    (.existsRegion (.lit "crosswalk") "w"
      (.and (.atom "st_entrance_of" [.var "w", .var c] [])
        (.and (.not (occ "x" "w"))
          (.and (notBeyond "w" c)
            (.or (slow c) (.and rest (nearX "w")))))))

/-- (c) where there is neither, the act outside i, a rest near i with the view along every
    intersecting highway. -/
def pointAct (i c : String) : Formula :=
  .and (.not (hasLine c))
    (.and (.not (hasCrosswalk c))
      (.and (.not (occ "x" i))
        (.or (slow c)
          (.and rest
            (.and (nearX i)
              (.forallRegion (.lit "highway") "h_view"
                (.implies (.and (onWay i "h_view") (.not (onWay c "h_view")))
                  (.cmp (.measure "st_sight_along_way" [vX, .var "h_view"]) .ge
                    pStopViewSightDistance))))))))

/-- f1: the act the first sentence requires, at one observation. -/
def act (i c : String) : Formula :=
  .or (lineAct c) (.or (crosswalkAct c) (pointAct i c))

/-- f1: the search run back from the entry through c. -/
def search (i c : String) : Formula :=
  .since (.or (occ "x" c) (occ "x" i)) (.and (occ "x" c) (act i c))

/-- The whole selection of (i, c): e4, both exceptions negated, and f1. -/
def engaged (i c : String) : Formula :=
  .and (selection i c)
    (.and (.not (policeControl i c))
      (.and (.not (signalControl i c)) (search i c)))

/-- Applicability: e1 (exception, lifts_duty: negated): Except when traffic is being controlled by a police officer; e2 (exception, lifts_duty: negated): or a traffic-control signal:; e4 (trigger): When proper signs have been erected,; f1 (condition): After having stopped or, in the event of a yield sign, slowed or stopped,; f5 (condition): to other vehicles which have entered the intersection; f6 (condition): from such through highway -/
def applicability : Formula :=
  .existsRegion (.lit "intersection") "i"
    (.existsRegion (.lit "travel_region") "c" (engaged "i" "c"))

/-- f6: h is a through highway at i for an approach on c. -/
def throughHighway (h i c : String) : Formula :=
  .and (onWay i h)
    (.and (.not (onWay c h))
      (.not (.existsRegion (.lit "travel_region") "c_other"
        (.and (onWay "c_other" h)
          (.and (enters "c_other" i)
            (.or (signed "stop_sign" "d_stop_other" "c_other")
              (signed "yield_sign" "d_yield_other" "c_other")))))))

/-- f5/f4: y has entered i from c_y and is in conflict with x. -/
def inConflict (i cy : String) : Formula :=
  .and (occ "y" i)
    (.and (.since (occ "y" i) (occ "y" cy))
      (.and (.derived "prim_closest_approach_within" [vX, .var "y"] [pConflictHorizon])
        (.cmp (.quantity "prim_closest_approach_distance" [vX, .var "y"] [pConflictHorizon])
          .lt pConflictClearance)))

/-- f7: y approaches i on c_y so closely as to be an immediate hazard. -/
def approachingClosely (i cy : String) : Formula :=
  .and (occ "y" cy)
    (.and (.not (occ "y" i))
      (.cmp (.quantity "prim_region_gap_along" [.var "y", .var i, .var cy] []) .lt
        (.mul (.measure "kin_speed" [.var "y"]) pMinorEntryCriticalGap)))

/-- Some other vehicle y x must yield to at i, for the approach on c. -/
def protectedVehicle (i c : String) : Formula :=
  .existsUser "y"
    (.and (.atom "ru_aggregate" [.var "y", .lit vehicleAggregate] [])
      (.and (.not (.same vX (.var "y")))
        (.existsRegion (.lit "highway") "h"
          (.and (throughHighway "h" i c)
            (.existsRegion (.lit "travel_region") "cy"
              (.and (onWay "cy" "h")
                (.and (enters "cy" i)
                  (.or (inConflict i "cy") (approachingClosely i "cy")))))))))

/-- Obligation: f3 (obligation): shall yield; f4 (standard): the right-of-way; f7 (standard): or which are approaching so closely on such through highway as to constitute an immediate hazard during the time such driver is moving across or within the intersection. -/
def obligation : Formula :=
  .forallRegion (.lit "intersection") "i"
    (.forallRegion (.lit "travel_region") "c"
      (.implies (engaged "i" "c") (.not (protectedVehicle "i" "c"))))

def rule : Rule :=
  { id := "NRS_484B_257_1_o2"
    laws := ["NRS-484B-257-1"]
    binders :=
      [ { name := "x", cls := clsX } ]
    applicability := applicability
    obligation := obligation
    assumptions := []
    intentions := []
    facts := []
    operationalizations :=
      [ { standard := "the right-of-way"
          concepts := ["prim.closest_approach_distance", "prim.closest_approach_within"]
          params := ["p.conflict_horizon", "p.conflict_clearance"]
          convention := "DEF-NRS-484A-210 'circumstances of direction, speed and proximity as to give rise to the danger of a crash' bounded, for a vehicle already within the intersection, by the time-to-collision conflict convention: closest approach of the centres within p.conflict_horizon at a predicted centre distance below p.conflict_clearance."
          surrogate := false }
      , { standard := "approaching so closely on such through highway as to constitute an immediate hazard during the time such driver is moving across or within the intersection"
          concepts := ["kin.speed", "prim.region_gap_along", "rel.occupies", "st.highway", "st.lane_enters", "st.on_way"]
          params := ["p.minor_entry_critical_gap"]
          convention := "Gap-acceptance convention: a vehicle y on a carrier c_y of the through highway h (st.on_way c_y h) entering i (st.lane_enters), not yet in i, is an immediate hazard during x's crossing where its gap to i along c_y (prim.region_gap_along(y, i, c_y)) is below its speed (kin.speed) times the critical gap a minor-road entry needs; the measured speed enters the bound."
          surrogate := false } ]
    residues := []  -- the node's, verbatim; not yours to change
    narrowings := []
    surrogate := false
    abstractions := [] }

end TrafficSpec.Rules.NRS_484B_257_1_o2
