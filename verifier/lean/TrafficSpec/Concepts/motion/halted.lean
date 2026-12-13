/-
  drv.motion.halted — Road user x is at rest at an observation: its motion shows "complete cessation from movement". It holds at an observation where x's speed (kin.speed, m/s) is at most the formal speed_tolerance, the source's resolution below which a measured speed counts as no movement; it is false where the speed exceeds the tolerance, and unknown where the speed is not observed. It is a state at one observation. Not denoted: a halt held for a duration, a parked or unattended vehicle, an engine that is off, a lit brake lamp or a pressed service brake, or the place where x is.

  Based on the posted definition `DEF-NRS-484A-255`: the contract above is this record's reading
  of it, not its text.

  The posted text (the definition's words; the concept denotes its contract):
    “Stop,” when required, means complete cessation from movement.

  THE READING (the blueprint's; the session records here, per element, how the contract's words are
  written, and every choice the contract did not dictate).

  Elements (contract words → atoms, concepts):
    x's speed (kin.speed, m/s) is at most the formal speed_tolerance: atoms ['kin.speed'], concepts []
      written `kin_speed x ≤ speed_tolerance` (`.cmp … .le …`); "at most" is the contract's own
      inclusive bound, so no reading was chosen. An unobserved speed leaves the comparison unknown.

  Narrowings: none — the contract dictates the formula.

  No magnitude below is this file's own: parameters are formals the caller fills.
-/
import TrafficSpec.Core.Language.Concept

namespace TrafficSpec.Concepts.motion.halted

/-- The formal arguments, as `Arg`s (a literal formal is written `.var` and filled by the caller). -/
def aX : Arg := .var "x"

/-- The formal parameters, as `Term`s; no value of any of them lives in this file. -/
def pSpeedTolerance : Term := .param "speed_tolerance"

/-- x's speed (kin.speed, m/s) is at most the formal speed_tolerance. The comparison is three-valued:
    true where the speed is at most the tolerance, false where it exceeds it, unknown where
    kin.speed is not observed. One observation; no window, no place. -/
def body : Formula :=
  .cmp (.measure "kin_speed" [aX]) .le pSpeedTolerance

def concept : Concept :=
  { id := "drv.motion.halted"
    contract := "Road user x is at rest at an observation: its motion shows \"complete cessation from movement\". It holds at an observation where x's speed (kin.speed, m/s) is at most the formal speed_tolerance, the source's resolution below which a measured speed counts as no movement; it is false where the speed exceeds the tolerance, and unknown where the speed is not observed. It is a state at one observation. Not denoted: a halt held for a duration, a parked or unattended vehicle, an engine that is off, a lit brake lamp or a pressed service brake, or the place where x is."
    definition := some "DEF-NRS-484A-255"
    args := [("x", .track)]
    params := [⟨"speed_tolerance", .metrePerSecond⟩]
    body := .formula body
    residues := ["The definition's scope words say when this meaning of 'stop' applies (where a law requires a stop); the calling rule decides that, the state does not."]  -- the record's, verbatim; not yours to change
    narrowings := []  -- one { span := "<words of the contract>", why := "<why>", kind := "reading" } per reading you chose that the contract leaves open, explained in the header
    supersedes := none }

end TrafficSpec.Concepts.motion.halted
