import Replay.Gap954Part2

namespace Crossing.Replay.Gap954Part3

def run := piece 954 87381199643 131072 65536 Gap954Part2.stop
-- Native evaluation of this fixed 2^34-position witness can exhaust elaborator fuel.
set_option maxHeartbeats 0 in
def stop : State := state (eval% counters run)
theorem transition : run = some stop := by native_decide

theorem reached : Prefix 954 87381199643 196608 stop :=
  extend Gap954Part2.reached (n := 65536) transition

#print axioms reached

end Crossing.Replay.Gap954Part3
