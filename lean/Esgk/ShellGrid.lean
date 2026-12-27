/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Std

namespace Esgk.ShellBalance

/-- The first radial cell starts at this radius and ends at 63. -/
def innerEdgeRadius : Nat := 60

theorem innerEdgeRadius_pos : 0 < innerEdgeRadius := by decide

/-- The successive radial endpoints, including the outside endpoint at index 11. -/
def lowerEdgeRadius (j : Nat) : Nat :=
  if j = 0 then innerEdgeRadius else if j = 10 then 89 else if j = 11 then 90 else 60 + 3 * j

/-- The upper endpoint is the next radial endpoint. -/
def upperEdgeRadius (j : Nat) : Nat := lowerEdgeRadius (j + 1)

theorem lowerEdgeRadius_pos (j : Nat) : 0 < lowerEdgeRadius j := by
  unfold lowerEdgeRadius
  split
  · exact innerEdgeRadius_pos
  · split
    · decide
    · split
      · decide
      · omega

end Esgk.ShellBalance
