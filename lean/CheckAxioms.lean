import Esgk.ShellConstantGain

/-! Run `lake env lean CheckAxioms.lean` after `lake build`. Expected output for
each theorem: `[propext, Classical.choice, Quot.sound]`. -/

#check @Esgk.distinctDistances_refined_shell_integer
#print axioms Esgk.distinctDistances_refined_shell_integer
#check @Esgk.distinctDistances_refined_shell_bounds
#print axioms Esgk.distinctDistances_refined_shell_bounds
#check @Esgk.ShellBalance.shellWeights_valid
#print axioms Esgk.ShellBalance.shellWeights_valid
