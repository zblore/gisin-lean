/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Gisin

/-!
# Axioms of the main results

Fails if either theorem of `Challenge.lean`, or the two halves of the argument, comes to depend on
anything beyond Lean's three standard axioms.
-/

/--
info: 'Gisin.abs_chsh_le_of_isProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Gisin.abs_chsh_le_of_isProduct

/--
info: 'Gisin.gisin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Gisin.gisin

/--
info: 'Gisin.exists_chsh_gt_two_of_not_isProduct' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Gisin.exists_chsh_gt_two_of_not_isProduct

/--
info: 'Gisin.isProduct_or_exists_two_schmidt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Gisin.isProduct_or_exists_two_schmidt
