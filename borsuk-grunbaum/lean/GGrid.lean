import GPeak
noncomputable section
namespace G3
set_option maxHeartbeats 1200000
lemma cell0 : Interval 0 0.013 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell1 : Interval 0.013 0.121 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell2 : Interval 0.121 0.167 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell3 : Interval 0.167 0.188 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell4 : Interval 0.188 0.203 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell5 : Interval 0.203 0.218 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell6 : Interval 0.218 0.245 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell7 : Interval 0.245 0.305 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell8 : Interval 0.305 0.435 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell9 : Interval 0.435 0.7 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell10 : Interval 0.7 1.065 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell11 : Interval 1.065 1.265 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell12 : Interval 1.265 1.361 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell13 : Interval 1.361 1.405 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell14 : Interval 1.405 1.426 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell15 : Interval 1.426 1.44 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell16 : Interval 1.44 1.454 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell17 : Interval 1.454 1.477 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell18 : Interval 1.477 1.526 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell19 : Interval 1.526 1.638 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell20 : Interval 1.638 1.904 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell21 : Interval 1.904 2.538 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell22 : Interval 2.538 3.212 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell23 : Interval 3.212 3.469 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell24 : Interval 3.469 3.561 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell25 : Interval 3.561 3.594 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell26 : Interval 3.594 3.626 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell27 : Interval 3.626 3.658 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell28 : Interval 3.658 3.746 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma cell29 : Interval 3.746 4 := by
  apply step <;> norm_num [upper, P, mid, top, a, b, c, C]
lemma grid : Interval 0 4 :=
  (combine (combine (combine (combine cell0 (combine cell1 cell2)) (combine (combine cell3 cell4) (combine cell5 cell6))) (combine (combine (combine cell7 cell8) (combine cell9 cell10)) (combine (combine cell11 cell12) (combine cell13 cell14)))) (combine (combine (combine cell15 (combine cell16 cell17)) (combine (combine cell18 cell19) (combine cell20 cell21))) (combine (combine (combine cell22 cell23) (combine cell24 cell25)) (combine (combine cell26 cell27) (combine cell28 cell29)))))
#print axioms grid
