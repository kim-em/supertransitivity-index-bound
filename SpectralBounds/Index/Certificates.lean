module
public import SpectralBounds.Index.Row
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Numeric certificates for the thirteen compact intervals. -/
@[expose] public section
noncomputable section
namespace SpectralBounds.Arithmetic.Table
open Test
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem row1 {I : ℝ} (ha : (21/4) ≤ I) (hh : I ≤ (57/10)) :
    Valid I 16 1 cubic 14 := by
  refine Row.valid (A := (45825757/20000000)) (H := (29843341/12500000)) (u := (305907/1000000))
    (V := (15718297/5000000)) (x := (144668727/100000000)) (m := 17) (n := 31) (d := 5760) ?_ ha hh
  constructor
  case totient => decide +kernel
  all_goals norm_num [gramFactor, Test.count, Test.value]

theorem row2 {I : ℝ} (ha : (57/10) ≤ I) (hh : I ≤ (117/20)) :
    Valid I 18 1 quadratic 11 := by
  refine Row.valid (A := (29843341/12500000)) (H := (241867733/100000000)) (u := (634597/2000000))
    (V := (16081679/5000000)) (x := (159816859/100000000)) (m := 19) (n := 34) (d := 92160) ?_ ha hh
  constructor
  case totient => decide +kernel
  all_goals norm_num [gramFactor, Test.count, Test.value]

theorem row3 {I : ℝ} (ha : (117/20) ≤ I) (hh : I ≤ (31/5)) :
    Valid I 22 1 quadratic 9 := by
  refine Row.valid (A := (241867733/100000000)) (H := (31124749/12500000)) (u := (3416341/10000000))
    (V := (6764559/2000000)) (x := (263633/160000)) (m := 22) (n := 35) (d := 1658880) ?_ ha hh
  constructor
  case totient => decide +kernel
  all_goals norm_num [gramFactor, Test.count, Test.value]

theorem row4 {I : ℝ} (ha : (31/5) ≤ I) (hh : I ≤ (32/5)) :
    Valid I 28 1 quadratic 8 := by
  refine Row.valid (A := (31124749/12500000)) (H := (252982213/100000000)) (u := (3543519/10000000))
    (V := (17375901/5000000)) (x := (35231037/20000000)) (m := 25) (n := 37) (d := 36495360) ?_ ha hh
  constructor
  case totient => decide +kernel
  all_goals norm_num [gramFactor, Test.count, Test.value]

theorem row5 {I : ℝ} (ha : (32/5) ≤ I) (hh : I ≤ (27/4)) :
    Valid I 22 2 quadratic 263 := by
  refine Row.valid (A := (252982213/100000000)) (H := (129903811/50000000)) (u := (937257/2500000))
    (V := (290799/80000)) (x := (182556021/100000000)) (m := 26) (n := 38) (d := 1658880) ?_ ha hh
  constructor
  case totient => decide +kernel
  all_goals norm_num [gramFactor, Test.count, Test.value]

theorem row6 {I : ℝ} (ha : (27/4) ≤ I) (hh : I ≤ 8) :
    Valid I 18 2 quadratic 517 := by
  refine Row.valid (A := (129903811/50000000)) (H := (282842713/100000000)) (u := (34831/80000))
    (V := (41845159/10000000)) (x := (9679223/5000000)) (m := 24) (n := 40) (d := 92160) ?_ ha hh
  constructor
  case totient => decide +kernel
  all_goals norm_num [gramFactor, Test.count, Test.value]

theorem row7 {I : ℝ} (ha : 8 ≤ I) (hh : I ≤ (19/2)) :
    Valid I 28 2 quadratic 30 := by
  refine Row.valid (A := (282842713/100000000)) (H := (308220701/100000000)) (u := (196351/400000))
    (V := (24075181/5000000)) (x := (231351439/100000000)) (m := 27) (n := 48) (d := 36495360) ?_ ha hh
  constructor
  case totient => decide +kernel
  all_goals norm_num [gramFactor, Test.count, Test.value]

theorem row8 {I : ℝ} (ha : (19/2) ≤ I) (hh : I ≤ 12) :
    Valid I 28 3 quadratic 1640 := by
  refine Row.valid (A := (308220701/100000000)) (H := (173205081/50000000)) (u := (1400291/2500000))
    (V := (1456043/250000)) (x := (54766131/20000000)) (m := 31) (n := 57) (d := 36495360) ?_ ha hh
  constructor
  case totient => decide +kernel
  all_goals norm_num [gramFactor, Test.count, Test.value]

theorem row9 {I : ℝ} (ha : 12 ≤ I) (hh : I ≤ 16) :
    Valid I 40 4 linear 506 := by
  refine Row.valid (A := (173205081/50000000)) (H := (400000001/100000000)) (u := (3193037/5000000))
    (V := (36878583/5000000)) (x := (339202639/100000000)) (m := 41) (n := 72) (d := 1103619686400) ?_ ha hh
  constructor
  case totient => decide +kernel
  all_goals norm_num [gramFactor, Test.count, Test.value]

theorem row10 {I : ℝ} (ha : 16 ≤ I) (hh : I ≤ 20) :
    Valid I 40 6 linear 1716 := by
  refine Row.valid (A := (400000001/100000000)) (H := (111803399/25000000)) (u := (1391539/2000000))
    (V := (22203479/2500000)) (x := (433297779/100000000)) (m := 42) (n := 96) (d := 1103619686400) ?_ ha hh
  constructor
  case totient => decide +kernel
  all_goals norm_num [gramFactor, Test.count, Test.value]

theorem row11 {I : ℝ} (ha : 20 ≤ I) (hh : I ≤ 30) :
    Valid I 58 8 linear 188 := by
  refine Row.valid (A := (111803399/25000000)) (H := (273861279/50000000)) (u := (7935419/10000000))
    (V := (125372063/10000000)) (x := (258995643/50000000)) (m := 56) (n := 120) (d := 4434961926979584000) ?_ ha hh
  constructor
  case totient => decide +kernel
  all_goals norm_num [gramFactor, Test.count, Test.value]

theorem row12 {I : ℝ} (ha : 30 ≤ I) (hh : I ≤ 40) :
    Valid I 66 13 linear 460 := by
  refine Row.valid (A := (273861279/50000000)) (H := (632455533/100000000)) (u := (1718377/2000000))
    (V := (161082543/10000000)) (x := (351188947/50000000)) (m := 65) (n := 180) (d := 15433667505888952320000) ?_ ha hh
  constructor
  case totient => decide +kernel
  all_goals norm_num [gramFactor, Test.count, Test.value]

theorem row13 {I : ℝ} (ha : 40 ≤ I) (hh : I ≤ 60) :
    Valid I 96 18 linear 295 := by
  refine Row.valid (A := (632455533/100000000)) (H := (77459667/10000000)) (u := (9475573/10000000))
    (V := (28909989/1250000)) (x := (172187857/20000000)) (m := 91) (n := 240) (d := 2889580108622269166177904230400000) ?_ ha hh
  constructor
  case totient => decide +kernel
  all_goals norm_num [gramFactor, Test.count, Test.value]

theorem cover {I : ℝ} (hl : 21/4 ≤ I) (hu : I ≤ 60) :
    ∃ P r t b, Valid I P r t b := by
  rcases le_total I (57/10) with h | h1
  · exact ⟨_,_,_,_,row1 hl h⟩
  rcases le_total I (117/20) with h | h2
  · exact ⟨_,_,_,_,row2 h1 h⟩
  rcases le_total I (31/5) with h | h3
  · exact ⟨_,_,_,_,row3 h2 h⟩
  rcases le_total I (32/5) with h | h4
  · exact ⟨_,_,_,_,row4 h3 h⟩
  rcases le_total I (27/4) with h | h5
  · exact ⟨_,_,_,_,row5 h4 h⟩
  rcases le_total I 8 with h | h6
  · exact ⟨_,_,_,_,row6 h5 h⟩
  rcases le_total I (19/2) with h | h7
  · exact ⟨_,_,_,_,row7 h6 h⟩
  rcases le_total I 12 with h | h8
  · exact ⟨_,_,_,_,row8 h7 h⟩
  rcases le_total I 16 with h | h9
  · exact ⟨_,_,_,_,row9 h8 h⟩
  rcases le_total I 20 with h | h10
  · exact ⟨_,_,_,_,row10 h9 h⟩
  rcases le_total I 30 with h | h11
  · exact ⟨_,_,_,_,row11 h10 h⟩
  rcases le_total I 40 with h | h12
  · exact ⟨_,_,_,_,row12 h11 h⟩
  exact ⟨_,_,_,_,row13 h12 hu⟩
