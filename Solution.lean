/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

PALOMAR SOLUTION FILE (`Solution.lean`) — SA3Refutes8Over21.
Discharges all 5 headline targets from `Challenge.lean` with byte-exact signatures,
zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, and standard axioms only.
-/
module

public import SA3Refutes8Over21

@[expose] public section

namespace SA3Lower50_131.Palomar

def W_unit : Int := 262
def W_a    : Int := 100
def W_b    : Int := 31

def triTag (x y z : Int) : Nat :=
  if x == y || x == z || y == z then 9
  else if x + z == 2 * y || x + y == 2 * z || y + z == 2 * x then 1
  else if 3 * y == 2 * x + z || 3 * y == x + 2 * z ||
          3 * x == 2 * y + z || 3 * x == y + 2 * z ||
          3 * z == 2 * x + y || 3 * z == x + 2 * y then 2
  else if 4 * y == 3 * x + z || 4 * y == x + 3 * z ||
          4 * x == 3 * y + z || 4 * x == y + 3 * z ||
          4 * z == 3 * x + y || 4 * z == x + 3 * y then 3
  else 0

def triW : Nat → Int
  | 1 => 0
  | 0 => 6
  | 2 => 12
  | 3 => 9
  | _ => 31

def sort4 (t0 t1 t2 t3 : Nat) : Nat × Nat × Nat × Nat :=
  let (a, b) := if t0 ≤ t1 then (t0, t1) else (t1, t0)
  let (c, d) := if t2 ≤ t3 then (t2, t3) else (t3, t2)
  let (a1, c1) := if a ≤ c then (a, c) else (c, a)
  let (b1, d1) := if b ≤ d then (b, d) else (d, b)
  let (b2, c2) := if b1 ≤ c1 then (b1, c1) else (c1, b1)
  (a1, b2, c2, d1)

def quadW (t0 t1 t2 t3 : Nat) : Int :=
  match sort4 t0 t1 t2 t3 with
  | (0, 0, 2, 2) => 3
  | (0, 0, 2, 3) => 2
  | (0, 0, 3, 3) => 1
  | (0, 2, 2, 3) => 4
  | (0, 2, 3, 3) => 2
  | (2, 2, 3, 3) => 7
  | _ => 0

def atoms16 (t0 t1 t2 t3 : Nat) : List Int :=
  let c0 := triW t0; let c1 := triW t1; let c2 := triW t2; let c3 := triW t3
  let q  := quadW t0 t1 t2 t3
  [ W_unit - 4 * W_a + 6 * W_b - c0 - c1 - c2 - c3 + q,
    W_a - 3 * W_b + c0 + c1 + c2 - q,
    W_a - 3 * W_b + c0 + c1 + c3 - q,
    W_b - c0 - c1 + q,
    W_a - 3 * W_b + c0 + c2 + c3 - q,
    W_b - c0 - c2 + q,
    W_b - c0 - c3 + q,
    c0 - q,
    W_a - 3 * W_b + c1 + c2 + c3 - q,
    W_b - c1 - c2 + q,
    W_b - c1 - c3 + q,
    c1 - q,
    W_b - c2 - c3 + q,
    c2 - q,
    c3 - q,
    q ]

def lift8 (a d x y z : Int) : List Int :=
  let h0 := triTag x y z
  let b0 := W_unit; let b1 := W_a; let b2 := W_a; let b3 := W_b
  let b4 := W_a;    let b5 := W_b; let b6 := W_b; let b7 := triW h0
  let ext := fun e : Int =>
    let sx := x == e; let sy := y == e; let sz := z == e
    let r01 := triTag x y e
    let r02 := triTag x z e
    let r12 := triTag y z e
    let q := if sx || sy || sz then triW h0 else quadW h0 r01 r02 r12
    (W_a,
     if sx then W_a else W_b,
     if sy then W_a else W_b,
     triW r01,
     if sz then W_a else W_b,
     triW r02,
     triW r12,
     q)
  let (e00, e01, e02, e03, e04, e05, e06, e07) := ext a
  let (e10, e11, e12, e13, e14, e15, e16, e17) := ext (a + d)
  let (e20, e21, e22, e23, e24, e25, e26, e27) := ext (a + 2 * d)
  let m0 := 2 * b0 - e00 - e10 - e20
  let m1 := 2 * b1 - e01 - e11 - e21
  let m2 := 2 * b2 - e02 - e12 - e22
  let m3 := 2 * b3 - e03 - e13 - e23
  let m4 := 2 * b4 - e04 - e14 - e24
  let m5 := 2 * b5 - e05 - e15 - e25
  let m6 := 2 * b6 - e06 - e16 - e26
  let m7 := 2 * b7 - e07 - e17 - e27
  [ m0 - m1 - m2 - m4 + m3 + m5 + m6 - m7,
    m1 - m3 - m5 + m7,
    m2 - m3 - m6 + m7,
    m3 - m7,
    m4 - m5 - m6 + m7,
    m5 - m7,
    m6 - m7,
    m7 ]

def checkIntervalLifts (N : Nat) : Bool :=
  (List.range N).all fun a =>
    (List.range N).all fun d =>
      if d == 0 || a + 2 * d ≥ N then true
      else
        (List.range N).all fun x =>
          (List.range N).all fun y =>
            if y ≤ x then true
            else
              (List.range N).all fun z =>
                if z ≤ y then true
                else (lift8 (Int.ofNat a) (Int.ofNat d) (Int.ofNat x) (Int.ofNat y) (Int.ofNat z)).all
                       (fun v => decide (0 ≤ v))

theorem target_all_atoms_nonneg (x0 x1 x2 x3 : Int)
    (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) :
    ∀ v ∈ atoms16 (triTag x0 x1 x2) (triTag x0 x1 x3) (triTag x0 x2 x3) (triTag x1 x2 x3),
      0 ≤ v :=
  SA3Lower50_131.all_degree4_atoms_nonneg x0 x1 x2 x3 h01 h02 h03 h12 h13 h23

theorem target_pair_3ap_obstruction (u v a d : Int) (huv : u < v) (hd : 0 < d)
    (hu0 : u ≠ a) (hu1 : u ≠ a + d) (hu2 : u ≠ a + 2 * d)
    (hv0 : v ≠ a) (hv1 : v ≠ a + d) (hv2 : v ≠ a + 2 * d) :
    triW (triTag u v a) + triW (triTag u v (a + d)) + triW (triTag u v (a + 2 * d)) ≤ 30 :=
  SA3Lower50_131.pair_3ap_tag_sum_le_30 u v a d huv hd hu0 hu1 hu2 hv0 hv1 hv2

theorem target_cramer_specialization (B c0 c1 c2 c3 : Int) (hB : 2 ≤ B)
    (h0 : -B < 2 * c0 ∧ 2 * c0 < B)
    (h1 : -B < 2 * c1 ∧ 2 * c1 < B)
    (h2 : -B < 2 * c2 ∧ 2 * c2 < B)
    (h3 : -B < 2 * c3 ∧ 2 * c3 < B)
    (hzero : c0 + c1 * B + c2 * (B * B) + c3 * (B * B * B) = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 :=
  SA3Lower50_131.poly3_specialization_nonzero B c0 c1 c2 c3 hB h0 h1 h2 h3 hzero

theorem target_literal_refutes_8_over_21 :
    (W_a * 21 > 8 * W_unit) ∧
    checkIntervalLifts 8 = true :=
  ⟨by decide, SA3Lower50_131.literal_interval_sa3_feasible_N1_to_8.2.2.2.2.2⟩

theorem target_strict_rational_ladder :
    8 * 131 < 50 * 21 ∧
    50 * 138 < 53 * 131 ∧
    53 * 13 < 5 * 138 ∧
    5 * 2475 < 952 * 13 ∧
    952 * 20165 < 7776 * 2475 ∧
    7776 * 13 < 6 * 20165 ∧
    (100 : Int) * 21 > 8 * 262 :=
  SA3Lower50_131.sa3_strict_rational_ladder

end SA3Lower50_131.Palomar
