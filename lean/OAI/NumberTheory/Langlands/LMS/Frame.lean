module

public import OAI.NumberTheory.Langlands.Swap
public import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Spectator frames

We stabilize using single-spectator representatives invariant under
changing the spectator copy. This file defines the local operations and
isolates the diagram identities for working with points in frames.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Frame
variable {C : Ac} [Tensor C] [Rows C]

section
variable {S : LMS C}
  {A B K D E F : Row C}

def pad (D : Row C) (x : S A) : S (A * D) := S.mul x 0

def rename (e : D.Iso E) : S (A * D) → S (A * E) := S.act ((Row.Iso.refl A).mul e)

def more (E : Row C) (x : S (A * D)) : S (A * (D * E)) :=
  S.act (.mulAssoc ..) (pad E x)

def again (D : Row C) (x : S (A * E)) : S (A * (D * E)) :=
  rename (.mulComm ..) (more D x)

/-- Equality when padded to a common frame, using disjoint copies. -/
def Match (x : S (A * D)) (y : S (A * E)) : Prop := more E x = again D y

def via (e : A.Iso B) : S (A * D) → S (B * D) :=
  S.act (e.mul (.refl D))

def both (h : A.Same B) (x : S (A * D)) (y : S (B * D)) : S (h.sum * D) :=
  S.act (Row.Iso.sumMul h D).symm (S.sum (h.mul .rfl) x y)

def weave (x : S (A * D)) (y : S (B * E)) : S ((A * B) * (D * E)) :=
  S.act (.four ..) (S.mul x y)

end

/-- Diagram identities. -/
class Rules (S : LMS C) : Prop where
  swap {A D E} (x : S (A * D)) (y : S (A * E)) : Match x y → Match y x
  more_match {A D E} (F) (x : S (A * D)) (y : S (A * E)) :
    Match (more F x) y ↔ Match x y
  rename_match {A D E F} (e : Row.Iso D F) (x : S (A * D)) (y : S (A * E)) :
    Match (rename e x) y ↔ Match x y
  more_via {A B D} (E) (e : Row.Iso A B) (x : S (A * D)) :
    more E (via e x) = via e (more E x)
  again_via {A B D} (E) (e : Row.Iso A B) (x : S (A * D)) :
    again E (via e x) = via e (again E x)
  more_both {A B D} (E) (h : Row.Same A B) (x : S (A * D)) (y : S (B * D)) :
    more E (both h x y) = both h (more E x) (more E y)
  again_both {A B D} (E) (h : Row.Same A B) (x : S (A * D)) (y : S (B * D)) :
    again E (both h x y) = both h (again E x) (again E y)
  rename_weave {A B D E D' E'} (e : Row.Iso D D') (f : Row.Iso E E')
      (x : S (A * D)) (y : S (B * E)) :
    rename (e.mul f) (weave x y) = weave (rename e x) (rename f y)
  more_weave {A B D E} (D' E') (x : S (A * D)) (y : S (B * E)) :
    more (D' * E') (weave x y) = rename (.four ..) (weave (more D' x) (more E' y))
  again_weave {A B D E} (D' E') (x : S (A * D)) (y : S (B * E)) :
    again (D' * E') (weave x y) = rename (.four ..) (weave (again D' x) (again E' y))
  weave_pad {A B} (D E) (x : S A) (y : S B) :
    weave (pad D x) (pad E y) = pad (D * E) (S.mul x y)
  unroll {A D} (x : S (A * D)) :
    S.act (.mulAssoc ..) (rename (.mulOne D) (weave x (0 : S (D * 1)))) = again D x
  entangle {A B} (x : S (A * B)) :
    rename (.mulComm B A) (weave x (S.act (.mulComm ..) x)) =
      S.act (.swapLeft A B) (S.mul x x)
  via_refl {A D} (x : S (A * D)) : via (.refl A) x = x
  via_trans {A B K D} (e : Row.Iso A B) (f : Row.Iso B K) (x : S (A * D)) :
    via (e.trans f) x = via f (via e x)
  via_sum {A B A' B' D} (e : Row.Iso A A') (f : Row.Iso B B') (h : A.Same B)
      (x : S (A * D)) (y : S (B * D)) :
    via (e.sum f h) (both h x y) = both (h.via e f) (via e x) (via f y)
  via_sumAssoc {A B K D} (h : Row.Same A B) (k : Row.Same B K)
      (x : S (A * D)) (y : S (B * D)) (z : S (K * D)) :
    via (.sumAssoc h k) (both (h.sumLeft k) (both h x y) z) =
      both (h.sumRight k) x (both k y z)
  via_sumComm {A B D} (h : Row.Same A B) (x : S (A * D)) (y : S (B * D)) :
    via (.sumComm h) (both h x y) = both h.symm y x
  via_mul {A B A' B' D E} (e : Row.Iso A A') (f : Row.Iso B B')
      (x : S (A * D)) (y : S (B * E)) :
    via (e.mul f) (weave x y) = weave (via e x) (via f y)
  via_mulAssoc {A B K D E F} (x : S (A * D)) (y : S (B * E)) (z : S (K * F)) :
    rename (.mulAssoc ..) (via (.mulAssoc ..) (weave (weave x y) z)) = weave x (weave y z)
  via_mulComm {A B D E} (x : S (A * D)) (y : S (B * E)) :
    rename (.mulComm ..) (via (.mulComm ..) (weave x y)) = weave y x
  via_oneMul {A D} (x : S (A * D)) :
    rename (.oneMul D) (via (.oneMul A) (weave 0 x)) = x
  via_mulOne {A D} (x : S (A * D)) :
    rename (.mulOne D) (via (.mulOne A) (weave x 0)) = x
  via_sumMul {A B K D E} (h : Row.Same A B)
      (x : S (A * D)) (y : S (B * D)) (z : S (K * E)) :
    via (.sumMul h K) (weave (both h x y) z) = both (h.mul .rfl) (weave x z) (weave y z)
  via_mulSum {A B K D E} (h : Row.Same B K)
      (x : S (A * D)) (y : S (B * E)) (z : S (K * E)) :
    via (.mulSum A h) (weave x (both h y z)) =
      both ((Row.Same.refl A).mul h) (weave x y) (weave x z)
  via_shear {A D} (z : S ((Row.Same.refl A).sum * D)) :
    S.act (.sumMul ..) (via (.shear (.refl A) (aid _)) z) =
      S.act (.shear (.refl (A * D)) (aid _)) (S.act (.sumMul ..) z)

variable {S : LMS C} {A B D E F : Row C} (x : S A)

@[simp] theorem rename_pad (e : D.Iso E) : rename e (pad D x) = pad E x := by
  simp [rename, pad, S.act_mul]

@[simp] theorem via_pad (e : A.Iso B) (D : Row C) : via e (pad D x) = pad D (S.act e x) := by
  simp [via, pad, S.act_mul]

theorem both_pad (h : A.Same B) (D : Row C) (x : S A) (y : S B) :
    both h (pad D x) (pad D y) = pad D (S.sum h x y) := by
  unfold both pad
  rw [← S.act_sumMul, S.act_symm_act]

@[simp] theorem more_pad (D E : Row C) : more E (pad D x) = pad (D * E) x := by
  simp [more, pad, S.act_mulAssoc]

@[simp] theorem again_pad (D E : Row C) : again D (pad E x) = pad (D * E) x := by simp [again]

theorem pad_match (D E : Row C) : Match (pad D x) (pad E x) := by simp [Match]

@[simp] theorem pad_zero (A D : Row C) : pad D (0 : S A) = 0 := S.mul_zero_zero A D

@[simp] theorem more_zero (A D E : Row C) : more E (0 : S (A * D)) = 0 := by simp [more]

@[simp] theorem again_zero (A D E : Row C) : again D (0 : S (A * E)) = 0 := by simp [again, rename]

theorem match_zero (A D E : Row C) : Match (0 : S (A * D)) (0 : S (A * E)) := by simp [Match]

theorem rename_iso (A : Row C) (e : D.Iso E) : Isometry (rename e : S (A * D) → _) :=
  S.isometry_act _

theorem pad_iso (A D : Row C) : Isometry (pad D : S A → _) :=
  S.isometry_mul_left A _

theorem more_iso (A D E : Row C) : Isometry (more E : S (A * D) → _) :=
  (S.isometry_act _).comp (pad_iso _ _)

theorem again_iso (A D E : Row C) : Isometry (again D : S (A * E) → _) :=
  (rename_iso _ _).comp (more_iso _ _ _)

section

variable {x x' : S (A * D)} {y : S (A * E)} {z : S (A * F)}

theorem Match.unique (h : Match x y) (h' : Match x' y) : x = x' :=
  (more_iso A D E).injective (Eq.trans h (Eq.symm h'))

variable [Rules S]

@[symm] theorem Match.symm (h : Match x y) : Match y x := Rules.swap _ _ h

theorem Match.trans (h : Match x y) (k : Match y z) : Match x z := by
  rw [← Rules.more_match E]
  unfold Match at h
  rwa [h, again, Rules.rename_match, Rules.more_match]

theorem Match.via (h : Match x y) (e : A.Iso B) : Match (via e x) (via e y) := by
  unfold Match at *
  rw [Rules.more_via, Rules.again_via, h]

theorem Match.both (h : Match x y) {w : S (B * D)} {z : S (B * E)}
    (k : Match w z) (m : A.Same B) : Match (both m x w) (both m y z) := by
  unfold Match at *
  rw [Rules.more_both, Rules.again_both, h, k]

theorem Match.weave (h : Match x y) {K} {w : S (B * F)} {z : S (B * K)}
    (k : Match w z) : Match (weave x w) (weave y z) := by
  unfold Match at *
  rw [Rules.more_weave, Rules.again_weave, h, k]

end

end OAI.NumberTheory.Langlands.LMS.Frame
