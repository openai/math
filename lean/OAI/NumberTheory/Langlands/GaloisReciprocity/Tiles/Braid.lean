module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Texture
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Coarse

/-!
# Active tier coordinates

`stack` combines a flag on the active tier plus rear, with two temperatures
on the other tier and bonus. Product identities keep most of the frame
calculation on the one active tier.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Lab

variable {S : Static}

lemma pairing_run (R : Rack) {A B : Alphabet} (p : Port A B) (x y : R.Flag A) :
    pairing (R.run p x) (R.run p y) = pairing x y := by
  unfold pairing; rw [← R.run_zero p, Rack.dist_run, Rack.dist_run, Rack.dist_run]

/-- Low/high argument. -/
def sel {α : Type*} (s : Side) (x y : α) : α :=
  match s with
  | .low => x
  | .high => y

namespace Drum

variable {A : Alphabet} (D : Drum A)

abbrev tail (s : Side) := (D.tier s.flip).prod D.bonus

abbrev bank (s : Side) (R : Alphabet) := (D.tier s).prod R

def pivot : (s : Side) → Port ((D.tier s).prod (D.tail s)) A
  | .low => (Gate.assoc D.coarse D.fine D.bonus).symm.port.trans D.mount
  | .high =>
    ((Gate.assoc D.fine D.coarse D.bonus).symm.port.trans
      ((Gate.swap D.fine D.coarse).port.prod (.refl D.bonus))).trans D.mount

variable (s : Side)

def turn (R : Alphabet) : Port ((D.bank s R).prod (D.tail s)) (A.prod R) :=
  let l := D.tier s
  let n := D.tail s
  let p := ((Gate.assoc l R n).port.trans
    ((Port.refl l).prod (Gate.swap R n).port)).trans (Gate.assoc l n R).symm.port
  p.trans ((D.pivot s).prod (.refl R))

variable (C : Climate S) {R : Alphabet}

def stack (x : S.Flag (D.bank s R)) (u v : ℝ) : S.Flag (A.prod R) :=
  S.run (D.turn s R) (x ⋈ₛ C.thermal _ u ⋈ₛ C.thermal _ v)

/-- Combine when all factors are separate. -/
def pairCore : (s : Side) → S.Flag (D.tier s) → S.Flag (D.tier s.flip) → S.Flag D.core
  | .low, x, y => x ⋈ₛ y
  | .high, x, y => y ⋈ₛ x

lemma run_pivot (x : S.Flag (D.tier s)) (y : S.Flag (D.tier s.flip)) (z : S.Flag D.bonus) :
    S.run (D.pivot s) (x ⋈ₛ y ⋈ₛ z) = S.run D.mount (D.pairCore s x y ⋈ₛ z) := by
  cases s with
  | low =>
    erw [pivot, Rack.run_trans, weave_assoc']
    rfl
  | high =>
    erw [pivot, Rack.run_trans, Rack.run_trans, weave_assoc', run_weave, weave_swap, Rack.run_refl]
    rfl

lemma stack_split (x : S.Flag (D.tier s)) (z : S.Flag R) (u v : ℝ) :
    D.stack s C (x ⋈ₛ z) u v =
      S.run D.mount (D.pairCore s x (C.thermal _ u) ⋈ₛ C.thermal D.bonus v) ⋈ₛ z := by
  simp only [stack, turn, Rack.run_trans]
  rw [weave_assoc, run_weave, Rack.run_refl, weave_swap, weave_assoc', run_weave, Rack.run_refl,
      run_pivot]

lemma dist_stack (x x' : S.Flag (D.bank s R)) (u v : ℝ) :
    dist (D.stack s C x u v) (D.stack s C x' u v) = dist x x' := by
  rw [stack, stack, Rack.dist_run, dist_weave]

variable {C} (h : C.Valid)
include h

lemma stack_add (x x' : S.Flag (D.bank s R)) (u u' v v' : ℝ) :
    D.stack s C x u v + D.stack s C x' u' v' =
      D.stack s C (x + x') (u + u') (v + v') := by
  unfold stack; rw [← Rack.run_add, weave_add, weave_add, h.thermal_add, h.thermal_add]

lemma stack_zero :
    D.stack s C (0 : S.Flag (D.bank s R)) 0 0 = 0 := by
  unfold stack; rw [h.thermal_zero, h.thermal_zero, weave_zero_zero, weave_zero_zero, Rack.run_zero]

lemma stack_scale (x : S.Flag (D.bank s R)) (u v : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (D.stack s C x u v).scale c = D.stack s C (x.scale c) (c*u) (c*v) := by
  unfold stack
  rw [← Rack.run_scale, weave_scale, weave_scale, thermal_scale h _ hc, thermal_scale h _ hc]

lemma placed_stack {x : S.Flag (D.bank s R)} (hx : Placed C x) (u v : ℝ) :
    Placed C (D.stack s C x u v) :=
  .run h _ (.weave h hx (.weave h (placed_thermal ..) (placed_thermal ..)))

lemma pairing_sub_stack {x x' y : S.Flag (D.bank s R)}
    (hx : Placed C x) (hx' : Placed C x') (hy : Placed C y) (u v u' v' : ℝ) :
    pairing (D.stack s C y u' v') (D.stack s C x u v) -
      pairing (D.stack s C y u' v') (D.stack s C x' u v) =
      pairing y x - pairing y x' := by
  have hh (a b) : Placed C (C.thermal (D.tier s.flip) a ⋈ₛ C.thermal D.bonus b) :=
    .weave h (placed_thermal ..) (placed_thermal ..)
  unfold stack; rw [pairing_run, pairing_run, pairing_weave h hy (hh ..) hx (hh ..),
    pairing_weave h hy (hh ..) hx' (hh ..), add_sub_add_right_eq_sub]

lemma pairing_stack {x : S.Flag (D.bank s R)} (hx : Placed C x) (u v : ℝ) :
    pairing (D.stack s C x u v) (D.stack s C x u v) =
      pairing x x + (u*u * Real.log (Nat.card (D.tier s.flip)) +
        v*v * Real.log (Nat.card D.bonus)) := by
  have p := placed_thermal (C := C)
  have hh := Placed.weave h (p (D.tier s.flip) u) (p D.bonus v)
  unfold stack; rw [pairing_run, pairing_weave h hx hh hx hh,
    pairing_weave h (p ..) (p ..) (p ..) (p ..),
    ← Climate.tag_refl, h.pairing_tag, ← Climate.tag_refl, h.pairing_tag]


lemma stack_only {X : Alphabet} (p : Port X (D.bank s R)) (u : ℝ) :
    D.stack s C (C.tag p u) 0 0 =
      C.tag ((p.trans (.left _ _)).trans (D.turn s R)) u := by
  rw [stack, h.thermal_zero, h.thermal_zero, weave_zero_zero, weave_zero,
    Climate.tag_trans, Climate.tag_trans]

end Drum
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
