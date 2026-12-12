module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Ambient
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Metric

/-!
# Isometries on Ground

Adapted from Schanuel.Presentation.MatrixAction. Here we need more general
isomorphisms and both places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Twist
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open Filter Topology

variable {ι : Type}

section
variable {m : ValuedScale ι} {X Y : Safe m}

@[simp] lemma seq_inv (g : Twist X Y) : g.seq g.inv = ident X := ext (funext g.backward)
@[simp] lemma inv_seq (g : Twist X Y) : g.inv.seq g = ident Y := ext (funext g.forward)

end

variable [Hot] (C : PriceSystem ι) {X Y Z : Safe C.mood}

@[simp] lemma move_ident (x : Ground C X) : (ident X).move C x = x := by
  rw [move, AmbientLattice.rescale_self]
  exact x.push_one

lemma move_seq (g : Twist X Y) (h : Twist Y Z) (x : Ground C X) :
    (g.seq h).move C x = h.move C (g.move C x) := by
  unfold move
  rw [AmbientLattice.rescale_push, AmbientLattice.rescale_rescale, AmbientLattice.push_push]

@[simp] lemma move_shift (g : Twist X Y) (x : Ground C X) (r : ℝ) :
    g.move C (shift x r) = shift (g.move C x) r := by
  unfold move
  rw [AmbientLattice.rescale_shift, AmbientLattice.push_shift]

@[simp] lemma move_inv_move (g : Twist X Y) (x : Ground C X) :
    g.inv.move C (g.move C x) = x := by
  rw [← move_seq, seq_inv, move_ident]

@[simp] lemma move_move_inv (g : Twist X Y) (x : Ground C Y) :
    g.move C (g.inv.move C x) = x := by
  rw [← move_seq, inv_seq, move_ident]

private lemma gap_move_le (g : Twist X Y) (x y : Ground C X) :
    gap (g.move C x) (g.move C y) ≤ gap x y := by
  unfold move
  refine (AmbientLattice.gap_push ..).trans ?_
  suffices ∀ (d e : Bulk ι) (f : C.Fits d e), d = e → ∀ x y : AmbientLattice C d (onFrame X),
      gap (x.rescale f) (y.rescale f) ≤ gap x y from this _ _ _ g.bulk_eq x y
  rintro _ _ _ rfl _ _
  simp

@[simp] lemma gap_move (g : Twist X Y) (x y : Ground C X) :
    gap (g.move C x) (g.move C y) = gap x y := by
  refine (gap_move_le ..).antisymm ?_
  simpa only [move_inv_move] using gap_move_le C g.inv (g.move C x) (g.move C y)

@[simp] lemma call_move (g : Twist X Y) (x y : Ground C X) (r : ℝ) :
    call (g.move C x) (g.move C y) r = call x y r := by
  rw [call, ← move_shift, gap_move, call]

lemma vol_sub_move (g : Twist X Y) (x y : Ground C X) :
    vol (g.move C x) - vol (g.move C y) = vol x - vol y := by
  rw [← gap_sub_gap, gap_move, gap_move, gap_sub_gap]

@[simp] lemma move_le_move (g : Twist X Y) (x y : Ground C X) :
    g.move C x ≤ g.move C y ↔ x ≤ y := by
  rw [← gap_eq_zero, ← gap_eq_zero, gap_move]

def iso (g : Twist X Y) : Ground C X ≃o Ground C Y where
  toFun := g.move C
  invFun := g.inv.move C
  left_inv := move_inv_move C g
  right_inv := move_move_inv C g
  map_rel_iff' := move_le_move ..

@[simp] lemma move_sup (g : Twist X Y) (x y : Ground C X) :
    g.move C (x ⊔ y) = g.move C x ⊔ g.move C y := (g.iso C).map_sup x y

@[simp] lemma move_inf (g : Twist X Y) (x y : Ground C X) :
    g.move C (x ⊓ y) = g.move C x ⊓ g.move C y := (g.iso C).map_inf x y

@[simp] lemma thin_move (g : Twist X Y) (x y : Ground C X) :
    Thin (g.move C x) (g.move C y) ↔ Thin x y := by simp only [Thin, call_move]

@[simp] lemma same_move (g : Twist X Y) (x y : Ground C X) :
    Same (g.move C x) (g.move C y) ↔ Same x y := by simp only [Same, thin_move]

lemma active_ident (X : Safe C.mood) : (ident X).Active C := by simp [Active, Same.refl]

variable {C}

lemma Active.seq {g : Twist X Y} {h : Twist Y Z} (hg : g.Active C) (hh : h.Active C) :
    (g.seq h).Active C := by
  rw [Active, move_seq]
  exact Same.trans hh ((same_move ..).mpr hg)

lemma Active.inv {g : Twist X Y} (hg : g.Active C) : g.inv.Active C := by
  rw [Active, ← same_move C g, move_move_inv]
  exact Same.symm hg

lemma Active.apply {g : Twist X Y} (hg : g.Active C) {x : Ground C X}
    (h : Same (zeroPt C X) x) : Same (zeroPt C Y) (g.move C x) :=
  Same.trans hg ((same_move ..).mpr h)

variable (C)

def enter (g : Twist X Y) (hg : g.Active C) (x : Room C X) : Room C Y :=
  ⟨g.move C x.val, hg.apply x.same⟩

@[simp] lemma val_enter (g : Twist X Y) (hg : g.Active C) (x : Room C X) :
    (g.enter C hg x).val = g.move C x.val := rfl

lemma call_enter (g : Twist X Y) (hg : g.Active C) (x y : Room C X) :
    call (g.enter C hg x) (g.enter C hg y) = call x y := by
  funext r
  rw [← liftH_inj (H := OAI.Analysis.RealGerm C.ultra), Component.liftH_call,
    Component.liftH_call, val_enter, val_enter, call_move]

lemma isometry_enter (g : Twist X Y) (hg : g.Active C) : Isometry (g.enter C hg) :=
  Isometry.of_dist_eq fun _ _ =>
    OAI.NumberTheory.Transcendence.Schanuel.GHZ.dist_eq_of_call (call_enter ..) (call_enter ..)

@[fun_prop] lemma continuous_enter (g : Twist X Y) (hg : g.Active C) :
    Continuous (g.enter C hg) := (g.isometry_enter C hg).continuous

end OAI.NumberTheory.Transcendence.PeriodBounds.Twist
