module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Casting
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StitchLamp

/-!
# The cast isomorphism

The trial caster has the normalization auxiliary removed. Sewing
gives a comparison of wires from the caster under right spectator
to the full context, naturally, as well as of cuts.

At a lamp with a power, get a literal comparison under an exact
additive functor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

namespace Cable

variable {C : Ac.{0}} {X : Unit → C} {x : C}

/-- With one strand. -/
def only (a : Cable X x) : IsoA (X ()) x where
  hom := a.incl ()
  inv := a.proj ()
  hom_inv := a.diag ()
  inv_hom := by simpa using a.total

theorem cut_only [Abel C] (a : Cable X x) (U) :
    a.cut U = (a.incl ()).push (U ()) :=
  le_antisymm (a.cut_le.mpr (by rintro ⟨⟩; exact le_rfl)) (a.incl_push _ ())

end Cable

variable {I D : Type} {M : Machine I} [AddCommGroup D]

namespace TestCase

variable (t : TestCase M D)

/-- Payload with caster prefix. -/
@[instance_reducible]
def short (p : Batch M.N) := (t.caster.sheet M).box.mul p

/-- Payload with context prefix. -/
@[instance_reducible]
def long (p : Batch M.N) := t.ctx.sheet.box.mul p

omit [AddCommGroup D] in
/-- Fresh stamp year. -/
def Fresh (i) := Disjoint (t.stamp.text i) (t.pre.text i)

variable {i : I}

/-- Singleton prefix dial. -/
def finDial (d : t.Fresh i) : Dial M i (t.ctx.sheet.box i)
    (fun _ : Unit => t.caster.text i) (fun _ => t.stamp.aux i) where
  idx := (Equiv.punitProd _).symm
  pos _ := ⟨deg_union d,(tRUnit _).symm⟩

/-- Spectator comparison. -/
def wrap (d : t.Fresh i) (p) :
    IsoA (M.wire i (t.short p i) ⊗ₒ t.stamp.aux i) (M.wire i (t.long p i)) :=
  ((t.finDial d).stitch (p i)).only

theorem wrap_fire (d : t.Fresh i) {p q} (f : MX M p q) (a : M.Mask i) :
    (M.bench i).F.map (t.wrap d p).hom ≫ₐ
      (f.wl t.ctx.sheet.box).fire i a =
    (M.bench i).A.wr ((f.wl (t.caster.sheet M).box).fire i a) (t.stamp.aux i) ≫ₐ
      (M.bench i).F.map (t.wrap d q).hom :=
  (t.finDial d).stitch_natural _ ()

/-- Reuse receipts through caster-stamp comparison. -/
def dress {p} : Receipts M (t.short p) ≃ Receipts M (t.long p) where
  toFun r i k := r i ((),k.2)
  invFun r i k := r i (((),()),k.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem dress_valid {p} {s : Station I} (h : ∀ᶠ i in s.U.f, t.Fresh i)
    (r : Receipts M (t.short p)) :
    Receipts.Valid s.U (t.dress r) ↔ Receipts.Valid s.U r := by
  unfold Receipts.Valid
  constructor
  · intro e; filter_upwards [h,e] with i d e
    intro k
    change (r i ((),k.2)).Valid (word _)
    have eq := (t.finDial d).rowSlip_word (p i) () k
    exact eq.symm ▸ e (((),()),k.2)
  · intro e; filter_upwards [h,e] with i d e
    intro k
    change (r i ((),k.2)).Valid (word _)
    have eq := (t.finDial d).rowSlip_word (p i) () ((),k.2)
    exact eq ▸ e ((),k.2)

theorem dress_claim {l : Lamps M} {p} (d : t.Fresh i)
    (g : (l i).Bright) (P : Plate l) (r : Receipts M (t.short p)) :
    P.claim (t.dress r) i =
      ((l i).eval.map (t.wrap d p).hom).push ((l i).wr (P.claim r i) (t.stamp.aux i)) := by
  have e := (t.finDial d).stitch_cut P (p i) (t.dress r i) g
  rw [Cable.cut_only] at e
  exact e.symm

variable (d : t.Fresh i) (v : Viewer M) (w : (v.lamp i).eye.Power)

/-- Stamp comparison under a spectator functor. -/
def unwind (p) :
    IsoA ((w.T.right (t.stamp.aux i)) (v.obj (t.short p) i)) (v.obj (t.long p) i) :=
  (w.move _ _).trans ((v.lamp i).eval.iso (t.wrap d p))

theorem unwind_map {p q} (f : MX M p q) :
    (t.unwind d v w p).hom ≫ₐ v.map (f.wl t.ctx.sheet.box) i =
      (w.T.right (t.stamp.aux i)).map (v.map (f.wl (t.caster.sheet M).box) i) ≫ₐ
        (t.unwind d v w q).hom := by
  dsimp only [unwind,IsoA.trans]
  have h := congrArg (v.lamp i).eye.map (t.wrap_fire d f (v.mask i))
  rw [Bench.Eye.map_seq,Bench.Eye.map_seq,Bench.Eye.map_wr] at h
  rw [Mor.seq_assoc]
  conv => rhs; rw [← Mor.seq_assoc]
  erw [w.wr_eq]
  rw [Mor.seq_assoc]
  exact congrArg ((w.move _ _).hom ≫ₐ ·) h

theorem unwind_claim (g : (v.lamp i).Bright) (P : Plate v.lamp) {p}
    (r : Receipts M (t.short p)) :
    (t.unwind d v w p).hom.push ((w.T.right (t.stamp.aux i)).sub (P.claim r i)) =
      P.claim (t.dress r) i := by
  dsimp only [unwind,IsoA.trans]
  rw [Mor.seq_push, dress_claim _ d g, ← g.cyl_eq w]
  rfl

end TestCase

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
