module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Voice
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.Shank

/-! # A swap at a carriage seat -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge
open DG Filter
open scoped Ac

variable {I D : Type} [AddCommGroup D] {M : Machine I}
    {C : Ac.{0}} {H : Hedge M} (o : H.Open) {p : D → Prop}
    {v : (H.grove.seeds p).Trace C}

structure Swap (H : Hedge M) (a b : H.thread) where
  atYear (i) : IsoA ((M.bench i).F (a.1 i)) ((M.bench i).F (b.1 i))
  here : ∀ᶠ i in H.st.U.f, (M.bench i).s.Supports (H.region i) (atYear i).hom

namespace Swap

variable {a b : H.thread} (s : H.Swap a b)

def symm : H.Swap b a :=
  ⟨fun i => (s.atYear i).symm,s.here.mono fun _ h => h.inv⟩

def edge (x) : (H.grove.seeds p).edge ((o.carriage p).sit x a) ((o.carriage p).sit x b) :=
  o.static p (H.attach x.1 a) (H.attach x.1 b) rfl
    (fun i => (M.bench i).A.wl (x.1.val.aux i) (s.atYear i).hom)
    (s.here.mono fun _ h => h.wl _) x.2

variable (w : H.Voice v)

include w

lemma undo (x) : v.say (s.edge o x) ≫ₐ v.say (s.symm.edge o x) = aid _ := by
  apply w (.seq (.edge _) (.edge _)) (.id _)
  apply Eventually.of_forall
  intro i
  let X := ((o.carriage p).sit x a).1.val.atom i
  let Y := ((o.carriage p).sit x b).1.val.atom i
  let z := x.1.val.aux i
  let A := (M.bench i).A
  change Ent.seq (x := X) (y := Y) (z := X)
    (Ent.ofEq _ _ rfl (A.wl z (s.atYear i).hom))
    (Ent.ofEq _ _ rfl (A.wl z (s.atYear i).inv)) = _
  erw [Ent.ofEq_seq,← A.wl_seq,IsoA.hom_inv,A.wl_aid]
  rfl

def turn (x) :
    IsoA (v.obj ((o.carriage p).sit x a)) (v.obj ((o.carriage p).sit x b)) :=
  ⟨_,_,s.undo o w x,s.symm.undo o w x⟩

lemma natural {x y} (e : (H.grove.seeds p).edge x y)
    (h : ∀ᶠ i in H.st.U.f, (M.bench i).A.Commute
      ((H.grove.shoot p e).val i).arr
      (Car.pure (M.R i) (M.bench i).A (s.atYear i).hom).arr) :
    v.say ((o.carriage p).edge e a) ≫ₐ (s.turn o w y).hom =
      (s.turn o w x).hom ≫ₐ v.say ((o.carriage p).edge e b) := by
  apply w (.seq (.edge _) (.edge (s.edge o y))) (.seq (.edge (s.edge o x)) (.edge _))
  apply h.mono
  intro i u
  cases e with
  | vertical v r =>
    exact (Ent.id_seq _).trans (Ent.seq_id _).symm
  | @horizontal x y k d =>
    let atom (z : H.grove.V) a := (H.attach z a).val.atom i
    let f := k.shoot.val i
    let wr c : Ent (M.R i) _ (atom x c) (atom y c) := f.whiskR (c.1 i)
    let wl z : Ent _ _ (atom z a) (atom z b) :=
      Ent.ofEq (M.R i) (M.bench i).A rfl
        ((M.bench i).A.wl (z.val.aux i) (s.atYear i).hom)
    change Ent.seq (wr a) (wl y) = Ent.seq (wl x) (wr b)
    unfold Ent.seq wr wl Ent.ofEq
    erw [Car.thenTo_regrade, Car.regrade_thenTo,
      ← Car.whiskL_pure, ← Car.whiskL_pure]
    exact Car.interchange _ _ _ _ u

end Swap
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge
