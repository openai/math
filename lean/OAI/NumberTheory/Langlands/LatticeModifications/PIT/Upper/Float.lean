module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Audit
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Tide
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Raise

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
Ride the wave to transport a failure of acyclicity.
-/

open Program cpx

section See

variable {C J : Type} [SmallCategory C] [SmallCategory J]
  {t : Stamp M} {h : Heading D ι} {r : Reader M D}
  (w : Permit e h t r) (x : Moor e t) (X : J ⥤ (C ⥤ e.Packet))
  (d : ∀ j i, x.dom h ((X.obj j).obj i))

@[instance_reducible]
def lift₂ : J ⥤ (C ⥤ FullDom (x.dom h)) where
  obj j := FullDom.lift _ (d j)
  map f := {
    app := (X.map f).app
    naturality := fun _ _ g => (X.map f).naturality g }
  map_id j := by ext i; exact NatTrans.congr_app (X.map_id j) i
  map_comp f g := by ext i; exact NatTrans.congr_app (X.map_comp f g) i

@[instance_reducible]
def see₂ : J ⥤ (C ⥤ r.heart.C) :=
  lift₂ x X d ⋙ (Functor.whiskeringRight ..).obj (w.eval x)

instance [Preadditive C] [∀ j, (X.obj j).Additive] (j) : ((see₂ w x X d).obj j).Additive :=
  inferInstanceAs (w.see x _ (d j)).Additive

end See


namespace Audit

variable {c : Course e} {t : Stamp M} {h : Heading D ι} {r : Reader M D}
  {C : Type} [SmallCategory C] {F : C ⥤ e.Packet} {l : Launch M D}
  (a : Audit c h t r) (x : Moor e t)
  (d : ∀ i, x.dom h (F.obj i))
  (u : Tide l F) (k : c.invites l)
  (g : ∀ v, x.has (u.L.obj v))
  (live : ∀ i v, h.Live (x.tag (F.obj i) + l.bump v))

include d g live

lemma wave_dom (v i) : x.dom h ((u.wave.obj v).obj i) := by
  refine ⟨x.has_pair (g v) (u.comp v i) (d i).1,?_⟩
  change h.Live (x.sheet.tag + (l.bump v + _))
  rw [add_comm (l.bump v), ← add_assoc]
  exact live i v

include k in
lemma wave_clear (i) :
    Acyclic (tot (a.toPermit.see x (u.band i) (fun v => wave_dom x d u g live v i))) := by
  have b (v) : x.dom h (pair (sym (u.comp v i))) :=
    ⟨x.has_pair (d i).1 _ (g v),
      show h.Live (x.sheet.tag + (_ + _)) by rw [← add_assoc]; exact live i v⟩
  exact Test.Reading.acyclic_tot_iso (a.toPermit.seeIso x (G := u.band i)
    (F := acted u.L (fun v => sym (u.comp v i))) b (fun v => wave_dom x d u g live v i) (u.band_iso i).symm)
    ((a.launch u.lic k).acted (fun v => sym (u.comp v i)) x b)

variable [MoritaLaw] [Preadditive C] [Linear ℚ C] [F.Additive]


include k

lemma float (Y : (cpx C).Obj) (z : (a.page x).Bad ((map F).obj Y)) :
    ∃ v ≠ ⊥, (a.page (x.add (g v))).Bad ((map F).obj Y) := by
  let p := wave_dom x d u g live
  let W := see₂ a.toPermit x u.wave p
  have m : (a.page x).Matches F (W.obj ⊥) :=
    ⟨d,⟨a.toPermit.seeIso x d (p ⊥) u.base.some.symm⟩⟩
  obtain ⟨v,b,h⟩ := z.raise Y W (fun i => wave_clear a x d u k g live (Y.cell i)) m
  have dv (i) := x.dom_add (g v) (u.comp v i) (d i).1 (p v i)
  exact ⟨v,b,h _ ⟨dv,a.toPermit.tie x (g v) F (u.comp v) dv (p v)⟩⟩

end Audit

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
