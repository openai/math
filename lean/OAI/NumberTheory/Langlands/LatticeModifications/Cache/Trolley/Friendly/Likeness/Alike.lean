module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Likeness
public import OAI.NumberTheory.Langlands.Fractions.DGFractions
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Turn.Cellar

/-!
# Identification from a Likeness

Use *one* hot box as the test box. No overlap/continuation needed:
if a pin at a certain seed is needed in the downstream vertical estimate,
choose the test box to contain that seed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Friendly.Likeness

open _root_.CategoryTheory DG PIT Shuttle Supply Emission ArithmeticShtukas.Turn

private lemma conjugate {A : Type} [Category.{0} A]
    {a b c a' b' c' : A} {α : a ⟶ a'} {β : b ⟶ b'} {γ : c ⟶ c'}
    {f : a ⟶ b} {f' : a' ⟶ b'}
    {g : c ≅ b} {g' : c' ≅ b'}
    (h : α ≫ f' = f ≫ β)
    (k : γ ≫ g'.hom = g.hom ≫ β) :
    α ≫ f' ≫ g'.inv = (f ≫ g.inv) ≫ γ := by
  rw [← Category.assoc, h, ← cancel_mono g'.hom]
  simp [k]

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    {V : h.X.Obj → Prop} {i : h.Inlay V}
    {t : Trolley h M} {n : Nick M h.X h.Y} {p : h.tX.Packet}
    {L : (h.X.full V).Obj ⥤ h.Y.Obj}
    {f : t.Friendly n p} (l : f.Likeness i L)

private def rung v (hv : t.HotX v p) :
    L.obj (i.seed v) ≅ n.src.h.obj (h.Xgen v) :=
  l.pin v hv ≪≫ (f.lease v hv).iso.symm

private lemma rung_edge {v w} (hv : t.HotX v p) (hw : t.HotX w p)
    (e : h.Edge v w) (g : i.seed v ⟶ i.seed w)
    (r : (h.X.ι V).h.map g = h.Xmove e) :
    L.map g ≫ (l.rung w hw).hom =
      (l.rung v hv).hom ≫ n.src.h.map ((h.X.ι V).h.map g) := by
  erw [r]
  obtain ⟨a,s,k⟩ := f.move hv hw e
  exact conjugate (g := (f.lease v hv).iso) (g' := (f.lease w hw).iso)
    (l.edge hv hw e g a r s) k

private lemma rung_hit (u : L ≅ (h.X.ι V).h ⋙ n.src.h) v (hv : t.HotX v p)
    (e : u.hom.app (i.seed v) = (l.rung v hv).hom) :
    l.Hits u v hv := by
  unfold Hits
  rw [e]
  exact (Category.assoc (l.pin v hv).hom (f.lease v hv).iso.inv _).trans
    (by rw [Iso.inv_hom_id, Category.comp_id])

theorem alike [RoofLaw] [Stable (h.X.full V)] {s} {P : Price (h.X.full V).triCat}
    {Q : Price h.Y.triCat} {z}
    (ticket : h.ex.Gift U F m s)
    (hz : z ∈ F.cone.tube)
    (stable : h.X.triCat.Stable V)
    (d : (h.vX.P.price z).DirectComplete)
    (display : P.Display (h.vX.P.price z) (h.X.ι V).h)
    (q : Q.DirectComplete)
    (a : P.MapBounded Q L)
    (g : (h.vX.P.price z).MapBounded Q n.src.h)
    (e : ∃ J : Enh (h.X.full V) h.Y, J.h = L)
    (neg : ∀ v w hv hw, h.Y.NoNeg (f.y v hv) (f.y w hw))
    (B : Crate F) (inside : ∀ v, B.inside v.grain.width → t.HotX v p) :
    ∃ u, ∀ v b, l.Hits u v (inside v b) := by
  have mem : ∀ c, V ((Stand.posGen h.ex U F m).obj c) :=
    fun c => i ⟨_,c.2⟩
  obtain ⟨u,k⟩ := Cellar.throat
    (ticket.face _ rfl hz (by rw [Face.route_self]; exact .self hz))
    ticket.read ticket.hinged stable mem d display q
    a (display.mapBounded.trans g)
    e ⟨n.src.comp (h.X.ι V).enh, by rw [DGCat.Obj.comp_h, Strict.enh_h]⟩
    (fun v => t.HotX v p)
    (fun v w hv hw => (neg v w hv hw).of_iso
      (f.lease v hv).iso.symm (f.lease w hw).iso.symm)
    l.rung (fun _ _ => l.rung_edge) B inside
  exact ⟨u, fun _ b => l.rung_hit u _ _ (k _ b)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Friendly.Likeness
