module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Apiece
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cordage
public import OAI.NumberTheory.Langlands.Reservoir.River.IngotUp
import OAI.NumberTheory.Langlands.Reservoir.ReservoirFF

/-!
# Effective evaluation on WX
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Friendly

open _root_.CategoryTheory DG PIT Supply Emission Bench Reservoir

section

variable {A D B : Type} [Category.{0} A] [Category.{0} D] [Category.{0} B]
    (I : B ⥤ D) [I.Full] [I.Faithful] {L : A ⥤ B} {G : A ⥤ D}

private def recover (e : L ⋙ I ≅ G)
    {a : A} {d : D} {b : B} (r : G.obj a ≅ d) (i : I.obj b ≅ d) :
    L.obj a ≅ b := I.preimageIso (e.app _ ≪≫ r ≪≫ i.symm)

private lemma recovery (e : L ⋙ I ≅ G)
    {a a' : A} {d d' : D} {b b' : B}
    (f : a ⟶ a') {g : d ⟶ d'} {w : b ⟶ b'}
    (r : G.obj a ≅ d) (r' : G.obj a' ≅ d')
    (i : I.obj b ≅ d) (i' : I.obj b' ≅ d')
    (p : G.map f ≫ r'.hom = r.hom ≫ g)
    (q : I.map w ≫ i'.hom = i.hom ≫ g) :
    L.map f ≫ (recover I e r' i').hom =
      (recover I e r i).hom ≫ w := by
  apply I.map_injective
  rw [I.map_comp, I.map_comp]
  unfold recover
  simp only [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom]
  rw [← cancel_mono i'.hom]
  simp only [Category.assoc, q, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
  change (L ⋙ I).map f ≫ e.hom.app a' ≫ r'.hom = e.hom.app a ≫ r.hom ≫ g
  rw [← Category.assoc, e.hom.naturality, Category.assoc, p]

end

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
variable {R : River I} {x : CloudYears K S R.A} {U : UFrame I}
variable {W : Width} {F G : Face} {m : S.Records}
variable {h : Perch (x.years W) U F G m} {M : Type} {t : Trolley h M}
variable [GeneralizedBooleanAlgebra M]
variable {V : h.X.Obj → Prop} {n : Nick M h.X h.Y} {p : h.tX.Packet}

variable [Db.Law] [U.CI] [BUP.Law]

lemma extracts (f : t.Friendly n p) (i : h.Inlay V)
    (Γ : (h.X.full V).Obj ⥤ (Eff U R.P W).Obj)
    (g : h.X.Obj ⥤ (Reservoir.D U R.P W).Obj)
    (e : Γ ⋙ (cmp U R.P W).h ≅ (h.X.ι V).h ⋙ g)
    {l : h.cordage.Liner (R.eye U W)}
    (b : l.Bare)
    (r : Receipt (Stand.gen h.ex U F m) h.billX.roll
      (l.view.cat ⋙ R.rawEyeUp U W) g p)
    (hot : t.Wired p) :
    Nonempty (f.Apiece i Γ) := by
  have := (cmp_ff U R.P W).1
  have := (cmp_ff U R.P W).2
  obtain ⟨c,d⟩ := cord_evaluation f b (R.rawEyeUp U W) g r hot
  obtain ⟨y,q⟩ := R.eye_ingot U W
  refine ⟨⟨fun v hv =>
    recover _ e (a := i.seed v) (c v hv) (y (f.cord v hv)),?_⟩⟩
  intro v w hv hw u s hs
  refine recovery _ e s (c v hv) (c w hw) (y (f.cord v hv)) (y (f.cord w hw)) ?_
    (q (f.cord v hv) (f.cord w hw) (f.weft hv hw u))
  rw [Functor.comp_map, hs]
  exact d v w hv hw u

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Friendly
