module
import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Biscuit

/-!
Agreement protocol for two Oxygen packs. Used to assess the second pack
at **any** static y via the first.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak PIT Supply Lab Wall
variable {r : Roster} {S : Shape r}
    {I : Type} {B : Machine I} {x y : Pod S B}
    {w : Kiosk B}

open _root_.CategoryTheory DG Shuttle

namespace Deck

variable (d : Deck x)
abbrev shape := Probe.shape ℚ d.d
abbrev curtain := (Probe.spec ℚ d.d).curtain
abbrev point := d.curtain.vertex

def Lift (F : Diag d.shape x.test.T) :=
  (d.curtain.view x.test.T).obj F = d.f ⋙ x.test.gen

end Deck

namespace Kiosk

variable (w) (c : ℚ) (d : Deck x) (e : Deck y)

abbrev pan := Rack.mk (w.rack x y c .Y d).x (w.rack x y c .X e).x

/-- Projection of positive lanes on both pencils to the rack with Y active. -/
@[instance_reducible]
def cup : (w.pan c d e).trip ⥤ (w.rack x y c .Y d).trip :=
  Trip.map _ _ _ _ (𝟭 _) (𝟭 _) e.f (fun _ _ => id) (fun _ _ => id)

/-- Other projection (X active). -/
@[instance_reducible]
def saucer : (w.pan c d e).trip ⥤ (w.rack x y c .X e).trip :=
  Trip.swap _ _ ⋙ Trip.map _ _ _ _ (𝟭 _) (𝟭 _) d.f (fun _ _ => id) (fun _ _ => id)

variable {w c d e}
    {H : Heart} {K : Type} {A : Mint H} {b : Bourse x y H K}

def Both (s : w.Source A b.base c .Y d) (t : w.Source A b.base c .X e) :=
  ∀ (i j : (w.pan c d e).trip) (f : i ⟶ j), ∃ m,
    s.chosen _ _ ((w.cup c d e).map f) m ∧ t.chosen _ _ ((w.saucer c d e).map f) m

/-- Cut the Y-active pack at any vertex of the Y test, leaving an
enhanced operation in seeds with values in X pencil diagrams. -/
def steeps (D : DGCat.{0}) (u : (w.rack x y c .Y d).Pack D)
    (z : y.test.T.Obj) : Enh (cpx w.Seed) (d.shape ⤇ D) :=
  ((vert D z).post d.shape).enh.comp u

section Joint

variable {D : DGCat.{0}}

abbrev long (G : Diag e.shape y.test.T) (u : (w.rack x y c .Y d).Pack D) :
    (w.pan c d e).Pack D :=
  ((G.pre D).post d.shape).enh.comp u

abbrev short (F : Diag d.shape x.test.T) (v : (w.rack x y c .X e).Pack D) :
    (w.pan c d e).swap.Pack D :=
  ((F.pre D).post e.shape).enh.comp v

lemma lifted {F : Diag d.shape x.test.T} (f : d.Lift F) (D : DGCat.{0}) :
    (F.pre D).h ⋙ d.curtain.view D =
      x.test.curtain.view D ⋙ (Functor.whiskeringLeft _ _ _).obj d.f := by
  rw [Curtain.view_pre, f, Test.curtain_view]
  rfl

lemma long_glance {G : Diag e.shape y.test.T} (g : e.Lift G)
    (u : (w.rack x y c .Y d).Pack D) :
    ((w.pan c d e).glance D).obj (long G u) =
    w.cup c d e ⋙ ((w.rack x y c .Y d).glance D).obj u :=
  glance_inner (w.pan c d e).x (w.pan c d e).y (w.rack x y c .Y d).y (G.pre D)
    e.f (fun _ _ => id) (lifted g D) u


private lemma short_glance {F : Diag d.shape x.test.T} (f : d.Lift F)
    (v : (w.rack x y c .X e).Pack D) :
    ((w.pan c d e).glance D).obj ((w.pan c d e).twirl (short F v)) =
    w.saucer c d e ⋙ ((w.rack x y c .X e).glance D).obj v := by
  rw [Rack.glance_twirl, saucer,Functor.assoc]
  exact congrArg (Trip.swap _ _ ⋙ ·)
    (glance_inner (w.pan c d e).y (w.pan c d e).x (w.rack x y c .X e).y (F.pre D)
      d.f (fun _ _ => id) (lifted f D) v)


private lemma twice {A B C : DGCat.{0}} {K : DG.Shape}
    (F : Strict B C) (G : Strict A B) (X : Diag K A) :
    F.enh.comp (G.enh.comp X) = (F.comp G).enh.comp X := by
  rw [Strict.comp_enh, DGCat.Obj.comp_assoc]

private lemma sip {X Y : DGCat.{0}} {Z K L : DG.Shape}
    (F : Diag K X) (G : Diag L Y)
    (u : Diag Z (K ⤇ Y ⇉ D)) (v : Diag Z (L ⤇ X ⇉ D))
    (k : ((G.pre D).post K).enh.comp u ≅
      (swapDiag _ _ _).enh.comp (((F.pre D).post L).enh.comp v)) (a) :
    Nonempty (((vert D (G.ob a)).post K).enh.comp u ≅
      (F.pre D).enh.comp ((vert _ a).enh.comp v)) := by
  let P := (vert D a).post K
  have i : Nonempty (P.enh.comp (((G.pre D).post K).enh.comp u) ≅
      P.enh.comp ((swapDiag _ _ _).enh.comp (((F.pre D).post L).enh.comp v))) := by
    rw [Strict.enh_comp P,Strict.enh_comp P]
    exact ⟨(P.post _).h.mapIso k⟩
  unfold P at i
  rw [twice, twice, post_vert_swap, twice, Strict.vert_post,
    ← Strict.comp_post, DGCat.Obj.pre, DG.Shape.Hom.vert_pull] at i
  rw [twice]
  exact i

end Joint

private lemma sip_ok {C : Type} [SmallCategory C] (X Y : C ⥤ A.metal.C.Obj) (Z : C → H.C)
    (l : ∀ i, X.obj i ≅ A.up.obj (Z i)) (r : ∀ i, Y.obj i ≅ A.up.obj (Z i))
    (g : ∀ i j (f : i ⟶ j), ∃ u : Z i ⟶ Z j,
      X.map f ≫ (l j).hom = (l i).hom ≫ A.up.map u ∧
      Y.map f ≫ (r j).hom = (r i).hom ≫ A.up.map u) :
    Quiet X Y ∧ Nonempty (X ≅ Y) := by
  refine ⟨fun i j => (Metal.ok.noNeg (A.lift _).2 (A.lift _).2).of_iso
    (l i).symm (r j).symm, ⟨NatIso.ofComponents (fun i => l i ≪≫ (r i).symm) ?_⟩⟩
  intro i j f
  obtain ⟨_,a,b⟩ := g i j f
  rw [Iso.trans_hom,Iso.trans_hom,Iso.symm_hom,Iso.symm_hom,
    ← cancel_mono (r j).hom, Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    a,Category.assoc, b, Category.assoc,Iso.inv_hom_id_assoc]


theorem Both.sip [MoritaLaw]
    (l : (w.rack x y c .Y d).Valid) (r : (w.rack x y c .X e).Valid)
    {s : w.Source A b.base c .Y d} {t : w.Source A b.base c .X e}
    (p : Both (b := b) s t) {j : ℚ} (u : Oxygen A b j s) (v : Oxygen A b j t)
    {F : Diag d.shape x.test.T} {G : Diag e.shape y.test.T}
    (f : d.Lift F) (g : e.Lift G) (a : e.Line) :
    Nonempty (steeps _ u.pack (G.ob (e.point a)) ≅
      (F.pre _).enh.comp (sectionAt (x := x) (y := y) (i := .X) _ v.pack a)) := by
  let glance := (w.pan c d e).glance A.metal.C
  let U := long G u.pack
  let V := (w.pan c d e).twirl (short F v.pack)
  obtain ⟨q,⟨i⟩⟩ : Quiet (glance.obj U) (glance.obj V) ∧
      Nonempty (glance.obj U ≅ glance.obj V) := by
    unfold glance U V
    rw [long_glance g, short_glance f]
    refine sip_ok _ _ _
      (fun a => u.receipt.iso ((w.cup c d e).obj a))
      (fun a => v.receipt.iso ((w.saucer c d e).obj a))
      (fun i j f => ?_)
    obtain ⟨m,a,b⟩ := p i j f
    exact ⟨_, u.receipt.square _ _ _ _ a, v.receipt.square _ _ _ _ b⟩
  have k : (w.pan c d e).Valid := ⟨l.1,r.1⟩
  exact Kiosk.sip (Z := (cpx w.Seed).bar) (D := A.metal.C) F G u.pack v.pack (k.quietFF.iso q i).choose (e.point a)

end Kiosk
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
