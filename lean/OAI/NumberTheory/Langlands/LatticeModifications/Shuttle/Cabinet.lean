module
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Pane.Sun

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Swash
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Prism
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Thermal
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Heats

/-!
# Sweep by auxiliary readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Filter Stem

variable {I : Type} {U : UFrame I} {b c : Bay U}

open Functor Probe Pane

variable {ι : Type} {d : ι → ℕ} {m : ℤ} {r : Run ι m}
variable {S C : Type} [Category.{0} S] [Preadditive S] [Linear ℚ S]
variable [Category.{0} C] [Preadditive C] [Linear ℚ C]

variable [RoofLaw] [BUP.Law] [U.CI] {i : S ⥤ C} [i.Additive]
variable {D : DGCat.{0}}

abbrev central (d : ι → ℕ) : Pole d := .mk _ 0 (Set.mem_Ici.mpr le_rfl)

abbrev facet (d : ι → ℕ) (s) (c : Bay U) :=
  ray d s c.sea ⋙ act c.arch.h _

abbrev duet (d : ι → ℕ) (s) (c : Bay U) :=
  prism d s polar.set c.sea ⋙ act (act c.arch.h _) _

variable (p : Crop d r i)
variable (L : (cpx C).Obj ⥤ D.Obj) (Ω : (D ⇉ Probe.cat ℚ d c.sea).Obj)
variable (J : (D ⇉ Probe.cat ℚ (Sum.elim d d) c.sea).Obj)

open Pantry

def Fuel (F : (cpx C ⇉ b.germ).Obj)
    (g : b.Ride c (SubLine.shape d r.patch)) (t : Trawler S d b) : Prop :=
  ∀ N, t.Casts N → ∀ n, r.Hot n → ∀ Z, ∀ {H} (f : H ⟶ N.ob Z), Steams c f →
    p.pantry.Spark F n (H.ob (corner d 0)) (fee r c.price c.arch g.glass n)

/-- Sufficient data for ignition. -/
structure Cabinet where
  F : (cpx C ⇉ b.germ).Obj
  order : p.Order F
  g : b.Ride c (SubLine.shape d r.patch)
  t : Trawler S d b
  center : Nonempty (t.net.flip.obj (central d) ⋙ b.sail.h ≅
    i ⋙ cpx.ι _ ⋙ F.h ⋙ b.sail.h)
  dawn : p.Dawn (Cash c) (cpx.ι _ ⋙ F.h ⋙ shore g)
    (cpx.ι _ ⋙ L ⋙ Ω.h ⋙ facet d r.patch c)
  joint : Nonempty (t.net ⋙ turn (shore g) ≅
    i ⋙ cpx.ι _ ⋙ L ⋙ J.h ⋙ duet d r.patch c)
  fuel : Fuel p F g t

namespace Cabinet

variable {p L Ω J} (k : Cabinet (b := b) p L Ω J)

-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false


private lemma exhibits {s} (ac : AxisCurry ℚ d d c.sea) (e : ac.Broad) :
    (ac.cur.h ⋙ (SubLine.restrict d s _).h) ⋙ swell s d c = duet d s c := by
  rw [swell,Functor.assoc, ← Functor.assoc (SubLine.restrict ..).h, dial_restrict,
    duet, ← prism_curry _ _ ac e]
  rfl

omit [RoofLaw] [BUP.Law] in
private lemma carry {A B C D E F : Type} [Category.{0} A] [Category.{0} B]
    [Category.{0} C] [Category.{0} D] [Category.{0} E] [Category.{0} F]
    (x : A ⥤ B) {y : B ⥤ C} {z : C ⥤ D} {p : B ⥤ E} {q : E ⥤ F} {r : F ⥤ D}
    (e : y ⋙ z ≅ p ⋙ q ⋙ r) :
    Nonempty ((x ⋙ y) ⋙ z ≅ ((x ⋙ p) ⋙ q) ⋙ r) :=
  ⟨isoWhiskerLeft x e⟩

variable [b.Coins] [c.Coins] [Fintype ι] [Stable D]
variable [PricingAPI] [SubLine.PatchAPI.{0}]
variable {P : Price D.triCat} {ζ : ι → ℂ} {ac : AxisCurry ℚ d d c.sea}
variable (l : Rig L) (e : ac.Broad) (Y : ℕ ⥤ (cpx S).Obj)

include k l e

private lemma alight {N} (h : k.t.Casts N)
    (a : Act (c := c) (d := d) P ζ r) (w : a.joint = drama J ac r) :
    Alight k.F k.g (Y ⋙ N.h) L (Y ⋙ (cpx.map i).h) a := by
  have r0 := Rig.strict (cpx.map i)
  constructor
  · obtain ⟨v⟩ := h.pin (central d) _
      (r0.comp ((Rig.enh k.F).comp (Rig.enh b.sail)))
      (by rw [← Functor.assoc,cpx.ι_map]; exact k.center)
    exact carry Y v
  · rw [w]
    have g : Rig (drama J ac r) := (Rig.enh _).comp ((Rig.strict _).comp (Rig.strict _))
    have u := k.joint
    rw [← exhibits ac e] at u
    obtain ⟨v⟩ := h.align k.g _ (r0.comp (l.comp g))
      (by
        rw [← Functor.assoc (cpx.ι _), cpx.ι_map]
        unfold drama
        simpa only [Functor.assoc] using u)
    exact carry Y v


theorem heat [RegionAPI] [StrictifyLaw] [RangeLaw.{0}] [SubLine.TipAPI.{0}]
    (bath : Bath P ζ Ω J ac r) :
    ∃ K, ∃ v : K ⟶ Y ⋙ (cpx.map i).h, p.pantry.Eats K ∧
      Tram r P c.price Ω.h (whiskerRight v L) := by
  obtain ⟨a,w,u⟩ := bath.performs
  obtain ⟨t,m,st⟩ := u b
  obtain ⟨N,h⟩ := k.t.launch
  have alight := k.alight l e Y h a w
  have hot : p.pantry.HotCoal k.F t k.g (Y ⋙ N.h) :=
    fun n hot _ f leg => k.fuel _ h n hot _ _ (st _ f leg)
  have g : Rig k.g.glass := (Rig.enh _).comp (Rig.enh _)
  obtain ⟨u,v⟩ := k.order.fresh Y
  have patch : SubLine.Patch r.patch :=
    .of_Icc _ _ (fun i => (r.floor_lt 0 i).trans_le (r.center_le _ _))
  obtain ⟨w,s⟩ := p.dawn cash_lens (fun _ x => x.out.1) l (Rig.enh _) g k.dawn Y
  exact Pantry.heat bath.sound l.exact s (viewFF _ patch) (sunLaw _) g.exact u v w
    (ignite hot alight (m _))

end Cabinet
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
