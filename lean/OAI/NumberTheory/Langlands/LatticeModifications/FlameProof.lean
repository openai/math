module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch.Tread
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.TreadIso

/-! # Agreement of evaluations via matched readings -/

@[expose] public section

noncomputable section


-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Probe
open Pair.Illum
open Gear

variable [Gels]

variable {ι : Type} [Fintype ι]
variable {D : ι → ℕ}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ ι}
variable {G : Graph} {M : Metal}

namespace Scene.Ready

variable [CanvasLaw]
variable {A : Scene (Lab.orthant ι)} {m : Seal.Mode} {f : G.Map A.seed}

omit [Gels] in
/-- Two flames printing the same pencil readings match,
relative even to the given Frames. -/
theorem twinLights (h : A.Ready) (v : M.Good)
    (cover : (A.gen m).Resolves f)
    {R : Roll G (Line ℚ d) M.C.Obj} (pos : (M.portrait d).Positive R)
    {J K : Light (A.sec m).C M d}
    (x : Light.Frame J R ((A.gen m).pre f)) (y : Light.Frame K R ((A.gen m).pre f))
    (u : s.Covers (Lab.orthant ι))

    (sx : Light.Shines J (Lab.orthant ι) s (A.sec m).P.price 1)
    (sy : Light.Shines K (Lab.orthant ι) s (A.sec m).P.price 1) :
    ∃ i : J.h ≅ K.h, (ofMap J).Gel (ofMap K) i ∧ ∀ j t w,
      (Functor.isoWhiskerRight i (M.atLine t)).hom.app _ ≫
        (y.iso j t w).hom = (x.iso j t w).hom := by
  classical
  have sur (z) (hz : z ∈ (Lab.orthant ι).tube) :=
    u hz
  choose! z a b using sur
  let p := fun w => M.tariff v d (z w)
  have hp : ∀ ⦃w⦄, w ∈ (Lab.orthant ι).tube → m.Complete (p w) :=
    fun _ _ => m.complete (Probe.complete d ⟨M.price,v.complete⟩ _)
  have runs {Z : Light (A.sec m).C M d}
      (sz : Light.Shines Z (Lab.orthant ι) s (A.sec m).P.price 1) :
      A.Runs m p 1 Z := by
    intro r hr
    have w := sz (a r hr) (by rw [b r hr]; exact hr)
    rw [b r hr] at w
    exact w.shows v
  obtain ⟨e,q⟩ := (PrismLaw.clean d v).agree pos x y
  obtain ⟨l,r⟩ := cover.post_extend_iso e
  obtain ⟨k,c⟩ := h.iso hp (runs sx) (runs sy) l
  let i := DG.isoH k
  have g : (ofMap J).Gel (ofMap K) i := by
    refine ⟨k,?_⟩
    change Iso.refl _ ≪≫ _ ≪≫ Iso.refl _ = _
    erw [Iso.refl_trans,Iso.trans_refl]
  have c v : i.hom.app ((A.gen m).obj v) = l.hom.app v := c v
  refine ⟨i,g,fun j t w => ?_⟩
  change (M.atLine t).map (i.hom.app ((A.gen m).obj (f.obj j))) ≫ _ = _
  rw [c,r]
  exact q j t w

end Scene.Ready


namespace Licence.Watch

section
variable {S : Test ι} {C : DGCat.{0}} [Stable C] {R : Roll G S.Packet M.C.Obj}
    {p : (ι → ℂ) → Price C.triCat} {g : G.Rep C.Obj}
    (w : Watch D M R p g)

/-- Functor from sections, reading the evaluation on the entire pencil. -/
abbrev sheet (P : S.Pencil d s) : C.Obj ⥤ Line ℚ d ⥤ M.C.Obj :=
  (w.view.h ⋙ S.observe M.C) ⋙ (Functor.whiskeringLeft ..).obj P.f

theorem gelArrow {x y} (f : x ⟶ y) [IsIso (S.gen.map f)]
    (i : w.seen x ≅ w.seen y) (e : i.hom = w.arrow f) :
    (w.gear x).Gel (w.gear y) i :=
  peerLift (ofMap w.view) (asIso (S.gen.map f)) i e

theorem gelTrace [CanvasLaw] (P : S.Pencil d s) (t) :
    (strip (w.flame P) t).Gel (w.gear (P.f.obj t)) (w.traceIso P t) := by
  have h := (Gels.hComp w.view (P.light M)).post
    (ofStrict (vert _ ((spec ℚ d).corner t)))
  exact ((slideRight ..).mp h).trans ((Gels.light_iso P M t).pre _)
end


variable [CanvasLaw]
variable {A : Scene (Lab.orthant ι)} {m : Seal.Mode} {f : G.Map A.seed}
variable {S T : Test ι} {R : Roll G S.Packet M.C.Obj} {P : Roll G T.Packet M.C.Obj}
variable (x : Watch D M R (A.sec m).P.price ((A.gen m).pre f))
variable (y : Watch D M P (A.sec m).P.price ((A.gen m).pre f))
variable (h : A.Ready) (v : M.Good)
    (cover : (A.gen m).Resolves f)
    (fx : Fuel D S) (fy : Fuel D T)
    {l : S.Pencil d s} {r : T.Pencil d s}
    (mch : (R.via l.f).Match (P.via r.f))
    (pos : (M.portrait d).Positive (P.via r.f))
    (u : s.Covers (Lab.orthant ι))

include h v cover fx fy pos u

set_option backward.isDefEq.respectTransparency.types false in
/-- The entire pencil matches, via an enhanced iso of flames. -/
theorem twinSheet :
    ∃ (i : (x.flame l).h ≅ (y.flame r).h) (b : x.sheet l ≅ y.sheet r),
      (ofMap (x.flame l)).Gel (ofMap (y.flame r)) i ∧
      b = (x.sightIso l).symm ≪≫
        Functor.isoWhiskerRight i (M.portrait d).view ≪≫ y.sightIso r ∧
      ∀ t,
        let α : x.seen (l.f.obj t) ≅ y.seen (r.f.obj t) :=
          Functor.isoWhiskerRight b ((evaluation ..).obj t)
        (x.gear (l.f.obj t)).Gel (y.gear (r.f.obj t)) α ∧ ∀ j w,
          α.hom.app _ ≫ (y.iso j _ w).hom =
            (x.iso j _ (mch.live w)).hom ≫ (mch.iso j t w).hom := by
  obtain ⟨i,g,e⟩ := h.twinLights v cover pos ((x.prints l).usingMatch mch)
    (y.prints r) u (x.shines l v fx) (y.shines r v fy)
  refine ⟨i,_,g,rfl,fun t => ?_⟩
  intro α
  have ha : α = (x.traceIso l t).symm ≪≫
      Functor.isoWhiskerRight i (M.atLine t) ≪≫ y.traceIso r t := by
    rfl
  rw [ha]
  refine ⟨(x.gelTrace l t).symm.trans ((g.post _).trans (y.gelTrace r t)),fun j w => ?_⟩
  simp only [Iso.trans_hom,NatTrans.comp_app,Category.assoc]
  specialize e j t w
  simp only [Light.Frame.usingMatch_iso, prints_iso, Iso.trans_hom,
    Iso.app_hom] at e
  apply ((x.traceIso l t).app _).inv_comp_eq.mpr
  exact e.trans (Category.assoc ..)

omit [Gels] h v cover fx fy pos u [CanvasLaw] in
theorem back
    {C : Type} [Category C] {X X' Y Y' R R' S S' : C}
    (a : X ≅ X') (b : Y ≅ Y') (s : X ⟶ R) (t : X' ⟶ R') (u : Y ≅ S) (v : Y' ≅ S')
    {p : R ⟶ R'} (l : a.hom ≫ t = s ≫ p)
    {q : S ⟶ S'} (r : b.hom ≫ v.hom = u.hom ≫ q)
    {m : R ⟶ S} {n : R' ⟶ S'} (edge : p ≫ n = m ≫ q)
    (j : X' ⟶ Y') (sq : j ≫ v.hom = t ≫ n) :
    (a.hom ≫ j ≫ b.inv) ≫ u.hom = s ≫ m := by
  have h : IsIso q := by rw [← (u.inv_comp_eq.mpr r)]; infer_instance
  rw [← cancel_mono q]
  simp only [Category.assoc, ← r, Iso.inv_hom_id_assoc, sq]
  rw [← Category.assoc,l,Category.assoc,edge]

end Licence.Watch

end OAI.NumberTheory.Langlands.LatticeModifications
