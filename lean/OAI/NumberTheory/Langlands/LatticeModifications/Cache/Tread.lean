module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Sheet
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Piano
public import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor
import OAI.NumberTheory.Langlands.PencilProbe

/-! # Display panels for probe-valued nicks -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory DG

variable {M : Type} {R Y Z : DGCat.{0}} {G : Graph}
variable {ι : Type} {d : ι → ℕ}

attribute [local irreducible] DGCat.instCategoryObj


lemma panel_post (F : Enh Y Z) :
    before (F.post (Probe.shape ℚ d)).h (Probe.panel ℚ d Z) =
      after (Probe.panel ℚ d Y) F.h := by
  suffices (before (F.post (Probe.shape ℚ d)).h (Probe.panel ℚ d Z)).flip =
      (after (Probe.panel ℚ d Y) F.h).flip from congrArg Functor.flip this
  refine CategoryTheory.Functor.ext (fun x => Probe.lines_comp F x) ?_
  intro x y f
  apply NatTrans.ext
  funext t
  rw [NatTrans.comp_app, eqToHom_app, NatTrans.comp_app, eqToHom_app]
  let i : (Probe.shape ℚ d).Obj := (Probe.spec ℚ d).corner t
  change atV ((F.post _).h.map f) i = 𝟙 _ ≫ F.h.map (atV f i) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact atV_post_enh F f i

lemma sheet_panel_post (a : Nick M R (Probe.cat ℚ d Y)) (g : G.Rep R.Obj) (F : Enh Y Z) :
    (a.post (F.post _)).sheet g (Probe.panel ℚ d Z) =
      (a.sheet g (Probe.panel ℚ d Y)).post F.h := by
  rw [Nick.sheet_post, panel_post, Nick.sheet_after]


variable [Finite ι] {κ : Type} {S : Test κ} {σ : Lab.Stencil ι κ} (p : S.Pencil d σ)

abbrev instrument (Y : DGCat.{0}) := (p.f ⋙ S.gen) ⋙ (underlying S.T Y).flip

section
variable [RoofLaw]

abbrev restring (Y : DGCat.{0}) := (p.arm.pre Y).enh

lemma panel_restring (Y : DGCat.{0}) :
    before (restring p Y).h (Probe.panel ℚ d Y) = instrument p Y := by
  have t : Probe.lines p.arm = p.f ⋙ S.gen := p.lines_probe
  unfold restring instrument
  rw [Strict.enh_h, ← t]
  exact (Probe.spec ℚ d).screen_pre p.arm Y

lemma sheet_restring (a : Nick M R (S.Rep Y)) (g : G.Rep R.Obj) :
    (a.post (restring p Y)).sheet g (Probe.panel ℚ d Y) = a.sheet g (instrument p Y) := by
  rw [Nick.sheet_post, panel_restring]

end

/-- Strict point extractor. -/
abbrev dot (Y : DGCat.{0}) (d : ι → ℕ) (x : ι → ℚ) :
    Strict (Probe.cat ℚ d Y) Y :=
  vert Y (Probe.corner d x)

section
attribute [local irreducible] DGCat.Obj.comp Strict.enh

lemma dot_restring [RoofLaw] (Y : DGCat.{0}) (x : ι → ℚ) :
    (dot Y d x).enh.comp (restring p Y) =
      (S.atPacket Y (p.f.obj (Probe.bundle d x))).enh := by
  unfold restring DGCat.Obj.pre dot
  rw [← Strict.comp_enh, Shape.Hom.vert_pull]
  exact congrArg (fun i : S.T.Obj => (vert (K := S.T.bar) Y i).enh) (p.arm_ob x)

namespace Nick

abbrev spot (a : Nick M R (Probe.cat ℚ d Y)) (x : ι → ℚ) : Nick M R Y :=
  a.post (dot Y d x).enh

omit [Finite ι] in
lemma spot_post (a : Nick M R (Probe.cat ℚ d Y)) (F : Enh Y Z) (x : ι → ℚ) :
    (a.post (F.post _)).spot x = (a.spot x).post F := by
  unfold spot dot
  rw [← post_comp, ← post_comp, Strict.enh_comp, F.vert_post]

variable [RoofLaw]

abbrev hook (a : Nick M R (S.Rep Y)) (p : S.Pencil d σ) (F : Enh Y Z) :
    Nick M R (Probe.cat ℚ d Z) :=
  (a.post (restring p Y)).post (F.post _)

variable (a : Nick M R (S.Rep Y)) (F : Enh Y Z)

lemma spot_hook (x : ι → ℚ) :
    (a.hook p F).spot x = (a.post (S.atPacket Y (p.f.obj (Probe.bundle d x))).enh).post F := by
  unfold hook
  rw [spot_post]
  unfold spot
  rw [← a.post_comp, dot_restring]

lemma sheet_hook (g : G.Rep R.Obj) :
    (a.hook p F).sheet g (Probe.panel ℚ d Z) =
      (a.sheet g (instrument p Y)).post F.h := by
  unfold hook
  rw [sheet_panel_post, sheet_restring]

end Nick
end


/-- Version using post before evaluation; strictly equal. -/
abbrev Nick.strip (a : Nick M R (S.Rep Y)) (p : S.Pencil d σ)
    (g : G.Rep R.Obj) : Cloth G (Probe.Line ℚ d) M Y where
  row v x := (a.post (S.atPacket Y (p.f.obj x)).enh).eval (g.obj v)
  thread _ _ _ e := (a.src.ob _).h.map (S.gen.map (p.f.map e))
  wire e x := (a.post (S.atPacket Y (p.f.obj x)).enh).src.h.map (g.map e)


private lemma eval_strict {W : DGCat.{0}} (a : Nick M R Y) (F : Strict Y W) (x : R.Obj) :
    (a.post F.enh).eval x = (a.eval x).map F.h := by
  rw [Nick.eval_post, Strict.enh_h]

private lemma wire_strict {W : DGCat.{0}} (a : Nick M R Y) (F : Strict Y W)
    {x y : R.Obj} (f : x ⟶ y) :
    (a.post F.enh).src.h.map f = F.h.map (a.src.h.map f) :=
  (F.enh.comp_h_map _ _).trans (F.enh_h_map _)

lemma Nick.strip_eq (a : Nick M R (S.Rep Y)) (g : G.Rep R.Obj) :
    a.strip p g = a.sheet g (instrument p Y) :=
  Cloth.ext (fun v x => eval_strict a (S.atPacket Y (p.f.obj x)) (g.obj v))
    (fun _ _ _ _ => HEq.rfl)
    (fun e x => heq_of_eq (wire_strict a (S.atPacket Y (p.f.obj x)) (g.map e)))

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
