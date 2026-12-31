module
import OAI.NumberTheory.Langlands.DG.ShiftH
public import OAI.NumberTheory.Langlands.DG.PostH

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Lens
public import OAI.NumberTheory.Langlands.Probe.SubLine.Patch

/-!
# Box and ray readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Functor Probe

variable {ι : Type} (d : ι → ℕ) (s : Set (ι → ℚ))
variable (A : DGCat.{0})

abbrev dial : (SubLine.cat d s A).Obj ⥤ (SubLine d s ⥤ A.Obj) :=
  underlying _ _ ⋙ (whiskeringLeft ..).obj (lin.ι _)

abbrev ray : (Probe.cat ℚ d A).Obj ⥤ (SubLine d s ⥤ A.Obj) :=
  (SubLine.inc d s ⋙ Probe.panel ℚ d A).flip

-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false


instance : (dial d s A).Additive where
  map_add {X Y f g} := by ext x; exact (vert (K := SubLine.shape d s) A x).h.map_add (f := f) (g := g)

variable {A} {C : Type} [Category.{0} C] {P : C → Prop} {L : A.Obj ⥤ C}

lemma Lens.dialed (l : Lens P L) :
    Lens (fun f => ∀ x, P (f.obj x)) (dial d s A ⋙ act L _) where
  stays e h x := l.stays (e.app x) (h x)
  bij p q :=
    (bij_act L _ _ (fun i j => l.bij (p i) (q j))).comp
      ((lin.control _ _).bijective (fun i j => l.neg (p i) (q j)))
  neg p q := (lin.control _ _).noNeg (fun i j => l.neg (p i) (q j))

private lemma double_ext {C D E : Type} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    (F G : C ⥤ D ⥤ E)
    (o : ∀ x, F.obj x = G.obj x)
    (m : ∀ {x y} (f : x ⟶ y) z, (F.map f).app z ≍ (G.map f).app z) : F = G :=
  congrArg Functor.flip (KillSpec.Allows.panel_ext (u := F.flip) (v := G.flip) o (@m))

lemma dial_restrict : (SubLine.restrict d s A).h ⋙ dial d s A = ray d s A :=
  double_ext _ _ (SubLine.lines_restrict d s) (fun f z => by
    change atV (((SubLine.inclusion d s).pull A).h.map f) z ≍ _
    erw [atV_pull]
    rfl)

instance : (ray d s A).Additive := by
  rw [← dial_restrict]; infer_instance

lemma Lens.rayed [Stable A] [Finite ι] [SubLine.PatchAPI.{0}]
    (l : Lens P L) (pat : SubLine.Patch s) :
    Lens (fun f => ∀ x, P (f.obj x)) (ray d s A ⋙ act L _) := by
  rw [← dial_restrict, CategoryTheory.Functor.assoc]
  let F := SubLine.restrict d s A
  have b := SubLine.PatchAPI.bijective (d := d) (T := A) pat
  have : F.h.Faithful := ⟨fun e => (b _ _).1 e⟩
  have : F.h.Full := ⟨(b _ _).2⟩
  exact (l.dialed d s).pre F.h b (fun _ _ => F.qff_of_full_faithful.noNeg.mpr)

lemma dial_trim {t} (h : s ⊆ t) :
    (SubLine.trim d h A).h ⋙ dial d s A =
      dial d t A ⋙ (whiskeringLeft ..).obj (SubLine.widen d h) :=
  double_ext _ _ (SubLine.lines_trim d h) (fun f z => by
    change atV (((SubLine.widenMap d h).pull A).h.map f) z ≍ _
    erw [atV_pull]
    rfl)

lemma dial_post {B : DGCat.{0}} (G : (A ⇉ B).Obj) :
    (G.post (SubLine.shape d s)).h ⋙ dial d s B =
      dial d s A ⋙ act G.h _ :=
  double_ext _ _
    (fun x => congrArg (lin.ι _ ⋙ ·) (G.comp_h x))
    (fun f z => heq_of_eq (atV_post_enh G f z))

lemma ray_post {B : DGCat.{0}} (G : (A ⇉ B).Obj) :
    (G.post (Probe.shape ℚ d)).h ⋙ ray d s B =
      ray d s A ⋙ act G.h _ :=
  double_ext _ _
    (fun x => congrArg (SubLine.inc d s ⋙ ·) (Probe.lines_comp G x))
    (fun f z => heq_of_eq (atV_post_enh G f (corner d z.level)))

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
