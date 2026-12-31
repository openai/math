module

public import OAI.NumberTheory.Langlands.AG.BK
public import OAI.NumberTheory.Langlands.AG.Grass.Lift
public import OAI.NumberTheory.Langlands.AG.Grass.Kernel
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-! # Kernel bundle of a Grassmannian lift -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG

variable {k : Type} [CommRing k] {X Y : Space k} {U V K : QC X}

lemma surj_short {V' : QC X} (e : V ≅ V') {i : K ⟶ V} {g : V ⟶ U}
    (h : QC.PShortSeq i g) : QC.Surjective (e.inv ≫ g) := by
  intro _ x u
  obtain ⟨v, rfl⟩ := (h x).surj u
  exact ⟨e.hom.app x v, by simp⟩

private lemma same_kernel {U V K K' : QC X} (g : V ⟶ U) (i : K ⟶ V) (j : K' ⟶ V)
    (h : QC.PShortSeq i g)
    (hj : ∀ {A} (x : X A), Function.Injective (j.app x) ∧ Function.Exact (j.app x) (g.app x)) :
    Nonempty (K ≅ K') := by
  choose a ha using fun {A} (x : X A) (w : K.obj x) =>
    (hj x).2 (i.app x w) |>.mp (((h x).exact _).mpr ⟨w, rfl⟩)
  let b : K ⟶ K' := {
    app := a
    app_add := fun x _ _ => (hj x).1 (by simp [ha])
    app_smul := fun x _ _ => (hj x).1 (by simp [ha])
    naturality := fun _ _ _ => (hj _).1 (by simp [ha]) }
  have : IsIso b := by
    refine QC.isIso_of_app_bijective _ ?_
    intro A x
    change Function.Bijective (a x)
    refine ⟨fun _ _ e => (h x).inj (by rw [← ha, e, ha]), fun w => ?_⟩
    obtain ⟨u, hu⟩ := ((h x).exact (j.app x w)).mp (((hj x).2 _).mpr ⟨w, rfl⟩)
    exact ⟨u, (hj x).1 ((ha x u).trans hu)⟩
  exact ⟨asIso b⟩

lemma short_kernel {i : K ⟶ V} {g : V ⟶ U} (h : QC.PShortSeq i g)
    {f : X ⟶ Y} {M : QC Y} (e : V ≅ (QC.pull f).obj M)
    {r} (u : U.HasRank r) :
    Nonempty (K ≅ (QC.pull (Grass.lift f M u _ (surj_short e h))).obj (Grass.K M r)) := by
  let t := Grass.lift f M u _ (surj_short e h)
  refine same_kernel g i ((QC.pull t).map (Grass.ι M r) ≫ e.inv) h ?_
  intro A x
  have ie : Function.Injective (e.inv.app x) :=
    Function.LeftInverse.injective (QC.hom_inv_app e x)
  refine ⟨ie.comp (Grass.injective_ι (t.app x)), ?_⟩
  have eq (a : Grass M r A) v : v ∈ a.pt.kernel ↔ v ∈ Set.range ((Grass.ι M r).app a) :=
    Iff.trans (by rw [← Grass.ker_q]; rfl) (Grass.exact_ι_q _ _)
  have eq' (v) : g.app x (e.inv.app x v) = 0 ↔ v ∈ Set.range ((Grass.ι M r).app (t.app x)) :=
    eq (t.app x) v
  intro w
  constructor
  · intro hw
    obtain ⟨z, hz⟩ := (eq' (e.hom.app x w)).mp (by rwa [QC.inv_hom_app])
    exact ⟨z, (congrArg _ hz).trans (QC.inv_hom_app ..)⟩
  · rintro ⟨z, rfl⟩
    exact (eq' _).mpr ⟨z, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
