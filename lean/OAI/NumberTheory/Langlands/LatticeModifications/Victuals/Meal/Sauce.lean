module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.Air.Linearize
public import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.EQC.Dual

/-!
# Dividing invariant stamps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal

open _root_.CategoryTheory AG Space QC

variable {k : Type} [Field k] {X Y : Space k} {G : GD X}
    {s d : EStamp G}

private def motion (L : EQC G) : (pull G.src).obj L.val ⟶ (pull G.tgt).obj L.val :=
  QC.Hom.mk' (fun b => L.act (a := b) ⟨rfl,rfl⟩)
    (fun φ e v => (L.map_act φ _ _ _ _ e v).symm)

private lemma moves (s : EStamp G) :
    motion s.L.sheaf ≫ (pull G.tgt).map s.e.hom = (pull G.src).map s.e.hom := by
  ext A b v
  exact s.e.app_act (a := b) ⟨rfl, rfl⟩ v

lemma pour [StampAPI] (air : d.stamp.Air G) (le : s.stamp.ideal ≤ d.stamp.ideal) :
    ∃ p : s.L.sheaf ⟶ d.L.sheaf, p.hom ≫ d.e.hom = s.e.hom := by
  obtain ⟨p, eq⟩ : ∃ p : s.L.sheaf.val ⟶ d.L.sheaf.val, p ≫ d.e.hom = s.e.hom :=
    air.regular.factor s.e.hom le
  change p ≫ d.e.hom = _ at eq
  have com : motion s.L.sheaf ≫ (pull G.tgt).map p =
      (pull G.src).map p ≫ motion d.L.sheaf := by
    have : Mono ((pull G.tgt).map d.e.hom) := air.regular_tgt.mono
    rw [← cancel_mono ((pull G.tgt).map d.e.hom), Category.assoc,
        Category.assoc, ← Functor.map_comp, eq]
    exact (moves s).trans ((congrArg ((pull G.src).map p ≫ ·) (moves d)).trans
      ((Functor.map_comp _ _ _).symm.trans (congrArg _ eq))).symm
  refine ⟨⟨p, ?_⟩, eq⟩
  rintro A _ _ a ⟨rfl, rfl⟩ v
  exact congrArg (fun m => m.app a v) com

lemma pours (p : s.L.sheaf ⟶ d.L.sheaf) (eq : p.hom ≫ d.e.hom = s.e.hom)
    {A : CommAlgCat.{0} k} [IsLocalRing A] [IsDomain A] {x : X A}
    (nz : d.stamp.ideal.val x ≠ ⊥)
    (le : d.stamp.ideal.val x ≤ s.stamp.ideal.val x) :
    ∀ m, point x m ∈ surjLocus p.hom := by
  refine (IsFinite.surj_iff _ d.L.isLine.isBundle.isFinite x).mp ?_
  obtain ⟨b⟩ := Line.Frame.nonempty d.stamp.L x
  rw [d.stamp.val_frame b, Ne, Ideal.span_singleton_eq_bot] at nz
  have inj : Function.Injective (d.stamp.e.app x) := by
    intro m n h
    have hm : b.coeff m = b.coeff n :=
      mul_right_cancel₀ nz (((d.stamp.app_frame b m).symm.trans h).trans (d.stamp.app_frame b n))
    exact b.coeff_injective hm
  intro v
  obtain ⟨w, hw⟩ := le (show (d.e.hom.app x v : A) ∈ d.stamp.ideal.val x from ⟨v, rfl⟩)
  exact ⟨w, inj ((congrArg (fun f => f.app x w) eq).trans hw)⟩

lemma poured {L M : ELine G} (p : L.sheaf ⟶ M.sheaf) {H : GD Y} {f : Y ⟶ X}
    (m : H.Map G f) (sub : Set.range (ptMap f) ⊆ surjLocus p.hom) :
    Nonempty ((L.pull m).sheaf ≅ (M.pull m).sheaf) := by
  have : IsIso ((EQC.pull m).map p) := by
    let h := (L.pull m).isLine
    let g := (M.pull m).isLine
    have : IsIso ((EQC.forget H).map ((EQC.pull m).map p)) :=
      (isIso_iff_surjective_rank _ h.isBundle g.isBundle).mpr
      ⟨(IsFinite.surjective_pull_iff p.hom M.isLine.isBundle.isFinite f).mpr
        (fun y => sub ⟨y, rfl⟩), fun y => (h.fiberRank y).trans (g.fiberRank y).symm⟩
    exact isIso_of_reflects_iso _ (EQC.forget H)
  exact ⟨asIso ((EQC.pull m).map p)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal
