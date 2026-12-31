module

public import OAI.NumberTheory.Langlands.AG.FlagB.Grade
public import OAI.NumberTheory.Langlands.AG.BK
public import OAI.NumberTheory.Langlands.FlagPoint.Lower

/-! # Strictly lowering bundle on a flag variety, and its K class -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

lemma FlagPoint.lowerTo_map {R S : Type} [CommRing R] [CommRing S]
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {m : ℕ} {w : Fin m → ℕ} (x : FlagPoint R M w) (v : Fin (m+1))
    {σ : R →+* S} {f : M →ₛₗ[σ] N} (hf : IsBC f) {t : M →ₗ[R] M}
    (ht : t ∈ x.lowerTo v) : hf.mapHom f t ∈ (x.map hf).lowerTo v := by
  constructor
  · intro i
    change spanMap f (x.F i.castSucc) ≤
      (spanMap f (x.F i.succ)).comap (hf.mapHom f t)
    refine spanMap_le.mpr (fun a ha => ?_)
    change (hf.mapHom f t) (f a) ∈ spanMap f (x.F i.succ)
    rw [IsBC.mapHom_apply]
    exact mem_spanMap (ht.1 i a ha)
  · change spanMap f (x.F v) ≤ (hf.mapHom f t).ker
    refine spanMap_le.mpr (fun a ha => ?_)
    change (hf.mapHom f t) (f a) = 0
    rw [IsBC.mapHom_apply, ht.2 a ha, map_zero]

namespace AG.FlagB
open CategoryTheory FlagShape

variable {k : Type} [CommRing k] {X : Space k} (M : QC X) {m : ℕ} (w : Fin m → ℕ)
  (v : Fin (m+1)) (i : Fin m)

abbrev ambient : Bund (FlagB M w) :=
  ⟨(QC.pull (π M w)).obj M, fun _ u => (FlagPoint.ambient u.2).toFiniteProjective⟩

abbrev FB : Bund (FlagB M w) :=
  ⟨F M w v, (hasRank_F M w v).isBundle⟩

abbrev GrB : Bund (FlagB M w) :=
  ⟨Gr M w i, (hasRank_Gr M w i).isBundle⟩

abbrev EndB := (ambient M w).homObj (ambient M w)

abbrev lowerToObj {A : CommAlgCat.{0} k} (x : FlagB M w A) :
    Submodule A ((EndB M w).obj.obj x) :=
  FlagPoint.lowerTo x.2 v

def lowerTo : Bund (FlagB M w) where
  obj := QC.mk'
    (fun x => ModuleCat.of _ (lowerToObj M w v x))
    (fun {A B x y} φ h => ((EndB M w).obj.mapL φ h).restrict (by
      subst y
      exact fun t ht => FlagPoint.lowerTo_map x.2 v (M.isBC φ rfl) ht))
    (fun x t => Subtype.ext ((EndB M w).obj.map_id x t.val))
    (fun φ ψ h h' t => Subtype.ext ((EndB M w).obj.map_map φ ψ h h' t.val))
    (fun {_ _ x y} φ h => (FlagPoint.leftSplit_lowerTo x.2 v).isBC
      (FlagPoint.hasRank_lowerTo x.2 v) (FlagPoint.hasRank_lowerTo y.2 v)
      ((EndB M w).obj.isBC φ h) (lowerToObj M w v y).subtype (fun _ => rfl))
  property := fun _ x => (FlagPoint.hasRank_lowerTo x.2 v).toFiniteProjective

def lowerStep : (lowerTo M w i.castSucc).obj ⟶ (lowerTo M w i.succ).obj :=
  QC.Hom.mk' (fun x => Submodule.inclusion (FlagPoint.lowerTo_step x.2 i))
    (fun _ _ _ => Subtype.ext rfl)

def lowerProj : (lowerTo M w i.succ).obj ⟶
    ((GrB M w i).homObj (FB M w i.succ)).obj :=
  QC.homObjLift (E := GrB M w i) (N := F M w i.succ)
    (fun x => FlagPoint.lowerProj x.2 i)
    (by
      intro A B x y φ h t a
      obtain ⟨a, rfl⟩ := surjective_q M w i x a
      rw [← (q M w i).naturality]
      exact Subtype.ext (QC.happ_map (E := ambient M w) (N := (ambient M w).obj)
        φ h t.val a.val))

lemma seq_lower : QC.PShortSeq (lowerStep M w i) (lowerProj M w i) :=
  fun _ x => FlagPoint.short_lower x.2 i

/-- Strictly lowering endomorphisms. -/
def lower : Bund (FlagB M w) := lowerTo M w (Fin.last m)

lemma hasRank_lower : (lower M w).obj.HasRank (dim w) :=
  fun _ x => FlagPoint.hasRank_lower x.2

def lowerIncl : (lower M w).obj ⟶ (EndB M w).obj :=
  QC.Hom.mk' (fun x => (FlagPoint.lower x.2).subtype) (fun _ _ _ => rfl)

lemma leftSplit_lowerIncl {A : CommAlgCat.{0} k} (x : FlagB M w A) :
    LeftSplit ((lowerIncl M w).appL x) := FlagPoint.leftSplit_lower x.2

open BK

lemma seq_F : QC.PShortSeq (step M w i) (q M w i) :=
  fun _ x => ⟨injective_step M w i x, exact_step_q M w i x, surjective_q M w i x⟩

lemma cl_F : cl (FB M w v) =
    ∑ j : Fin m with v ≤ j.castSucc, cl (GrB M w j) := by
  induction v using Fin.reverseInduction with
  | last =>
    have h : (F M w (Fin.last m)).HasRank 0 := by
      simpa only [rem_last] using hasRank_F M w (Fin.last m)
    have e : cl (FB M w (Fin.last m)) = 0 := BK.zero fun _ x => (h x).subsingleton
    have hf (i : Fin m) : ¬Fin.last m ≤ i.castSucc := Nat.not_le.mpr i.isLt
    simp only [e, hf, Finset.filter_false, Finset.sum_empty]
  | cast i ih =>
    have e : cl (FB M w i.castSucc) = cl (FB M w i.succ) + cl (GrB M w i) :=
      BK.seq (seq_F M w i)
    have he : Finset.univ.filter (fun j : Fin m => i.castSucc ≤ j.castSucc) =
        insert i (Finset.univ.filter (fun j => i.succ ≤ j.castSucc)) := by
      ext; simp; omega
    rw [e, ih, he, Finset.sum_insert (by simp), add_comm]

lemma cl_lowerTo : cl (lowerTo M w v) = Fin.partialSum
    (fun i => ∑ j ∈ Finset.Ioi i, hom (cl (GrB M w i)) (cl (GrB M w j))) v := by
  induction v using Fin.induction with
  | zero =>
    rw [Fin.partialSum_zero]
    refine BK.zero (fun _ x => ?_)
    change Subsingleton (FlagPoint.lowerTo x.2 0)
    erw [FlagPoint.lowerTo_zero]
    infer_instance
  | succ i ih =>
    have he : Finset.univ.filter (fun j : Fin m => i.succ ≤ j.castSucc) = Finset.Ioi i := by
      ext; simp
    refine (BK.seq (M := lowerTo M w i.castSucc)
      (P := (GrB M w i).homObj (FB M w i.succ)) (seq_lower M w i)).trans ?_
    rw [ih, ← hom_cl, cl_F, he, map_sum, Fin.partialSum_succ]

lemma cl_lower : cl (lower M w) =
    ∑ i, ∑ j ∈ Finset.Ioi i, hom (cl (GrB M w i)) (cl (GrB M w j)) := by
  rw [lower, cl_lowerTo, sum_last]

lemma cl_pull_lower {Y : Space k} (p : Y ⟶ FlagB M w) :
    cl ((Bund.pull p).obj (lower M w)) =
    ∑ i, ∑ j ∈ Finset.Ioi i, hom
      (cl ((Bund.pull p).obj (GrB M w i))) (cl ((Bund.pull p).obj (GrB M w j))) := by
  rw [← pull_cl, cl_lower]
  simp only [hom_cl, map_sum, pull_cl]
  rfl

end AG.FlagB
end OAI.NumberTheory.Langlands
