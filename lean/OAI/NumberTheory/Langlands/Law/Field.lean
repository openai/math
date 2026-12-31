module

public import OAI.NumberTheory.Langlands.Law.Pivot.API
public import OAI.NumberTheory.Langlands.UFrame.RankedFlat

/-!
# Pivot playing field: invariance in steps and under batteries
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

open scoped Ac
variable {A : Ac.{0}} {I : Type}

theorem via_scales [Serre.Available.{0}]
    [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    {U : UFrame I} {W : Step U A} (w : len _ W = 1) : (via U W).Scales 1 := by
  have h := (U.rankedDiag_scales A).seq (tRight_scales W)
  rw [w,mul_one] at h
  exact h

namespace Pivot
variable {C B D : Ac.{0}} {F G : AF C A}

theorem block_map (v : Pivot F G) (t : AT F G) (j : AF A B) :
    (v.map j).block (t.post j) = j.map (v.block t) := by
  unfold block
  rw [j.map_seq,j.map_seq]
  rfl

variable [Abel B] [Measured B]

def Candidate (p : Pivot F G → ℝ) (j : AF A B) :=
  ∃ t : AT (F.seq j) (G.seq j), p = fun v => points t (v.map j)

variable {p : Pivot F G → ℝ} {j k : AF A B}

theorem Candidate.iso (h : Candidate p j) (e : AI j k) :
    Candidate p k := by
  obtain ⟨t,rfl⟩ := h
  let s := (e.inv.pre F).seq (t.seq (e.hom.pre G))
  refine ⟨s,funext fun v => ?_⟩
  have z : (v.map k).block s =
      (e.app v.l).inv ≫ₐ (v.map j).block t ≫ₐ (e.app v.r).hom := by
    change k.map v.src ≫ₐ ((e.app _).inv ≫ₐ t.app _ ≫ₐ (e.app _).hom) ≫ₐ k.map v.dst =
      _ ≫ₐ (j.map v.src ≫ₐ t.app _ ≫ₐ j.map v.dst) ≫ₐ _
    simp only [Mor.seq_assoc,e.natural]
    rw [← Mor.seq_assoc,e.inv_natural,Mor.seq_assoc]
  dsimp only [points]
  rw [z,Length.rk_epic_seq _ (IsoA.inv_epic _),
    Length.rk_seq_monic _ _ (IsoA.hom_monic _)]

theorem points_seq [Abel A] [Measured A] {r} (hj : j.Scales r)
    (v : Pivot F G) (t : AT F G) :
    points (t.post j) (v.map j) = r * points t v := by
  rw [points,block_map,hj.rk_mul]
  rfl

theorem Candidate.post [Abel D] [Measured D] (h : Candidate p j)
    {k : AF B D} (hk : k.Scales 1) : Candidate p (j.seq k) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t.post k,funext fun v => ((points_seq hk (v.map j) t).trans (one_mul _)).symm⟩


variable [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [Serre.Available.{0}]

theorem Candidate.field {U : UFrame I} {W : Step U A}
    (h : Candidate p (via U W)) (w : len _ W = 1) :
    p ∈ fieldSet F G :=
  let ⟨t,e⟩ := h
  ⟨I,U,W,t,w,e⟩

theorem field_now (t : AT F G) : points t ∈ fieldSet F G := by
  let u := UFrame.omega
  have h : Candidate (points t) (.id A) := ⟨t,rfl⟩
  let w := len_tUnit (Step u A)
  exact (Candidate.field (h.post (via_scales w)) w)

theorem field_nonempty (F G : AF C A) : (fieldSet F G).Nonempty :=
  ⟨_,field_now 0⟩

variable [Tensor B] [TensorMeasured B]

def HoldsField (j : AF A B) :=
  ∀ ⦃C : Ac.{0}⦄ (F G : AF C A), ∀ q ∈ fieldSet (F.seq j) (G.seq j),
    (fun v => q (v.map j)) ∈ fieldSet F G

theorem HoldsField.seq [Tensor D] [Abel D] [Measured D] [TensorMeasured D]
    {k : AF B D} (h : HoldsField j) (g : HoldsField k) : HoldsField (j.seq k) :=
  fun _ F G q t => h F G _ (g _ _ q t)


theorem holdsField_battery {Z : A} (z : len A Z = 1) : HoldsField (tRight Z) := by
  rintro C F G q ⟨I,U,W,t,w,rfl⟩
  let p := fun v : Pivot F G => points t ((v.map (tRight Z)).map (via U W))
  have h : Candidate p ((tRight Z).seq (via U W)) := ⟨t,rfl⟩
  let j := U.rankedDiag A
  let e : AI ((tRight Z).seq j) (amp j (j Z)) :=
    (amp.post (.id A) Z (U.rankedDiagT A)).symm
  exact Candidate.field
    (h.iso ((e.post (tRight W)).trans (amp.assoc ..)))
    (by rw [len_tObj,w,mul_one,(U.rankedDiag_scales A).len_eq,z])

omit [TensorMeasured B] in
theorem Candidate.further {U : UFrame I} {j : AF A B}
    {W : B} (h : Candidate p (amp j W)) (w : len B W = 1)
    (k : TFun B (Step U A)) (ks : k.toAF.Scales 1)
    (e : j.seq k.toAF = U.rankedDiag A) :
    p ∈ fieldSet F G := by
  have m := (h.post ks).iso (amp.post j W k).symm
  rw [e] at m
  exact Candidate.field m ((ks.len_eq W).trans w)

theorem holdsField_step (U : UFrame I) : HoldsField (U.rankedDiag A) := by
  rintro C F G q ⟨J,V,W,t,w,rfl⟩
  let p := fun v : Pivot F G => points t ((v.map (U.rankedDiag A)).map (via V W))
  have h : Candidate p (amp ((U.rankedDiag A).seq (V.rankedDiag _)) W) := ⟨t,rfl⟩
  apply h.further w (V.rankedFlatT _ _) (V.rankedFlat_scales _ _)
  rw [AF.seq_assoc,V.rankedFlatT_toAF,V.rankedDiag_seq_flat,
    (V.bindSndConst U).rankedDiag_seq]

theorem holdsField_via {U : UFrame I} {W : Step U A} (w : len _ W = 1) :
    HoldsField (via U W) :=
  (holdsField_step U).seq (holdsField_battery w)

end Pivot
end OAI.NumberTheory.Langlands.Law
