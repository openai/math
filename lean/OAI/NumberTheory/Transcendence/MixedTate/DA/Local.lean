module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Defs
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Local

/-!
# Motivic-local presheaves

Criterion for a cohomology theory to descend to geometric motives, in terms
of rational coefficients (on cohomology), excision, descent for finite
Galois covers, and A¹-invariance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.DAgm

open CategoryTheory Opposite AlgebraicGeometry Cell Cx

variable {k : Type} [Field k]

structure IsLocal (P : (SmFT k)ᵒᵖ ⥤ Cx) : Prop where
  rat (X) : (P.obj (op X)).HasRatH
  empty (X : SmFT k) (h : IsEmpty X.X) : (P.obj (op X)).Acyclic
  nis {X Y U V : SmFT k} {a : V ⟶ U} {b : V ⟶ Y} {i : U ⟶ X} {p : Y ⟶ X}
      (e : IsNisExcision i.base.hom p.base.hom)
      (h : IsPullback a.base.hom b.base.hom i.base.hom p.base.hom) :
      IsCart (P.map i.op) (P.map p.op) (P.map a.op) (P.map b.op)
  gal {X Y : SmFT k} {p : Y ⟶ X} {I : Type} [Fintype I] [Nonempty I]
      {σ : I → (Y ⟶ Y)} (h : SmFT.Gal p σ) :
      GalExact P p σ
  line (X : SmFT k) : (P.map (SmFT.fst X (SmFT.line k)).op).Qiso

namespace IsLocal

variable {A B : Cell (SmFT k)} {f : A ⟶ B} {P : (SmFT k)ᵒᵖ ⥤ Cx}

lemma acyclic (h : IsLocal P) (a : Null A) : (A.coh P).Acyclic := by
  refine a.acyclic P ?_
  intro A t
  cases t with
  | rat A n hn => exact acyclic_cone_nsmul_id P A (fun _ => h.rat _) n hn
  | empty X e => exact (acyclic_single_iff P X).mpr (h.empty X e)
  | nis e w =>
    rw [← qiso_pull_iff, qiso_pull_pairMap_iff]
    exact h.nis e w
  | gal g =>
    rw [← qiso_pull_iff]
    exact qiso_pull_galMap _ _ _ _ (h.rat _) (h.rat _) (h.gal g)
  | line X => exact (acyclic_pair_iff ..).mpr (h.line X)

lemma qiso_pull (h : IsLocal P) (w : W k f) : (pull P f).Qiso :=
  (qiso_pull_iff P f).mpr (h.acyclic w)

lemma qiso_pull_map {D : Type*} [Category* D] {F : SmFT k ⥤ D} {P : Dᵒᵖ ⥤ Cx}
    (h : IsLocal (F.op ⋙ P)) (w : W k f) :
    (pull P (mapMap F f)).Qiso :=
  (qiso_iff_square (cohMapIso_naturality F P f).symm (iso_qiso _) (iso_qiso _)).mpr
    (h.qiso_pull w)

end IsLocal
end OAI.NumberTheory.Transcendence.DAgm
