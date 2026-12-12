module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.TateSplit
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Facts

/-! Field motivic cohomology by field K theory. -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open Function (Bijective)

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open KTheory Stable Box Trace Raw DAgm

variable (k : Type) [Field k]

abbrev pt (j : ℤ) := Slice (SmFT.base k) j

lemma pt_affine (j) : (pt k j).AllAffine :=
  (Cell.allAffine_single (SmFT.base k)).shift j

namespace System

def baseIso : Reg (SmFT.base k) ≅ .of k := Scheme.ΓSpecIso _

variable {k} (S : System k) (M : RingKModel)

def result (j) : S.Group M (pt k j) ≃+ (M.obj k).H (-j) :=
  (S.read M (pt_affine k j)).trans
    ((Slice.run (add_neg_cancel _)).trans (Cx.isoHEquiv (M.K.mapIso (baseIso k)) _))

lemma result_pass (j x) :
    S.result M j (S.pass M _ x) = (M.K.map (baseIso k).hom).H _ (Slice.run (add_neg_cancel _) x) := by
  rw [result, AddEquiv.trans_apply, read_pass]; rfl

def symbol (j : ℤ) (n) : TGroup k j n →+ (M.obj k).H (-j) :=
  (S.result M j).toAddMonoidHom.comp (S.inc M (pt k j) n)

lemma symbol_splitting [CharZero k] (u : UnitsQiso) (j) : Splitting (S.symbol M j) :=
  (S.splitting M u _).post _ (S.result M j).bijective

variable (k) in
def vertex : TGroup k 0 0 :=
  (Q k).map (zIso k).hom

lemma symbol_pt {n} (f : SmFT.base k ⟶ box k n) :
    S.symbol M n n ((Q k).map (Slice.map f n ≫ Box.proj k n)) =
    (M.obj k).cl (value M
      (Units.map (baseIso k).hom.hom.toMonoidHom ∘ unitMap f ∘ tuple k n)) := by
  change S.result M _ (S.inc M _ n _) = _
  rw [inc_via_box, result_pass,Slice.run_map, Trace.run]
  change (M.K.map (baseIso k).hom).H _ ((M.K.map (sections f)).H _ _) = _
  erw [Cx.Hom.H_cl (M.K.map (sections f)) (Trace.cycle M (tuple k n)), map_value,Cx.Hom.H_cl _ (Trace.cycle ..),map_value]
  rfl

lemma symbol_vertex : S.symbol M 0 0 (vertex k) = M.one k := by
  have w := S.symbol_pt M (n := 0) (𝟙 _)
  erw [Slice.map_id,Category.id_comp, Box.proj] at w
  exact w.trans (value_z ..)


def edge (u : kˣ) : TGroup k 1 1 :=
  (Q k).map (Slice.map (SmFT.pair (SmFT.torusPt u) (𝟙 _)) 1 ≫ Box.proj k 1)

lemma edge_iso (u : kˣ) :
    edge u ≫ (Q k).map (TpowOneIso k).hom = ((Q k).map (kummer u))⟦(1:ℤ)⟧' := by
  rw [edge, ← Functor.map_comp, Category.assoc,kummer_proj,shift_Q_map]

lemma symbol_edge (u : kˣ) : S.symbol M 1 1 (edge u) = M.kum u := by
  refine (S.symbol_pt M (n := 1) (SmFT.pair (SmFT.torusPt u) (𝟙 _))).trans
    ((value_one ..).trans (congrArg (M.kum) ?_))
  rw [Function.comp_apply,Function.comp_apply, tuple_point]
  exact Units.ext (Sp.global.symm_apply_apply _)

lemma vertex_basis_val :
    Bijective (fun q : ℚ => S.symbol M 0 0 (q • vertex k)) := by
  simp only [map_rat_smul,symbol_vertex]
  exact M.one_spans k

lemma edge_span_val (x : (M.obj k).H (-1)) :
    ∃ (q : ℚ) (v : kˣ), x = S.symbol M 1 1 (q • edge v) := by
  obtain ⟨q,v,rfl⟩ := M.kum_spans x
  exact ⟨q,v,by rw [map_rat_smul,symbol_edge]⟩

variable [CharZero k] (u : UnitsQiso)
include S M u

lemma other {j n t} (h : Function.Surjective (S.symbol M j t)) (hn : n ≠ t) :
    Subsingleton (TGroup k j n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y,hy⟩ := h (S.symbol M j n x)
  have w := S.symbol_splitting M u j
  rw [← w.proj_self n x, ← hy,w.proj_ne hn]

lemma vertex_basis : Bijective (fun q : ℚ => q • vertex k) := by
  refine ⟨Function.Injective.of_comp (S.vertex_basis_val M).1, fun x => ?_⟩
  obtain ⟨q,hq⟩ := (S.vertex_basis_val M).2 (S.symbol M 0 0 x)
  exact ⟨q,(S.symbol_splitting M u _).injective _ hq⟩

lemma edge_span (x : TGroup k 1 1) : ∃ (q : ℚ) (v : kˣ), x = q • edge v := by
  obtain ⟨q,v,e⟩ := S.edge_span_val M (S.symbol M 1 1 x)
  exact ⟨q,v,(S.symbol_splitting M u _).injective _ e⟩

local notation "q" => Functor.obj (Q k)

lemma identity_basis : Bijective (fun r : ℚ => r • 𝟙 (q (𝟙_ _))) := by
  let e := (Q k).mapIso (zIso k)
  have b : Bijective (fun x : q (𝟙_ _) ⟶ q (𝟙_ _) => e.hom ≫ x) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨(e.inv ≫ ·), ?_, ?_⟩ <;>
      intro <;> simp
  rw [← b.of_comp_iff']
  simp only [Function.comp_def,Linear.comp_smul]
  erw [Category.comp_id]
  exact S.vertex_basis M u

lemma kummer_span (x : q (𝟙_ _) ⟶ q (L k)) :
    ∃ (r : ℚ) (v : kˣ), x = r • (Q k).map (kummer v) := by
  let e := (Q k).mapIso (TpowOneIso k)
  obtain ⟨r,v,h⟩ := S.edge_span M u (x⟦(1:ℤ)⟧' ≫ e.inv)
  have w := congrArg (· ≫ e.hom) h
  erw [Category.assoc,e.inv_hom_id,Category.comp_id,Linear.smul_comp] at w
  refine ⟨r,v,(shiftFunctor _ (1:ℤ)).map_injective ?_⟩
  refine w.trans ?_
  rw [show edge v ≫ e.hom = _ from edge_iso v]
  exact (map_rat_smul ((shiftFunctor (DAgm k) (1:ℤ)).mapAddHom) r ((Q k).map (kummer v))).symm

end System

theorem assemblyStepField : HasSystems → HasRingKModel → UnitsQiso → FieldFacts := by
  rintro _ ⟨M⟩ u
  constructor
  · intro k _ _
    obtain ⟨S⟩ := HasSystems.ne k
    exact S.torus_add
  · intro k _ _ j hj n
    obtain ⟨S⟩ := HasSystems.ne k
    have := M.vanishes k (neg_pos.mpr hj)
    exact ((S.symbol_splitting M u j).injective n).subsingleton
  · intro k _ _ n hn
    obtain ⟨S⟩ := HasSystems.ne k
    exact S.other M u (Function.Surjective.of_comp (S.vertex_basis_val M).2) hn
  · intro k _ _
    obtain ⟨S⟩ := HasSystems.ne k
    exact S.identity_basis M u
  · intro k _ _ n hn
    obtain ⟨S⟩ := HasSystems.ne k
    refine S.other M u ?_ hn
    intro x
    obtain ⟨_,_,h⟩ := S.edge_span_val M x
    exact ⟨_,h.symm⟩
  · intro k _ _
    obtain ⟨S⟩ := HasSystems.ne k
    exact S.kummer_span M u
  · intro k _ _ _ j hj
    obtain ⟨S⟩ := HasSystems.ne k
    obtain ⟨_,b⟩ := M.borel k j hj
    let e : DirectSum ℕ (TGroup k j) ≃ₗ[ℚ] (M.obj k).H (-j) :=
      { (S.symbol_splitting M u j).equiv with
        map_smul' := fun r x => map_rat_smul (S.symbol_splitting M u j).equiv r x }
    exact ⟨Module.Finite.equiv e.symm,e.finrank_eq.le.trans b⟩

end OAI.NumberTheory.Transcendence.MixedTate.DAK
