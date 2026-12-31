module

public import OAI.NumberTheory.Langlands.RepeatGate
public import OAI.NumberTheory.Langlands.MatIso.MatIsoOps
import OAI.NumberTheory.Langlands.FiniteArrowSums
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.AcReassociation

/-! Coherence of the repetition operation. -/

noncomputable section

@[expose] public section
namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] [Rows C]
variable {I J K L : Type*}
variable [Finite I] [Nonempty I] [Finite J] [Nonempty J]
variable [Finite K] [Nonempty K] [Finite L] [Nonempty L]

namespace Row

variable (A : Row C)

def inc (i : I) : Mor A.obj (A.reps I).obj :=
  (A.repData I).incl i

theorem inc_ext {D : C} {f g : Mor (A.reps I).obj D}
    (h : ∀ i, A.inc i ≫ₐ f = A.inc i ≫ₐ g) : f = g :=
  (A.repData I).ext_out h

theorem inc_iso (i : I) :
    A.inc i ≫ₐ (A.repsIso I).hom = bipro.incl (fun _ ↦ A.obj) i :=
  (A.repData I).incl_iso_hom i

theorem incl_iso_inv (i : I) :
    bipro.incl (fun _ ↦ A.obj) i ≫ₐ (A.repsIso I).inv = A.inc i :=
  (A.repData I).incl_iso_inv i

theorem inc_flat_inv (i : I) (j : J) :
    A.inc (i,j) ≫ₐ (A.repsFlat I J).inv = A.inc j ≫ₐ (A.reps J).inc i := by
  simp [repsFlat, raₐ% inc_iso, raₐ% bipro.incl_flattenProd_inv, incl_iso_inv,
    raₐ% incl_iso_inv]

theorem inc_mul_inv (i : I) :
    A.inc i ≫ₐ (A.repsMul I).inv =
      (tLUnit A.obj).inv ≫ₐ (1 : Row C).inc i ▷ₐ A.obj := by
  simp [repsMul, IsoA.tensor, raₐ% inc_iso]
  erw [AF.incl_biproIso_inv_seq (tRight A.obj) (fun _ ↦ (1 : Row C).obj) i,
    ← wr_seq _ _ A.obj, incl_iso_inv]

theorem inc_flat (i : I) (j : J) :
    A.inc j ≫ₐ (A.reps J).inc i ≫ₐ (A.repsFlat I J).hom = A.inc (i,j) := by
  rw [← Mor.seq_assoc, ← inc_flat_inv, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

variable [QLinear C]

theorem inc_gate (g : MatIso I J) (i : I) :
    A.inc i ≫ₐ (A.gate g).hom = ∑ᶠ j, g.mat j i • A.inc j := by
  let := Fintype.ofFinite J
  simp only [gate, IsoA.trans_hom, MatIso.iso_hom, IsoA.symm_hom,
    raₐ% inc_iso]
  rw [finsum_eq_sum_of_fintype, ← bipro.desc_eta (A.repsIso J).inv, bipro.scalar_desc,
    bipro.incl_desc]
  simp only [incl_iso_inv]

theorem inc_gate_eqv (g : I ≃ J) (i : I) :
    A.inc i ≫ₐ (A.gate (.ofEquiv g)).hom = A.inc (g i) := by
  classical
  let := Fintype.ofFinite J
  simp [inc_gate, finsum_eq_sum_of_fintype, MatIso.mat_ofEquiv_apply, ite_smul]

theorem gate_refl (I : Type*) [Finite I] [Nonempty I] :
    A.gate (.refl I) = Row.Iso.refl _ := by
  apply Row.Iso.ext_iso
  simp [gate]

theorem gate_trans (g : MatIso I J) (h : MatIso J K) :
    A.gate (g.trans h) = (A.gate g).trans (A.gate h) := by
  apply Row.Iso.ext
  simp [gate, MatIso.iso_trans]

end Row

open Row

theorem Row.pre_inc_mul_inv (A : Row C) (i : I) {X : C} (f : Mor X A.obj) :
    f ≫ₐ A.inc i ≫ₐ (A.repsMul I).inv =
      (tLUnit X).inv ≫ₐ (1 : Row C).inc i ⊗ₐ f := by
  erw [inc_mul_inv, raₐ% tLUnit_inv_nat, wl_seq_wr]

namespace LMS

open CategoryTheory.Langlands

variable {tight : Bool} (S : LMS C tight) {A B : Row C}

section
variable [QLinear C]

omit [Rows C] [Nonempty J] in
private theorem expand {X Y Z W : C} (q : J → ℚ) (f : J → Mor X Y) (g : Mor Z W) :
    (∑ᶠ j, q j • f j) ⊗ₐ g = ∑ᶠ j, q j • (f j ⊗ₐ g) := by
  rw [← wl_seq_wr]
  change X ◁ₐ g ≫ₐ (tRight W).map .. = _
  rw [AF.map_finsum, Mor.seq_finsum]
  refine finsum_congr fun j ↦ ?_
  rw [AF.map_qsmul, Mor.seq_qsmul, ← wl_seq_wr (f j)]
  rfl

theorem act_rep (x : S A) (g : MatIso I J) (e : A.Iso B)
    (d : (A.reps I).Iso (B.reps J))
    (h : ∀ i, A.inc i ≫ₐ d.hom = ∑ᶠ j, g.mat j i • (e.hom ≫ₐ B.inc j)) :
    S.act d (S.rep I x) = S.rep J (S.act e x) := by
  have m : d.trans (B.repsMul J).symm =
      (A.repsMul I).symm.trans (((1 : Row C).gate g).mul e) := by
    apply Row.Iso.ext
    apply A.inc_ext
    intro i
    simp only [Iso.trans_toIsoA, Iso.symm_toIsoA, Iso.mul, IsoA.tensor,
      IsoA.trans_hom, IsoA.symm_hom]
    rw [raₐ% h, Mor.finsum_seq]
    simp only [Mor.qsmul_seq, Mor.seq_assoc]
    erw [raₐ% inc_mul_inv, tMap_seq_tMap, inc_gate, Mor.aid_seq, expand, Mor.seq_finsum]
    refine finsum_congr fun j ↦ ?_
    erw [pre_inc_mul_inv, Mor.seq_qsmul]
  apply S.act_injective (B.repsMul J).symm
  rw [← S.act_trans, m, S.act_trans]
  simp only [rep, S.act_symm_act, S.act_mul, S.act_zero]

theorem gate_rep (g : MatIso I J) (x : S A) :
    S.gate g (S.rep I x) = S.rep J x := by
  simpa only [gate, act_refl] using
    (S.act_rep x g (.refl A) (A.gate g) (by simp [inc_gate]))

theorem inc_tile_gate (A : Row C) (g : MatIso I K) (h : MatIso J L) (i : I) :
    (A.reps J).inc i ≫ₐ (A.repsFlat I J).hom ≫ₐ (A.gate (g.kronecker h)).hom ≫ₐ
        (A.repsFlat K L).inv =
      ∑ᶠ k, g.mat k i • ((A.gate h).hom ≫ₐ (A.reps L).inc k) := by
  apply A.inc_ext
  intro j
  rw [raₐ% inc_flat, raₐ% inc_gate, Mor.finsum_seq, Mor.seq_finsum]
  simp only [Mor.seq_qsmul, raₐ% inc_gate, Mor.finsum_seq, Mor.qsmul_seq]
  let := Fintype.ofFinite K
  let := Fintype.ofFinite L
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, Finset.smul_sum,
    MatIso.mat_kronecker_apply, inc_flat_inv, smul_smul]

theorem gate_tile (g : MatIso I K) (h : MatIso J L) (x : S (A.reps J)) :
    S.gate (g.kronecker h) (S.tile I x) = S.tile K (S.gate h x) := by
  unfold gate tile
  apply S.act_injective (A.repsFlat K L).symm
  rw [S.act_symm_act, ← S.act_trans, ← S.act_trans]
  exact S.act_rep x g _ _ (inc_tile_gate A g h)

end

section

omit [Rows C] in
private theorem unite {X Y A : C} (u : Mor (tUnit C) X) (v : Mor (tUnit C) Y) :
    (((tLUnit (tUnit C)).inv ≫ₐ u ⊗ₐ v) ▷ₐ A) ≫ₐ (tAssoc X Y A).hom =
      u ⊗ₐ ((tLUnit A).inv ≫ₐ v ▷ₐ A) := by
  have m : ((tLUnit (tUnit C)).inv ▷ₐ A) ≫ₐ (tAssoc _ _ _).hom =
      (tUnit C) ◁ₐ (tLUnit A).inv := by
    rw [tLUnit_tUnit]
    let e := (IsoA.refl (tUnit C)).tensor (tLUnit A)
    apply e.hom_isIso.cancel_right.mp
    change _ ≫ₐ ((tUnit C) ◁ₐ (tLUnit A).hom) = _ ≫ₐ ((tUnit C) ◁ₐ (tLUnit A).hom)
    simp [tTriangle, tMap_seq_tMap]
  rw [wr_seq, Mor.seq_assoc, tAssoc_nat, ← Mor.seq_assoc, m, tMap_seq_tMap, Mor.aid_seq]

theorem tile_rep (I : Type*) [Finite I] [Nonempty I] (x : S A) (J : Type*)
    [Finite J] [Nonempty J] :
    S.tile I (S.rep J x) = S.rep (I × J) x := by
  let U := (1 : Row C)
  let d := (U.repsFlat I J).symm.trans ((U.reps J).repsMul I).symm
  have coh : (A.repsFlat I J).symm.trans
      (((A.reps J).repsMul I).symm.trans
        ((Iso.refl _).mul (A.repsMul J).symm)) =
      (A.repsMul (I × J)).symm.trans
        ((d.mul (.refl A)).trans (.mulAssoc ..)) := by
    apply Row.Iso.ext
    apply A.inc_ext
    rintro ⟨i,j⟩
    simp only [Iso.trans_toIsoA, Iso.symm_toIsoA, Iso.mul, Iso.refl_toIsoA, d,
      Iso.mulAssoc, IsoA.tensor, IsoA.trans_hom, IsoA.symm_hom, IsoA.refl_hom]
    rw [raₐ% inc_flat_inv, raₐ% pre_inc_mul_inv, raₐ% inc_mul_inv]
    erw [tMap_seq_tMap, inc_mul_inv, Mor.seq_aid]
    erw [raₐ% tMap_seq_tMap, raₐ% inc_flat_inv, pre_inc_mul_inv,
      Mor.seq_aid, unite]
  apply S.act_injective ((A.repsFlat I J).symm.trans
      (((A.reps J).repsMul I).symm.trans
        ((Iso.refl _).mul (A.repsMul J).symm)))
  conv_rhs => rw [coh]
  simp only [act_trans, tile, rep, act_symm_act, act_mul, act_zero, act_refl]
  rw [← S.mul_zero_zero (U.reps I) (U.reps J), S.act_mulAssoc]

end

variable [QLinear C]

theorem act_rep_index (x : S A) (e : A.Iso B) (d : (A.reps I).Iso (B.reps I))
    (h : ∀ i, A.inc i ≫ₐ d.hom = e.hom ≫ₐ B.inc i) :
    S.act d (S.rep I x) = S.rep I (S.act e x) := by
  classical
  let := Fintype.ofFinite I
  exact S.act_rep x (.refl _) e d (by simp [h, MatIso.mat_refl, Matrix.one_apply,
    ite_smul, finsum_eq_sum_of_fintype])

theorem tile_tile (I J : Type*) [Finite I] [Nonempty I] [Finite J] [Nonempty J]
    (x : S (A.reps K)) :
    S.tile I (S.tile J x) =
      S.gate (.ofEquiv (Equiv.prodAssoc I J K)) (S.tile (I × J) x) := by
  rw [gate, tile, tile, tile, ← S.tile_rep, tile]
  apply S.act_injective (A.repsFlat I (J × K)).symm
  rw [S.act_symm_act]
  symm
  rw [← S.act_trans, ← S.act_trans, ← S.act_trans]
  apply S.act_rep_index
  intro i
  simp only [Iso.trans_toIsoA, Iso.symm_toIsoA, IsoA.trans_hom, IsoA.symm_hom]
  apply (A.reps K).inc_ext
  intro j
  apply A.inc_ext
  intro k
  rw [raₐ% inc_flat, raₐ% inc_flat, raₐ% inc_gate_eqv]
  rw [Equiv.prodAssoc_apply, inc_flat_inv, raₐ% inc_flat]

end LMS

end OAI.NumberTheory.Langlands
