module

public import OAI.NumberTheory.Langlands.ED.StrictGauge
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.DiffusePencil
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AllowLoop
import OAI.NumberTheory.Langlands.FreshArrow
import OAI.NumberTheory.Langlands.ED.Scalar.GenericTarget
import OAI.NumberTheory.Langlands.ED.Pairing
import OAI.NumberTheory.Langlands.ED.PencilPath
import OAI.NumberTheory.Langlands.ED.RowLaws
import OAI.NumberTheory.Langlands.StrictPoint
import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-! # Diffuse parameter in step pencils -/

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable [HaveDiffuse] {C : Ac.{0}} [Abel C] [Measured C] [Tensor C] [TensorMeasured C]
variable {L : C} {t : Mor L L}

/-- Step iso after a diffuse spectator. Only need arbitrarily many further
steps, with each pair jointly monic and pencil commutation. -/
public theorem diffuse_step (ht : t.Diffuse)
    {ι : Type*} (X : ι → C) (n : ι → ι) (a b : (i : ι) → Mor (X i) (X (n i)))
    (hm : ∀ i, (bip.lift (a i) (b i)).Monic)
    (hc : ∀ i, a i ≫ₐ b (n i) = b i ≫ₐ a (n i))
    (i) (he : len C (X i) = len C (X (n i))) :
    ((a i ▷ₐ L) + b i ⊗ₐ t).IsIso := by
  let w : ℕ → ι := Nat.rec i (fun _ => n)
  let s (j : ℕ) (u : Fin 2) : Mor (X (w j)) (X (w (j+1))) :=
    if u = 0 then a (w j) else b (w j)
  have hs (j) : JointMono (s j) := by
    intro x hx
    have ha : a (w j) x = 0 := hx 0
    have hb : b (w j) x = 0 := hx 1
    apply hm (w j)
    simp [ha,hb]

  have h := pencil_monic ht (X ∘ w) s hs (by
    intro j u v
    fin_cases u <;> fin_cases v
    · rfl
    · exact hc _
    · exact (hc _).symm
    · rfl)
  rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h
  have hh : ((a i ▷ₐ L) + b i ⊗ₐ t).Monic := h
  apply hh.isIso
  apply (len_faithful C).epic_of_rk
  rw [(len C).rk_monic hh, len_tObj, len_tObj, he]

public theorem diffuse_step_map {D : Ac} [Tensor D] (F : TFun D C)
    {L : D} {t : Mor L L} (ht : (F.map t).Diffuse)
    {ι : Type*} (X : ι → D) (n : ι → ι) (a b : (i : ι) → Mor (X i) (X (n i)))
    (hm : ∀ i, (bip.lift (F.map (a i)) (F.map (b i))).Monic)
    (hc : ∀ i, a i ≫ₐ b (n i) = b i ≫ₐ a (n i))
    (i) (he : len C (F (X i)) = len C (F (X (n i)))) :
    (F.map ((a i ▷ₐ L) + b i ⊗ₐ t)).IsIso := by
  have h := diffuse_step ht (fun j => F (X j)) n _ _ hm
    (fun j => by rw [← AF.map_seq, ← AF.map_seq, hc]) i he
  have h' := (F.mul (X i) L).inv_isIso.seq (h.seq (F.mul (X (n i)) L).hom_isIso)
  rw [Mor.add_seq, ← F.map_aid, F.mul_nat, F.mul_nat, ← Mor.seq_add, IsoA.inv_hom_seq,
    ← AF.map_add] at h'
  exact h'

end OAI.NumberTheory.Langlands

/-!
# Strict pivots
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Scalar
open ArithmeticIntersections FundamentalCurve Division
open scoped Ac

open Laws

variable [Division] [Laws] [PencilExtension.{0}] [HaveDiffuse] {R : Arith}
variable {s : Scalar R} {d : Type} [Fintype d] {A : Diagram d R.B}

set_option backward.isDefEq.respectTransparency.types false in
/-- The pivot has strict generic inverse, for a diffuse integral spectator. -/
public theorem Horizontal.strict_pivot (ha : s.Horizontal A) (hs : s.Valid)
    {Z : R.B} {t : Mor Z Z} (ht : t.Diffuse) (W x) :
    ∃ e, Arith.Bundle.StrictIso (A W ⊗ₒ Z) (A (W + twice x) ⊗ₒ Z) e ∧
      e.hom = R.gen.map ((A.map (sqS W x) ▷ₐ Z) + A.map (sqT W x) ⊗ₐ t) := by
  apply Arith.Bundle.Strict.exists_iso_of_spec (Arith.Bundle.strict_map ..)
  intro y
  rw [y.rep.specMap]
  let F := R.objT.seq y.rep.F
  have (X : R.B) : Arith.IsBundle (R.obj X) := by
    change Arith.IsBundle (Arith.Bundle.obj X)
    infer_instance
  apply diffuse_step_map F (preserves_diffuse F ht) A.obj (· + twice x)
    (fun W => A.map (sqS W x)) (fun W => A.map (sqT W x)) ?_ ?_
  · change len _ (y.rep.F (R.obj _)) = len _ (y.rep.F (R.obj _))
    simp only [y.rep.rank_bundle, rk_obj]
    rw [ha.rank hs W, ha.rank hs (W + twice x)]
  · intro i
    have hf : SendsShort s.target F.toAF := by
      intro X Y Z f g h
      exact y.rep.short (X := R.obj X) (Y := R.obj Y) (Z := R.obj Z) h
    exact (ha.pencil.sq_short hs.effective Upper.univ hf (Set.mem_univ i) x).monic
  · intro i
    rw [← ha.pencil.comp trivial trivial trivial, ← ha.pencil.comp trivial trivial trivial]
    exact congrArg _ (symbol_injective (by
      simp only [symbol_comp, symbol_sqS, symbol_sqT]
      rw [mul_comm]))

public theorem Valid.strictFraming (hs : s.Valid) {k : Type} [Field k] [Algebra K0 k]
    {u : k →+* R.k} (he : ∀ a, R.kEnd (u (algebraMap K0 k a)) = s a) :
    s.StrictFraming u := by
  intro d _ A ha Z t ht X i hi
  choose step hok hp using ha.strict_pivot hs ht
  let D := A.post (tRight Z)
  have hd : IsPencil s.target Set.univ D := ((ha.family hs).spect Z).pencil
  let p : Pivoting (D.post R.gen) :=
   { z := fun W => R.gen.map (A W ◁ₐ t)
     step := step
     natural := by
      intro W V a
      change _ ≫ₐ R.gen.map (A.map a ▷ₐ Z) = R.gen.map (A.map a ▷ₐ Z) ≫ₐ _
      rw [← AF.map_seq, ← AF.map_seq, wl_seq_wr, wr_seq_wl]
     pivot := fun W x => by
      rw [hp, AF.map_add, ← wl_seq_wr _ t, AF.map_seq]
      rfl
     map_comp := by
      intro W V U a b
      change R.gen.map (D.map _) = _
      rw [hd.comp trivial trivial trivial, AF.map_seq]; rfl }
  have hs' (a : K0) :
      R.genericScalar u (algebraMap K0 k a) _ =
      R.gen.map (D.map (a • Division.id 0)) := by
    rw [Arith.genericScalar, he, hd.scalar 0 trivial, s.preserves_gen.linear]; rfl
  have hi' : R.strictClass.Both (D 0) X i := ⟨hi.hom, hi.inv⟩
  obtain ⟨g,B,ρ,x,e,hg,hr,hi,hb,hz⟩ := p.allow_loop u (fun W => hd.id W trivial)
    (fun a b => hd.add trivial trivial a b) hs'
    (fun _ => Arith.Bundle.strict_map ..) (fun W x => (hok W x).inv) hi'
  exact ⟨g,B,ρ,x,e,(fun W => ⟨(hg W).1,(hg W).2⟩),hr,hi,hb,hz⟩

end OAI.NumberTheory.Langlands.ED.Scalar
