module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactBoth
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactRestrict

/-!
# Direct sums of ribbons
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)


namespace Ribbon

variable {B : L.Base} {I : Type} [Fintype I]
  {F T : I → Type}
  [∀ i, Fintype (F i)] [∀ i, Fintype (T i)]

open scoped Matrix.Norms.Elementwise in
lemma both_hasD {A A' : ∀ i, Route B → Matrix (F i ⊕ T i) (F i ⊕ T i) ℂ}
    (h : ∀ i, HasD (A i) (A' i)) :
    HasD (fun r => bothMatrix (fun i => A i r)) (fun r => bothMatrix (fun i => A' i r)) := by
  intro r
  exact HasDerivAt.fun_sum (A := fun i z => inBoth _ _ _ i * A i (r.near z) * outBoth _ _ _ i)
    (fun i _ => ((h i).rect_left _).rect_right _ r)

variable [DecidableEq I] [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (T i)]
  (R : ∀ i, Ribbon B (T i) (F i) Unit)

def gather : Ribbon B (Sigma T) (Sigma F) I where
  toFront := .gather (fun i => (R i).toFront)
  P r := glBoth (fun i => (R i).P r)
  N := bothMatrix (fun i => (R i).N)

lemma gather_period (r) :
    ((gather R).P r).val = bothMatrix (fun i => ((R i).P r).val) := rfl

lemma gather_out (i) :
    Sync (gather R).E (R i).E (outBoth F T ℤ i) (outBoth F T ℚ i) := by
  intro r
  dsimp only [E]
  rw [out_map,out_map,gather_period,out_both]

lemma gather_in (i) :
    Sync (R i).E (gather R).E (inBoth F T ℤ i) (inBoth F T ℚ i) := by
  intro r
  dsimp only [E]
  rw [in_map,in_map,gather_period,both_in]

lemma gather_read (i) :
    (gather R).read i = (R i).read () ᵥ* outBoth F T ℤ i := rfl

lemma gather_pad (i) :
    (gather R).pad i = (inBoth F T ℤ i).map ic *ᵥ (R i).pad () := by
  rw [in_map, Front.pad_eq, Front.pad_eq, mulVec_mulVec, inBoth, ← msq_matInl,
    ← mulVec_mulVec]
  dsimp only [Front.writeC,gather,Front.gather]
  rw [cast_mulVec, blockIn_map, ← mulVec_smul]

variable {R} {Ω : ∀ i, GL (T i) ℂ}

section
variable (h : ∀ i, (R i).Shape (Ω i))
include h

lemma gather_travels : (gather R).E.Travels := by
  intro p r
  dsimp only [E]
  rw [gather_period,gather_period]
  dsimp only [gather,Front.gather]
  rw [both_map,both_mul]
  exact congrArg _ (funext fun i => (h i).travels p r)

lemma gather_runs : (gather R).E.Runs (finiteConn B (gather R).N) := by
  refine (both_hasD (fun i => (h i).runs)).replace (fun r => rfl) (fun r => ?_)
  dsimp only [finiteConn,Route.conn,conn,E]
  rw [gather_period]
  dsimp only [gather]
  rw [both_map,both_smul,both_mul,both_neg]

lemma gather_spans : (gather R).Spans where
  ne i := by
    intro hi
    rw [← vecMul_inl, gather_read, vecMul_vecMul, outBoth, ← msq_matInl, ← vecMul_vecMul,
      vecMul_inl] at hi
    apply (h i).spans.ne ()
    rw [← vecMul_one ((R i).read () ∘ Sum.inl), ← blockOut_blockIn (R := ℤ) (m := F) (i := i),
      ← vecMul_vecMul, hi, zero_vecMul]
  readers := by
    apply top_unique
    intro v _
    rw [← vecMul_one v, ← sum_in_out, vecMul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← vecMul_vecMul, ← out_map i iq]
    refine move_mem (h i).spans.readers ((outBoth F T ℤ i).map iq).vecMulLinear ?_ _
    exact fun ⟨_,p⟩ => Submodule.subset_span ⟨(i,p),
      (gather_out R i).readMove (gather_read R i) (gather_travels h) (h i).travels p⟩
  writers := by
    apply top_unique
    intro v _
    rw [← sum_blockIn_mulVec v]
    refine Submodule.sum_mem _ fun i _ =>
      move_mem (h i).spans.writers (blockIn F ℂ i).mulVecLin ?_ _
    exact fun ⟨_,p⟩ => Submodule.subset_span ⟨(i,p),
      (gather_in R i).writeMove (gather_pad R i) (h i).travels (gather_travels h)
        (c := blockIn F ℂ i) (by rw [in_map]; exact msq_matFst ..) p⟩

lemma gather_shape (e : ∀ i, (R i).basis = 1) :
    (gather R).Shape (glBlock Ω) where
  travels := gather_travels h
  runs := gather_runs h
  quotient := quotient_iff.mpr (by
    intro r
    rw [gather_period, show (gather R).basis = 1 from rfl, posed, map_one, mul_one, glBlock_val]
    refine blockOut_ext fun i => ?_
    have sq : matSnd (F i) (T i) ℂ * outBoth F T ℂ i =
        blockOut T ℂ i * matSnd _ _ _ := msq_matSnd ..
    rw [← Matrix.mul_assoc, ← sq, Matrix.mul_assoc, out_both, ← Matrix.mul_assoc, (h i).snd,
      e, posed, map_one, mul_one, Matrix.mul_assoc, sq]
    rw [← Matrix.mul_assoc (blockOut T ℂ i), blockOut_blockDiagonal', Matrix.mul_assoc])
  spans := gather_spans h
  reader i := by
    obtain ⟨_, t⟩ := (h i).reader ()
    exact ⟨_, (t.vecMul _).congr fun r => ((gather_out R i).reader (gather_read R i) r).symm⟩
  writer i := by
    obtain ⟨_, t⟩ := (h i).writer ()
    exact ⟨_, (t.mulVec _).congr fun r => ((gather_in R i).writer (gather_pad R i) r).symm⟩

end

lemma gather_hosted (h : ∀ i, (R i).Hosted) :
    (gather R).Hosted := by
  choose D f hf using h
  choose g gb gd using fun i => (hf i).split
  let u (i) : Strand B (Sigma F ⊕ Sigma T) (F i ⊕ T i) :=
    ⟨outBoth F T _ i, outBoth F T _ i⟩
  let v (i) : Strand B (F i ⊕ T i) (Sigma F ⊕ Sigma T) :=
    ⟨inBoth F T _ i, inBoth F T _ i⟩
  refine ⟨fun i => D i (), fun i => (f i ()).comp (u i), fun i => (hf i).ok (), fun i =>
    ((hf i).embed ()).comp ?_, ⟨fun i => (v i).comp (g i ()), ?_, ?_⟩, fun i => ?_⟩
  · simpa only [out_map] using sync_iff.mp (gather_out R i)
  · rw [← sum_in_out]
    refine Finset.sum_congr rfl fun i _ => ?_
    have l := gb i
    rw [Fintype.sum_unique] at l
    dsimp only [u,v,Strand.comp]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (g i ()).b, l, Matrix.one_mul]
  · rw [← sum_in_out]
    refine Finset.sum_congr rfl fun i _ => ?_
    have l := gd i
    rw [Fintype.sum_unique] at l
    dsimp only [u,v,Strand.comp]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (g i ()).d, l, Matrix.one_mul]
  · rw [gather_read, (hf i).reader, vecMul_vecMul]
    rfl

lemma gather_ready (h : ∀ i, (R i).Ready (Ω i))
    (e : ∀ i, (R i).basis = 1) :
    (gather R).Ready (glBlock Ω) where
  toShape := gather_shape (fun i => (h i).toShape) e
  nil := by
    dsimp only [cuspRes, gather]
    rw [both_map]
    exact both_nil _ fun i => (h i).nil
  hosts := gather_hosted (fun i => (h i).hosts)

end Ribbon

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
