module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RDefs
public import OAI.NumberTheory.Transcendence.Shared.IsPoly
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VShift

/-!
# Polynomial dependence in orbit calculations

Gram determinants, numerators etc. on polynomial families of frames,
in particular with nilpotent orbit translations.
Use `OAI.NumberTheory.Transcendence.Shared.IsPoly` and operator matrix norms.
-/

@[expose] public noncomputable section

open Asymptotics Matrix Filter Topology
open scoped Matrix.Norms.Operator

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

variable {n : Type} [DecidableEq n] [Fintype n] {B : Pairing n}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [DecidableEq n] in
lemma isPoly_mat {g : E → Mat n} :
    IsPoly ℝ g ↔ ∀ i j, IsPoly ℝ (fun x => g x i j) := by
  let L : Mat n ≃ₗ[ℝ] (n → n → ℂ) := Matrix.ofLinearEquiv .. |>.symm
  constructor
  · intro h i j
    exact (((IsPoly.linearEquiv L).comp h).apply i).apply j
  · intro h
    exact (IsPoly.linearEquiv L.symm).comp (IsPoly.pi fun i => IsPoly.pi (h i))

lemma isPoly_matDet {g : E → Mat n} (hg : IsPoly ℝ g) :
    IsPoly ℝ (fun x => (g x).det) :=
  -- Transfer with no need to repeat the determinant calculation.
  open scoped Matrix.Norms.Elementwise in
  IsPoly.det.comp (IsPoly.matrix_iff.mpr (isPoly_mat.mp hg))

omit [DecidableEq n] in
lemma isPoly_matConj {g : E → Mat n} (hg : IsPoly ℝ g) :
    IsPoly ℝ (fun x => (g x)ᴴ) :=
  isPoly_mat.mpr fun i j => IsPoly.star (isPoly_mat.mp hg j i)

omit [DecidableEq n] in
lemma isPoly_matVec {g : E → Mat n} (hg : IsPoly ℝ g)
    {v : E → n → ℂ} (hv : IsPoly ℝ v) :
    IsPoly ℝ (fun x => (g x) *ᵥ (v x)) :=
  IsPoly.mulVec (IsPoly.matrix_iff.mpr (isPoly_mat.mp hg)) hv

lemma isPoly_matAdj {g : E → Mat n} (hg : IsPoly ℝ g) :
    IsPoly ℝ (fun x => (g x).adjugate) := by
  refine isPoly_mat.mpr fun i j => ?_
  simp_rw [adjugate_apply]
  refine isPoly_matDet (isPoly_mat.mpr fun k l => ?_)
  by_cases h : k = j
  · simp only [h, updateRow_self]
    exact IsPoly.const
  · simp only [updateRow_ne h]
    exact isPoly_mat.mp hg k l

variable {r : Type} [Fintype r] {N : r → Mat n}

omit [DecidableEq n] in
lemma isPoly_pencil (N : r → Mat n) : IsPoly ℝ (pencil N) :=
  IsPoly.clm ((pencilL N).restrictScalars ℝ)

lemma Pairing.Logs.isPoly_shift (h : B.Logs N) : IsPoly ℝ (shift N) := by
  change IsPoly ℝ (fun z => shift N z)
  simp_rw [h.shift_eq_sum]
  exact IsPoly.sum fun k _ => IsPoly.const.smul ((isPoly_pencil N).pow k)

omit [DecidableEq n] in
lemma isPoly_lin (N : r → Mat n) : IsPoly ℝ (lin N) :=
  (isPoly_pencil N).comp <| IsPoly.pi fun i => IsPoly.complex_ofReal.comp (IsPoly.eval i)

lemma isPoly_imVec : IsPoly ℝ (imVec (r := r)) :=
  IsPoly.pi fun i => IsPoly.const.mul (IsPoly.complex_ofReal.comp (IsPoly.eval i))

namespace Fr

structure Poly (f : E → Fr n) : Prop where
  r (p : ℤ) : IsPoly ℝ (fun x => (f x).r p)
  g : IsPoly ℝ (fun x => (f x).g)

namespace Poly

variable {f : E → Fr n}

omit [DecidableEq n] in
lemma const (f : Fr n) : Poly (fun _ : E => f) := ⟨fun _ => IsPoly.const, IsPoly.const⟩

lemma act (hf : Poly f) {g : E → Mat n} (hg : IsPoly ℝ g) :
    Poly (fun x => (f x).act (g x)) := ⟨hf.r, hg.mul hf.g⟩

lemma atY (hf : Poly f) (h : B.Logs N) {y : E → r → ℝ} (hy : IsPoly ℝ y) :
    Poly (fun x => (f x).atY N (y x)) := hf.act (h.isPoly_shift.comp (isPoly_imVec.comp hy))

lemma columns (hf : Poly f) (p : ℤ) : IsPoly ℝ (fun x => (f x).columns p) :=
  hf.g.mul (hf.r p)

variable (B)

lemma gram (hf : Poly f) (p : ℤ) : IsPoly ℝ (fun x => (f x).gram B p) :=
  (((isPoly_matConj (hf.columns p)).mul IsPoly.const).mul (hf.columns p)).add
    ((isPoly_matConj (IsPoly.const.sub (hf.r p))).mul (IsPoly.const.sub (hf.r p)))

lemma den (hf : Poly f) : IsPoly ℝ (fun x => (f x).den B) :=
  IsPoly.prod fun _ _ => isPoly_matDet (hf.gram B _)

lemma pNum (hf : Poly f) (p : ℤ) : IsPoly ℝ (fun x => (f x).pNum B p) :=
  (IsPoly.prod fun _ _ => isPoly_matDet (hf.gram B _)).smul
    ((((hf.columns p).mul (isPoly_matAdj (hf.gram B p))).mul
      (isPoly_matConj (hf.columns p))).mul IsPoly.const)

lemma aNum (hf : Poly f) : IsPoly ℝ (fun x => (f x).aNum B) :=
  IsPoly.sum fun _ _ => IsPoly.const.smul ((hf.pNum B _).sub (hf.pNum B _))

lemma hNum (hf : Poly f) : IsPoly ℝ (fun x => (f x).hNum B) :=
  IsPoly.const.mul <| IsPoly.sum fun _ _ => IsPoly.const.smul ((hf.pNum B _).sub (hf.pNum B _))

end Poly
end Fr
end OAI.NumberTheory.Transcendence.MumfordTate.Spec
