module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactKernel
public import OAI.NumberTheory.Transcendence.MumfordTate.L.CuspDisk
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Horizontal sections and cusp invariance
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


variable {B : L.Base} {n m F I : Type}

section
variable {R S : Type*} [CommRing R] [CommRing S]

lemma cast_vecMul [Fintype n] (f : R →+* S) (v : n → R) (A : Matrix n m R) :
    f ∘ (v ᵥ* A) = (f ∘ v) ᵥ* A.map f :=
  funext (f.map_vecMul A v)

lemma cast_mulVec [Fintype m] (f : R →+* S) (A : Matrix n m R) (v : m → R) :
    f ∘ (A *ᵥ v) = A.map f *ᵥ f ∘ v :=
  funext (f.map_mulVec A v)

end

lemma Taylor.after_cusp {f : Route B → n → ℂ} {s : n → PowerSeries ℚ}
    (h : Taylor f s) (p : Path B.anchor B.anchor) (hp : B.InCusp p) :
    ∃ r, f (pre (.mk p) r) = f r := by
  obtain ⟨d,hd,hm⟩ := h.matches_cusp
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hd B.cuspR_pos)
  rw [lt_min_iff] at ht'
  have nt : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht]
  let x : B.plane := ⟨t,B.plane_of_cusp (by rwa [nt]) (by rw [nt]; exact ht'.2.le)⟩
  obtain ⟨q,hq⟩ := L.Base.exists_inCusp (x := x) (nt.trans_lt ht'.2)
  specialize hm x (nt.trans_lt ht'.1)
  exact ⟨⟨_,.mk q⟩,funext fun i => (hm _ (hp.trans hq) i).unique (hm q hq i)⟩

variable [Fintype n] [DecidableEq n] [Fintype F] [DecidableEq F]

lemma Front.pad_eq (M : Front B n F I) (i) :
    M.pad i = matInl F n ℂ *ᵥ M.writeC i :=
  (matInl_mulVec _).symm

lemma Front.pad_snd (M : Front B n F I) (i) :
    matSnd F n ℂ *ᵥ M.pad i = 0 := by
  rw [M.pad_eq, mulVec_mulVec, matSnd_mul_matInl, zero_mulVec]

namespace Ribbon

variable {R : Ribbon B n F I} {Ω : GL n ℂ}

lemma reader_vecMul (R : Ribbon B n F I) (i r) :
    R.reader i r ᵥ* (R.P r).val = R.readC i := by
  rw [reader, vecMul_vecMul, Units.inv_mul, vecMul_one]

lemma Shape.travel (h : R.Shape Ω) (p r) :
    (R.P (pre p r)).val = (R.P r).val * (R.mon p).map ic := h.travels p r

lemma Shape.fixed (h : R.Shape Ω) : R.CuspFixed := by
  constructor
  · intro p hp i
    obtain ⟨_,hs⟩ := h.reader i
    obtain ⟨r,he⟩ := hs.after_cusp p hp
    apply Function.Injective.comp_left (FaithfulSMul.algebraMap_injective ℤ ℂ)
    simp only [cast_vecMul]
    change R.readC i ᵥ* _ = R.readC i
    conv_lhs => rw [← reader_vecMul R i r, vecMul_vecMul, ← h.travel, ← he, reader_vecMul]
  intro p hp i
  obtain ⟨_,hs⟩ := h.writer i
  obtain ⟨r,he⟩ := hs.after_cusp p hp
  apply minj_gl (R.P r)
  rwa [mulVec_mulVec, ← h.travel]

lemma Shape.writer_snd (h : R.Shape Ω) (i r) :
    matSnd F n ℂ *ᵥ R.writer i r = 0 := by
  rw [Ribbon.writer, mulVec_mulVec, h.snd, ← mulVec_mulVec, Front.pad_snd, mulVec_zero]

lemma Shape.sections (h : R.Shape Ω) : R.HorizontalSections := by
  constructor
  · intro i r
    rw [← matSnd_mulVec]
    exact h.writer_snd ..
  · intro i r
    dsimp only [Ribbon.reader]
    rw [vecMul_vecMul, hasDerivAt_pi]
    intro j
    exact HasDerivAt.fun_sum (A := fun k z =>
      R.readC i k * (R.P (r.near z))⁻¹.val k j)
      (fun k _ => (HasD.matrix.mp h.runs.inv k j r).const_mul _)
  intro i r
  dsimp only [Ribbon.writer]
  rw [mulVec_mulVec, ← neg_mulVec, hasDerivAt_pi]
  intro j
  exact HasDerivAt.fun_sum (A := fun k z =>
    (R.P (r.near z)).val j k * R.pad i k)
    (fun k _ => (HasD.matrix.mp h.runs.hasD j k r).mul_const _)

end Ribbon
end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
