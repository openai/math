module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactLiftable
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSatellite

/-!
# Duals, quotients, constants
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


open AlgebraicGeometry MeasureET ArithKit Site Deep

local notation "ih" => algebraMap ℤ ZHat

variable {B : L.Base} {pp : PP}
  {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {K : IntermediateField ℚ ℂ} [NumberField K]
  {J : Journey B m} {J' : Journey B n}
  {A : Lift B m} {D : Lift B n}

def Lift.dual (A : Lift B m) : Lift B m where
  rho := glDual.comp A.rho
  fiber K _ r hx := (A.fiber K r hx).dual

variable [RealizationKit]

lemma Lift.Valid.dual (a : A.Valid pp J)
    (M : B.Loop → GL m ℤ) (h : ∀ p, J.mon p = (M p).val) :
    A.dual.Valid pp (J.dual M) := by
  refine ⟨continuous_glDual.comp a.cont, ?_,
    fun K _ _ _ => (sysRule pp K).closed.dual (a.geo ..), fun K _ r hx =>
      congrArg glDual (a.period K r hx), ?_⟩
  · intro p
    have e : A.rho (ArithKit.arch B p) = GeneralLinearGroup.map ih (M p) := by
      apply Units.ext
      rw [a.arch,h]; rfl
    change (glDual (A.rho _)).val = _
    rw [e, ← map_glDual]
    rfl
  · intro K _ r hx σ ℓ
    dsimp only [Lift.dual, MonoidHom.comp_apply]
    rw [map_glDual, ← a.gal]
    exact (a.geo ..).etale.dual_rhoAdic ℓ σ

namespace Journey

lemma Liftable.dual (a : J.Liftable pp)
    (M) (h : ∀ p, J.mon p = (M p).val) :
    (J.dual M).Liftable pp := by
  obtain ⟨_,v⟩ := a
  exact ⟨_,v.dual M h⟩

lemma Liftable.quotient [Cover.Clopen] [pp.Comparing] (a : J.Liftable pp)
    (t : J.Travels) (t' : J'.Travels)
    {f : Strand B m n} (c : f.Connects J J')
    (g : Strand B n m) (hb : f.b * g.b = 1) (hd : f.d * g.d = 1) :
    J'.Liftable pp := by
  choose M h using t.loopRep.unit
  choose N k using t'.loopRep.unit
  have c' : Strand.Connects ⟨f.bᵀ, f.dᵀ⟩ (J'.dual N) (J.dual M) :=
    fun r => (msq_dual (c r).symm).symm
  have s : Strand.Split (B := B) ⟨f.bᵀ, f.dᵀ⟩ := by
    refine ⟨⟨g.bᵀ, g.dᵀ⟩, ?_⟩
    simp only [← transpose_mul, hb, hd, transpose_one, and_self]
  have v := (a.dual M (fun p => (h p).symm)).sub (t'.dual N (fun p => (k p).symm))
    (t.dual M (fun p => (h p).symm)) c' s
  simpa only [Journey.dual, glDual_glDual, k] using
    v.dual (fun p => glDual (N p)) (fun _ => rfl)

end Journey

lemma Lift.Valid.constant_lift [Cover.Clopen] [pp.Comparing] {V : Sys ⊥ m} {G : GL m ℚ}
    (a : A.Valid pp (constant B V.P G)) (v : Geometric pp ⊥ V) :
    A.Constant V G := by
  have fib (K : IntermediateField ℚ ℂ) [NumberField K] (r hx) :
      (A.fiber K r hx).IsHom (V.base bot_le) (G.val.map qc) :=
    recovers_hom (a.geo ..) (GeometricAt.base v _)
      (isRationalPoint_matrix_iff_range.mpr ⟨_,rfl⟩) rat_identity (by
        rw [a.period,Matrix.one_mul]; rfl)
  let ρ := A.rho.comp (sectionGal B)
  have q : A.rho = ρ.comp (ArithKit.gal B) := by
    refine MonoidHom.ext fun g => gal_induction B (fun k => A.rho k = _)
      (isClosed_eq a.cont continuous_const) g (fun p => ?_)
    have e : A.rho (ArithKit.arch B p) = 1 := Units.ext ((a.arch p).trans (cast_one _))
    rw [_root_.map_mul,e,one_mul]
    rfl
  refine ⟨⟨ρ,?_,q,fun ℓ σ => ?_⟩,fib⟩
  · have c : Continuous (ArithKit.gal B) := (kit B).continuous_gal
    apply (c.isClosedMap.isQuotientMap c (Function.RightInverse.surjective
      (gal_sectionGal _))).continuous_iff.mpr
    change Continuous (ρ.comp _)
    rw [← q]
    exact a.cont
  · have h := fib ⊥ Route.base Return.base_mem
    rw [RSys.base_refl] at h
    have k := h.rhoAdic_comm (a.geo ..).etale v.etale ℓ σ
    rw [a.gal,Return.loop_base] at k
    exact Units.ext k.symm

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
