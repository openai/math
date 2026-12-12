module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Core
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactTaylor

/-!
# Ribbon from a complete probe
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


abbrev tau : ℂ := 2 * Real.pi * Complex.I

section
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  (A : Matrix (m ⊕ n) (m ⊕ n) ℂ)

lemma upper_inl (h : A.toBlocks₂₁ = 0) :
    A * matInl m n ℂ = matInl m n ℂ * A.toBlocks₁₁ := by
  refine mat_rows_ext ?_ ?_
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, matFst_mul_matInl, Matrix.one_mul, block_leading]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, matSnd_mul_matInl, Matrix.zero_mul, matSnd_mul,
      mul_matInl]
    exact h

lemma upper_snd (h : A.toBlocks₂₁ = 0) :
    matSnd m n ℂ * A = A.toBlocks₂₂ * matSnd m n ℂ := by
  refine mat_cols_ext ?_ ?_
  · rw [Matrix.mul_assoc, upper_inl _ h, ← Matrix.mul_assoc, matSnd_mul_matInl, Matrix.zero_mul,
      Matrix.mul_assoc, matSnd_mul_matInl, Matrix.mul_zero]
  · rw [Matrix.mul_assoc A.toBlocks₂₂, matSnd_mul_matInr, Matrix.mul_one, matSnd_mul, mul_matInr]
    rfl

end

namespace Piece

variable {B : L.Base} {U F T : Type}
  [Fintype U] [DecidableEq U] [Fintype F] [DecidableEq F]
  [Fintype T] [DecidableEq T]
  {P : Probe B U F T} {A : Periods B (U ⊕ F ⊕ T)}
  {η : (U ⊕ F ⊕ T) → PowerSeries ℚ} {r : ℕ}
  (H : P.Complete A (tau⁻¹ ^ r) η) (N : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) ℚ[X])

def raw : Ribbon B T F Unit where
  basis := 1
  mon p := (H.core.M p).val
  read _ := H.core.R
  write _ := P.b.val *ᵥ fpart P.ηQ
  twist _ := r
  P x := H.core.A x.path
  N := matSnd _ _ _ * N * matInr _ _ _

lemma travels : (raw H N).E.Travels :=
  fun p x => congrArg Units.val (H.core.A_mon p x.path)

lemma snd (x) : matSnd F T ℂ * ((raw H N).P x).val =
    H.core.P.val * matSnd F T ℂ := by
  dsimp only [raw]
  erw [upper_snd _ (H.core.A₂₁ _), H.core.A₂₂]

lemma write (i) : (raw H N).writeC i = H.core.W := by
  dsimp only [raw,Front.writeC]
  have e : qc ∘ fpart P.ηQ = fpart P.ηC :=
    funext fun _ => (IsScalarTower.algebraMap_apply ℤ ℚ ℂ _).symm
  rw [cast_mulVec,e]
  rfl

lemma read_symm (p : B.Loop) :
    (raw H N).readMove ((),p.symm) = readVec ((P.monQ p).val *ᵥ P.ηQ) := by
  have l := (travels H N).loopRep
  have e : (H.core.M p.symm).val = (H.core.M p)⁻¹.val := by
    have t := (l.trans p p.symm).symm
    rw [Path.Homotopic.Quotient.trans_symm, l.refl] at t
    change (H.core.M p.symm).val * (H.core.M p).val = 1 at t
    rw [← Matrix.one_mul (H.core.M p)⁻¹.val, ← t, Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one]
  dsimp only [raw,Front.readMove]
  rw [e]
  exact (H.valid.good p).flag.reader P.ηQ

lemma spans : (raw H N).Spans where
  ne _ := H.valid.ne
  readers := top_unique (by
    rw [← H.valid.span]
    exact Submodule.span_mono (by rintro _ ⟨p,rfl⟩; exact ⟨((),p.symm), read_symm H N p⟩))
  writers := top_unique (by
    rw [← H.core.writer_span]
    exact Submodule.span_mono (by
      rintro _ ⟨p,rfl⟩
      exact ⟨((),p), by rw [Front.writeMove, write]; rfl⟩))

variable {J : Journey B (U ⊕ F ⊕ T)}

lemma sync (h : ∀ x, J.P x = glDual (A x.path)) :
    Sync (raw H N).E J (matInr _ _ ℤ) (matInr _ _ ℚ) := by
  intro x
  have e := congrArg transpose (upper_snd _ (H.good x.path).flag.gl_inv.u)
  rw [transpose_mul, transpose_mul, transpose_matSnd] at e
  rw [h,map_matInr,map_matInr]
  exact e

lemma shape (h : ∀ x, J.P x = glDual (A x.path))
    (j : J.Runs (finiteConn B N)) :
    (raw H N).Shape H.core.P where
  travels := travels H N
  runs := (sync H N h).runs j matSnd_mul_matInr (by rw [map_matInr,map_matSnd]; rfl)
  quotient := Ribbon.quotient_iff.mpr (by
    intro x
    rw [snd, show (raw H N).basis = 1 from rfl, posed, map_one, mul_one])
  spans := spans H N
  reader i := by
    obtain ⟨d,hd,t⟩ := H.core.matches_cusp
    exact ⟨H.core.rd,H.core.rd_denom,d,hd,fun x hx p hp => (t x hx p hp).1⟩
  writer i := by
    obtain ⟨d,hd,t⟩ := H.core.matches_cusp
    have w : Taylor (fun x : Route B =>
        ((raw H N).P x).val.toBlocks₁₁ *ᵥ H.core.W) H.core.wd :=
      ⟨H.core.wd_denom,d,hd,fun x hx p hp => (t x hx p hp).2⟩
    refine ⟨_, (w.mulVec (matInl F T ℚ)).congr (fun x => ?_)⟩
    rw [map_matInl,Ribbon.writer,Front.pad_eq,write,mulVec_mulVec,
      mulVec_mulVec,upper_inl _ (show ((raw H N).P x).val.toBlocks₂₁ = 0 from H.core.A₂₁ _)]

end Piece

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
