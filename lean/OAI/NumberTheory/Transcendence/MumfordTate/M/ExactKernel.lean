module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSync
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactMonodromy

/-!
# Exact sequence of journeys from a ribbon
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

variable {B : L.Base} {n F I : Type}
  [Fintype n] [DecidableEq n] [Fintype F] [DecidableEq F]

section
variable (B) (Ω : GL n ℂ) (G : GL n ℚ)

/-- The period of the quotient in a basis. -/
def posed : GL n ℂ :=
  Ω * GeneralLinearGroup.map qc G

lemma travels_constant : (constant B Ω G).Travels := by
  intro p r
  simp [constant]

lemma runs_constant : (constant B Ω G).Runs (finiteConn B 0) :=
  (HasD.constantMx (posed Ω G).val).replace (fun _ => rfl)
    (fun r => by simp [finiteConn, Route.conn, conn])

lemma good_constant (m : Monodromy) : (constant B Ω G).Good 0 := by
  refine m.good (travels_constant _ _ _) (runs_constant _ _ _) ?_
    ⟨1, by simp [cuspRes]⟩
  refine ⟨1, ⟨by simp, fun z => by simp⟩, 0, 1, ?_⟩
  simpa [Horizontal, finiteConn, Route.conn, reciprocal, conn] using
    HasD.constantMx (B := B) (1 : Matrix n n ℂ)

end

section
variable {E : Journey B (F ⊕ n)} {H : Journey B F} {W : Journey B n}

lemma first_iff :
    (first B F n).Connects H E ↔ ∀ r,
      (E.P r).val * matInl F n ℂ = matInl F n ℂ * (H.P r).val := by
  simp only [Strand.Connects, first, map_matInl]

lemma last_iff :
    (last B F n).Connects E W ↔ ∀ r,
      matSnd F n ℂ * (E.P r).val = (W.P r).val * matSnd F n ℂ := by
  simp only [Strand.Connects, last, map_matSnd, eq_comm]

lemma sync_first :
    Sync H E (matInl F n ℤ) (matInl F n ℚ) ↔ (first B F n).Connects H E := by
  rw [sync_iff, map_matInl]; rfl

lemma sync_last :
    Sync E W (matSnd F n ℤ) (matSnd F n ℚ) ↔ (last B F n).Connects E W := by
  rw [sync_iff, map_matSnd]; rfl

omit [DecidableEq n] in
lemma split_first : (first B F n).Split :=
  ⟨⟨matFst F n ℤ, matFst F n _⟩, matFst_mul_matInl, matFst_mul_matInl⟩

end

omit [DecidableEq n] in
lemma block_leading {S : Type*} [CommRing S] (M : Matrix (F ⊕ n) (F ⊕ n) S) :
    matFst F n S * M * matInl F n S = M.toBlocks₁₁ := by
  rw [matFst_mul, mul_matInl]; rfl

namespace Ribbon

variable {R : Ribbon B n F I} {Ω : GL n ℂ}

lemma quotient_iff :
    (last B F n).Connects R.E (constant B Ω R.basis) ↔
    ∀ r, matSnd F n ℂ * (R.P r).val = (posed Ω R.basis).val * matSnd F n ℂ :=
  last_iff

lemma Shape.snd (h : R.Shape Ω) (r) :
    matSnd F n ℂ * (R.P r).val = (posed Ω R.basis).val * matSnd F n ℂ :=
  quotient_iff.mp h.quotient r

lemma Shape.last_rows (h : R.Shape Ω) :
    matSnd F n ℚ[X] * R.N = 0 := by
  have e := (sync_last.mpr h.quotient).numerator h.runs (runs_constant _ _ _)
  rw [map_matSnd, Matrix.zero_mul] at e
  exact e.symm

lemma Shape.last_res (h : R.Shape Ω) :
    matSnd F n ℚ * cuspRes R.N = 0 := by
  have e := congrArg (fun A => A.map (evalRingHom 0)) h.last_rows
  simpa only [Matrix.map_mul, map_matSnd, cast_zero, cuspRes] using e

lemma Shape.mon (h : R.Shape Ω) (p : B.Loop) :
    matSnd F n ℤ * R.mon p = matSnd F n ℤ :=
  (h.quotient.mon h.travels (travels_constant _ _ _) p).symm.trans (Matrix.one_mul _)

lemma Shape.kernel (m : Monodromy) (h : R.Shape Ω) (g : R.E.Good R.N) :
    ∃ H : Journey B F, (first B F n).Connects H R.E ∧ H.Good R.N.toBlocks₁₁ := by
  have k (r) : ∃ X : GL F ℂ,
      (R.P r).val * matInl F n ℂ = matInl F n ℂ * X.val := by
    refine restrict_GL minj_matInl ⟨(R.P r).val.toBlocks₁₁, mat_rows_ext ?_ ?_⟩
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, matFst_mul_matInl,
        Matrix.one_mul, block_leading]
    · rw [← Matrix.mul_assoc, h.snd, Matrix.mul_assoc, matSnd_mul_matInl,
        ← Matrix.mul_assoc (matSnd F n ℂ), matSnd_mul_matInl, Matrix.mul_zero, Matrix.zero_mul]
  choose P t using k
  let H : Journey B F := ⟨fun p => (R.mon p).toBlocks₁₁,P⟩
  have c : (first B F n).Connects H R.E := first_iff.mpr t
  have s := sync_first.mpr c
  have r : H.Runs (finiteConn B R.N.toBlocks₁₁) := s.runs h.runs matFst_mul_matInl (by
    rw [map_matFst, map_matInl, block_leading])
  exact ⟨H,c,m.good (s.travels h.travels matFst_mul_matInl
    (fun p => (block_leading _).symm)) r
    (g.regular.sub r h.runs c split_first) (s.nil r h.runs matFst_mul_matInl g.nil)⟩

end Ribbon

lemma Journey.eq_of_P {J K : Journey B n} (j : J.Travels) (k : K.Travels)
    (p : J.P = K.P) : J = K := by
  have q : J.mon = K.mon := by
    funext γ
    apply Matrix.map_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)
    dsimp only
    apply mat_cancel_left (minj_gl (J.P Route.base))
    rw [← j, p, k]
  cases J; cases K; congr

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
