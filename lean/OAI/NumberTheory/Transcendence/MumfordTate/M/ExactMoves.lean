module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSections

/-!
# Reader and writer moves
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

omit [DecidableEq n] in
lemma vecMul_inl {S : Type*} [CommRing S] (v : F ⊕ n → S) :
    v ᵥ* matInl F n S = v ∘ Sum.inl := by
  rw [← mulVec_transpose, transpose_matInl, matFst_mulVec]

lemma Front.writeMove_eq (M : Front B n F I) (i p) :
    M.writeMove (i,p) = matFst F n ℂ *ᵥ (M.mon p).map ic *ᵥ M.pad i := by
  rw [M.pad_eq, mulVec_mulVec, mulVec_mulVec, block_leading]
  rfl

variable {m G J : Type} [Fintype m] [DecidableEq m] [Fintype G] [DecidableEq G]

namespace Sync

variable {R : Ribbon B m G J} {S : Ribbon B n F I}
  {b : Matrix (F ⊕ n) (G ⊕ m) ℤ} {d : Matrix (F ⊕ n) (G ⊕ m) ℚ}
  {i : J} {j : I}

lemma reader (h : Sync R.E S.E b d) (e : R.read i = S.read j ᵥ* b) (r) :
    R.reader i r = S.reader j r ᵥ* d.map qc := by
  change (ic ∘ R.read i) ᵥ* (R.E.P r)⁻¹.val =
    (ic ∘ S.read j) ᵥ* (S.E.P r)⁻¹.val ᵥ* _
  rw [vecMul_vecMul, h.inv, e, cast_vecMul, vecMul_vecMul]

lemma readMove (h : Sync R.E S.E b d) (e : R.read i = S.read j ᵥ* b)
    (t : R.E.Travels) (u : S.E.Travels) (p) :
    R.readMove (i,p) = S.readMove (j,p) ᵥ* b.map iq := by
  have m : S.mon p * b = b * R.mon p := h.mon t u p
  dsimp only [Front.readMove]
  rw [vecMul_vecMul, ← Matrix.map_mul, m, Matrix.map_mul, e, cast_vecMul, vecMul_vecMul]

lemma writer (h : Sync R.E S.E b d)
    (e : S.pad j = b.map ic *ᵥ R.pad i) (r) :
    S.writer j r = d.map qc *ᵥ R.writer i r := by
  change (S.E.P r).val *ᵥ S.pad j = _ *ᵥ (R.E.P r).val *ᵥ _
  rw [e, mulVec_mulVec, h, mulVec_mulVec]

lemma writeMove (h : Sync R.E S.E b d)
    (e : S.pad j = b.map ic *ᵥ R.pad i)
    (t : R.E.Travels) (u : S.E.Travels)
    {c : Matrix F G ℂ} (hc : matFst F n ℂ * b.map ic = c * matFst G m ℂ)
    (p) :
    S.writeMove (j,p) = c *ᵥ R.writeMove (i,p) := by
  have m : S.mon p * b = b * R.mon p := h.mon t u p
  rw [Front.writeMove_eq, Front.writeMove_eq, e, mulVec_mulVec _ ((S.mon p).map ic),
    ← Matrix.map_mul, m, Matrix.map_mul, ← mulVec_mulVec, mulVec_mulVec, hc, ← mulVec_mulVec]

end Sync

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
