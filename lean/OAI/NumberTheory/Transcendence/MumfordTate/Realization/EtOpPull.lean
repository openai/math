module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtOpDefs
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtFibers

/-! # Étale transport on operation matrices -/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.Cell
open MumfordTate Arith.Local

variable {k l : Type} [Field k] [Field l]
  {s s' : k →+* ℂ} {t t' : l →+* ℂ} {u : k →+* l}
  {X : Cell (SchFT k)} {Y : Cell (SchFT l)} {i : ℤ}
  {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

lemma etTransC_stdEmb {p : Nat.Primes} {M : GL m ℚ_[p]} {N : GL n ℚ_[p]}
    {A B : Matrix n m ℚ}
    (h : A.map (algebraMap ℚ ℚ_[p]) * M.val = N.val * B.map (algebraMap ℚ ℚ_[p])) :
    A.map (algebraMap ℚ ℂ) * (GeneralLinearGroup.map (stdEmb p) M).val =
      (GeneralLinearGroup.map (stdEmb p) N).val * B.map (algebraMap ℚ ℂ) := by
  have e : stdEmb p ∘ algebraMap ℚ ℚ_[p] = algebraMap ℚ ℂ :=
    funext (DFunLike.congr_fun (Subsingleton.elim
      ((stdEmb p).comp (algebraMap ℚ ℚ_[p])) (algebraMap ℚ ℂ)))
  apply_fun (·.map (stdEmb p)) at h
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map, e] at h
  exact h

variable [ArtinKit] (p : Nat.Primes) (ht : LandsIn t qbar) (ht' : LandsIn t' qbar)
  {σ : GQ} (h : ∀ a, σ (ht.lift a) = ht'.lift a)

include h

lemma etTransC_along (f : Along Y X (Sp.map u)) (e : t.comp u = s) (e' : t'.comp u = s')
    (a : X.BBasis s i m) (b : Y.BBasis t i n)
    (a' : X.BBasis s' i m) (b' : Y.BBasis t' i n) :
    f.pullMat e' a' b' * (X.etTransC p σ a a').val =
      (Y.etTransC p σ b b').val * f.pullMat e a b :=
  etTransC_stdEmb (etTrans_pull p f ht ht' h (Geo.hol_pt_comp e) (Geo.hol_pt_comp e') a b a' b')

lemma etTransC_shift {d j : ℤ} (e : d + j = i)
    (a : (Y.shift d).BBasis t i m) (b : Y.BBasis t j n)
    (a' : (Y.shift d).BBasis t' i m) (b' : Y.BBasis t' j n) :
    shiftMat t' e a' b' * ((Y.shift d).etTransC p σ a a').val =
      (Y.etTransC p σ b b').val * shiftMat t e a b :=
  etTransC_stdEmb (etTrans_shift p e ht ht' h a b a' b')

end OAI.NumberTheory.Transcendence.Cell
