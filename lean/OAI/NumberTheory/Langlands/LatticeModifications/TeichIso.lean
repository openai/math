module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teich.TeichOpen
public import OAI.NumberTheory.Langlands.AG.Equiv
public import OAI.NumberTheory.Langlands.TeichmullerDigits
import OAI.NumberTheory.Langlands.LatticeModifications.Affine
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-! # Teich chart identifies with the perfected jet -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

namespace Teich

open Langlands

variable (p : ℕ) [Fact p.Prime] {n : ℕ} {E : Type} {l : ℕ}
  {R : Type} [CommRing R]

lemma value_digit [PerfectRing R p] (x : Index n E l → R) (e i j) (d : ℕ) :
    ((value p x e - 1) i j).digit d = pad x e i j d := by
  rw [value, add_sub_cancel_left]
  apply (powMulEquiv R (p^d)).injective
  rw [powMulEquiv_apply, WittVector.digit_pow]
  rfl

@[expose] def low (x : Index n E l → R) (e : E) :
    Matrix (Fin n) (Fin n) (JetRing p l R) :=
  JetRing.of.mapMatrix (value p x e)

lemma low_coeff (x : Index n E l → R) (e i j) (d : ℕ) (h : (d : ℕ∞) < l) :
    ((low p x e - 1) i j).coeff d h = pad x e i j d ^ p^d := by
  unfold low value
  rw [map_add, map_one, add_sub_cancel_left]
  change (JetRing.of _).coeff d h = _
  rw [JetRing.coeff_of]; rfl


lemma low_bijective [PerfectRing R p] :
    Function.Bijective (low p (R := R) (n := n) (E := E) (l := l)) := by
  constructor
  · intro x y h
    funext ⟨e,i,j,d⟩
    apply (powMulEquiv R (p^d.val)).injective
    have hd : (d.val : ℕ∞) < l := Nat.cast_lt.mpr d.isLt
    have := congrArg (fun f => ((f e - 1) i j).coeff _ hd) h
    simpa only [low_coeff, pad, dite_eq_left d.isLt, powMulEquiv_apply] using this
  · intro y
    refine ⟨fun ⟨e,i,j,d⟩ => (powMulEquiv R (p^d.val)).symm
      (((y e - 1) i j).coeff d (Nat.cast_lt.mpr d.isLt)), ?_⟩
    funext e
    refine sub_left_inj.mp (show _ - 1 = _ from ?_)
    ext i j d h
    rw [low_coeff, pad, dite_eq_left (Nat.cast_lt.mp h)]
    exact (powMulEquiv R _).apply_symm_apply _

lemma valid_of_low [ZeroCast R p] {x : Index n E l → R}
    (h : ∀ e, IsUnit (low p x e)) : Valid x := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have : x = 0 := funext fun ⟨_,_,_,d⟩ => Fin.elim0 d
    rw [this]; exact valid_zero
  · intro e
    rw [← isUnit_value p, ← JetRing.matrix_isUnit_of_iff
      (show (0 : ℕ∞) < l from Nat.cast_pos.mpr hl)]
    exact h e


end Teich

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p]
    (n : ℕ) (E : Type) (l : ℕ)

lemma Teich.emit_perfectEquiv :
    PerfectEquiv p (Teich.emit p k n E l l) := by
  intro A _
  constructor
  · intro x y h
    exact Subtype.ext (Prod.ext rfl ((Teich.low_bijective p).injective
      (congrArg (fun g e => (g e).val) h)))
  · intro g
    obtain ⟨x,h⟩ := (Teich.low_bijective p).surjective fun e => (g e).val
    exact ⟨⟨((),x),Teich.valid_of_low p (fun e => by rw [h]; exact (g e).isUnit)⟩,
      funext fun e => Units.ext (congrFun h e)⟩

variable [PerfectRing k p]

instance : IsIso (teich.emit p k n E l l) :=
  ((PerfectEquiv.perfection_iff p _).mpr (Teich.emit_perfectEquiv p k n E l)).isIso

end OAI.NumberTheory.Langlands.LatticeModifications
