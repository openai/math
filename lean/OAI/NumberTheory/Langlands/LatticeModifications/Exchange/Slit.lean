module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ModelAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ActualAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.WittMap

import OAI.NumberTheory.Langlands.ValuationFraction
import OAI.NumberTheory.Langlands.WittVector.Unit
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Pairs of tags in an analytic family

Exchangeable if the common-parameter tile applies.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open AlgebraicGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt Slip
open _root_.WittVector (teichmuller)

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]
  {A B D : Slip K}
  {p : ℕ} [Fact p.Prime] [CharP K p] {γ α : Tag p K}

structure Slit (γ α : Tag p K) (T : Tile p (unitBall K)) : Prop where
  ne : T.t ≠ 0
  small : ‖T.t‖ < 1
  unit : IsUnit (T.ea - T.eg)
  left : T.γ = γ.α
  right : T.α = α.α

def Slitted (γ α : Tag p K) := ∃ T, Slit γ α T

namespace Slit

variable {T : Tile p (unitBall K)}

omit [CompleteSpace K] in
lemma symm (h : Slit γ α T) : Slit α γ ⟨T.t,T.ea,T.eg⟩ :=
  ⟨h.ne,h.small,(by simpa using h.unit.neg),h.right,h.left⟩

omit [CompleteSpace K] in
lemma separates (h : Slit γ α T) : Separates γ α T.t := by
  refine ⟨h.ne, (Ideal.unit_mul_mem_iff_mem _ h.unit).mp ?_⟩
  rw [← h.left, ← h.right,mul_comm,mul_sub,show _ - _ = T.γ - T.α
    from (sub_sub_sub_cancel_left ..).symm]
  exact sub_mem (Ideal.subset_span (.inl rfl)) (Ideal.subset_span (.inr rfl))

private lemma prototype (p : ℕ) [Fact p.Prime] [CharP K p]
    (t q : unitBall K) (ht : ‖t‖ < 1) (hq : ‖q‖ < 1)
    (lt : ‖q‖ < ‖t‖) :
    ∃ T, Slit (Tag.standard p q hq) (Tag.standard p t ht) T ∧ T.t = t := by
  have pos : 0 < ‖t‖ := (norm_nonneg _).trans_lt lt
  obtain ⟨a,rfl⟩ := unitBall.dvd_iff_norm_le.mpr lt.le
  have ha : ‖a‖ < 1 := by
    rw [← mul_lt_mul_iff_right₀ pos,mul_one,← norm_mul]
    exact lt
  refine ⟨⟨t,teichmuller p a,1⟩,⟨norm_pos_iff.mp pos,ht,?_,?_,?_⟩,rfl⟩
  · apply (WittVector.isUnit_iff_coeff_zero _).mpr
    change IsUnit (WittVector.constantCoeff (1-teichmuller p a))
    rw [map_sub,map_one]
    exact isUnit_one_sub_of_norm_lt_one ha
  · rw [Tag.standard_α,map_mul]
    rfl
  · rw [Tile.α,mul_one]
    rfl

variable (p) in
lemma standard (x y : unitBall K) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (ne : ‖x‖ ≠ ‖y‖) :
    ∃ T, Slit (Tag.standard p x hx) (Tag.standard p y hy) T ∧
      ‖T.t‖ = max ‖x‖ ‖y‖ := by
  rcases ne.lt_or_gt with l|l
  · obtain ⟨_,h,e⟩ := prototype p _ _ hy hx l
    exact ⟨_,h,by rw [e,max_eq_right l.le]⟩
  · obtain ⟨T,h,e⟩ := prototype p _ _ hx hy l
    exact ⟨_,h.symm,show ‖T.t‖ = _ by rw [e,max_eq_left l.le]⟩

private lemma reflectReg {R S : Type} [CommRing R] [CommRing S]
    {a : R} {f : R →+* S} (hf : Function.Injective f) (u : IsUnit (f a)) :
    IsRegular a := by
  exact ⟨fun x y h => hf (u.isRegular.left (by beta_reduce at *; rw [← map_mul,h, map_mul])),
    fun x y h => hf (u.isRegular.right (by beta_reduce at *; rw [← map_mul,h,map_mul]))⟩

variable (A)

lemma notSmall (h : Slit γ α T) : IsUnit ((T.map A.includeBall).t).val :=
  (isUnit_iff_ne_zero.mpr (fun h' => h.ne (Subtype.ext h'))).map (algebraMap K (Ban K A))

lemma stillSmall (h : Slit γ α T) : ‖(T.map A.includeBall).t‖ < 1 :=
  (norm_algebraMap' (Ban K A) T.t.val).trans_lt h.small

end Slit

namespace Slip

omit [Fact p.Prime] [CharP K p] in
lemma bd : DepthBound p A.includeBall 1 :=
  .of_le fun x => (norm_algebraMap' (Ban K A) x.val).le

def tag (A : Slip K) (g : Tag p K) := g.map A.includeBall bd

end Slip

lemma Slit.good {T : Tile p (unitBall K)} (A : Slip K)
    (h : Slit γ α T) : (T.map A.includeBall).Good := by
  constructor
  · exact Slit.reflectReg (unitBall _).subtype_injective (h.notSmall A)
  · simpa only [map_sub,Tile.map] using h.unit.map (WittVector.map A.includeBall)
  · rw [Tile.map_γ,h.left]
    exact Slit.reflectReg Frame.algebraMap_injective (A.tag γ).unit
  · rw [Tile.map_α,h.right]
    exact Slit.reflectReg Frame.algebraMap_injective (A.tag α).unit

omit [CompleteSpace K] in
lemma Slitted.symm (h : Slitted γ α) : Slitted α γ :=
  h.elim fun _ h => ⟨_,h.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
