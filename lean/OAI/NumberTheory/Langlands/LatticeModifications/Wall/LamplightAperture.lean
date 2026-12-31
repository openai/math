module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
import OAI.LinearAlgebra.Langlands.PointedCone.ConeOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

/-!
# A positive integral aperture

A counter needs an actual positive line in the measured span at
its cells. To produce one we use the availability of a rational
width among the chamber prices (real span suffices), perturbing
an auxiliary vertical fee to a rational point.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Lab

variable {R : Roster} {S : Shape R}

namespace Special

lemma rational_hrz {O : Layer S} (X : Special O) (w : S.Panel → ℚ)
    (h : (1 : ℕ∞) ≤ O.level) :
    RealCoeff.Rational (X.hrz (qr w)) := by
  rw [X.hrz_signed_formula h]
  change _ ∈ RealCoeff.rationalSubmodule
  refine Submodule.sum_mem _ fun j _ => ?_
  have a : S.signed (qr w) j = (S.signed w j : ℚ) := by
    rcases j with ⟨_, _|_⟩
    · rw [Shape.signed_inl, Shape.signed_inl, Rat.cast_neg]; rfl
    · rfl
  rw [a, Rat.cast_smul_eq_qsmul]
  exact (RealCoeff.rational_of _).smul _

end Special

/-- A real subspace containing a rational positive vector
also contains an integral positive line. -/
lemma positive_integral {k : Type} [CommRing k] {Z : Space k} {G : GD Z}
    {V : Submodule ℝ (EPicR G)} {x}
    (hx : x ∈ V) (q : RealCoeff.Rational x) (p : x ∈ G.positive) :
    ∃ L : ELine G, EPicR.cls L ∈ G.positive ∧ EPicR.cls L ∈ V := by
  obtain ⟨n,hn,a,e⟩ := q
  refine ⟨a.rep, ?_⟩
  rw [EPicR.cls, EPic.cls_rep, ← e, ← Nat.cast_smul_eq_nsmul ℝ]
  exact ⟨G.positive.smul_mem (by exact_mod_cast hn) p, V.smul_mem _ hx⟩

namespace Counter

open LinearAlgebra.Langlands

variable {σ : Type} (Q : Counter S σ)

/-- At least one direction of the horizontal span has a rational
price class with positive lifting. -/
def Mounts : Prop :=
  ∃ w, RealCoeff.Rational (Q.L w) ∧ Q.HasAccess w

variable {Q} [Finite σ]

lemma Mounts.access (h : Q.Mounts)
    (wk : ∀ w, 0 ≤ w → Q.L w ∈ Q.M.special.gd.weak) :
    Q.HasAccess 1 := by
  obtain ⟨w, _, d, hd⟩ := h
  obtain ⟨t, ht⟩ := (Set.finite_range w).bddAbove
  obtain ⟨r,hr⟩ := exists_gt (max t 0)
  have pos := (le_max_right t 0).trans_lt hr
  have wkr := wk ((r • (1 : σ → ℝ)) - w) (sub_nonneg.mpr fun i => by
    rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact (ht (Set.mem_range_self i)).trans ((le_max_left _ _).trans hr.le))
  have add := PointedCone.add_mem_algInterior hd wkr
  rw [map_sub, map_smul, add_comm, ← add_sub_assoc, sub_add_cancel] at add
  refine ⟨r⁻¹ • d, ?_⟩
  have := Q.M.special.gd.positive.smul_mem (inv_pos.mpr pos) add
  rwa [smul_sub, inv_smul_smul₀ pos.ne', ← map_smul] at this

lemma Mounts.beacon (h : Q.Mounts) (healthy : Q.Healthy) :
    ∃ L : ELine Q.M.special.gd, EPicR.cls L ∈ Q.M.special.gd.positive ∧
      EPicR.cls L ∈ Q.H.range := by
  obtain ⟨w, rw', d, hd⟩ := h
  obtain ⟨u, rfl⟩ := healthy.full.bijective.surjective d
  let B := {v : Q.costs.ν → ℝ |
    Q.H (Q.costs.pair (w,v)) ∈ Q.M.special.gd.positive}
  have o : IsOpen B := (PointedCone.open_algInterior Q.H).preimage (by
    refine continuous_pi ?_
    rintro (i|i)
    · exact continuous_const
    · exact continuous_apply _)
  obtain ⟨v,hv⟩ := dense_qr.exists_mem_open o ⟨u,hd⟩
  have rd : RealCoeff.Rational (Q.H (Q.costs.pair (w,qr v))) := rw'.sub <|
    ((Q.costs.rational v).map VDiv.cls).map (EPic.pull Q.M.gdSp)
  exact positive_integral (LinearMap.mem_range_self ..) rd hv

end Counter

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
