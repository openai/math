module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.CanRate
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.RatedProof
import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Bound.Clearance

/-! # Ready panels are rated -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type}
variable {U : Setup D P} {X : D.Test} {F : Panel K b X.base.unop}

namespace Ready

variable (h : Ready U X F)
include h

lemma mobile [Points k] [NeZero n] {m : Metering K} (e : m.Enabled) :
    Mobile X F m (U.dec X) := by
  apply e.moves.mobile X F _ (U.family.hom) _ e.valid.toValid
  intro f
  obtain ⟨a,ha⟩ := h.fold f
  exact ⟨a,fun x => DFunLike.congr_fun ha x⟩

variable [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]

omit h in
private lemma unit {x} (h : U.ord.Denom X x) : IsUnit ((U.dec X).mer x) :=
  (U.dec X).mer_unit (by rw [Setup.Good.denom]; exact h)

lemma packed [Points k] [NeZero n] {m : Metering K} (e : m.Enabled) :
    F.Packed (U.dec X) where
  toValid := e.valid.toValid
  frequent := (h.mobile e).neBot
  packs I := h.funded.packs I
  cutoff := by
    obtain ⟨x,hx,hd⟩ := h.cutoff
    exact ⟨x,hx,fun j => unit (hd j)⟩
  noUnit := h.funded.noUnit

variable [IsSite D] [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma shield (s ρ) (hρ : 0 ≤ ρ) (hf : U.ord.Fits s ρ) :
    Shield U.ord X F (U.dec X) s ρ := by
  obtain ⟨g,hg⟩ := Setup.Good.gates X s ρ hf hρ
  obtain ⟨t,ht⟩ := hg.large
  obtain ⟨z,t',ht',hz⟩ := h.vis.denom ht
  refine ⟨g,⟨unit hg.denom,z,unit (.basic ht'),fun p hp => (hz p).resolve_left hp⟩,hg.small,?_⟩
  intro ε hε x hx l hl
  have hp : 0 < ⌈(l:ℝ)*ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨a,ha⟩ := (hx.pow l).clear_gate hg hp (by
    rw [smul_neg,neg_neg,← Nat.cast_smul_eq_nsmul ℝ,
      ← mul_smul,← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_le_smul_of_nonneg_right (Nat.le_ceil _) hρ)
  use a
  rw [← ha,mul_comm]
  rw [map_mul,map_pow,map_pow,map_pow]
  rw [show Reg.resO hg.small (U.ord.inc s X g) = Reg.inc _ g from
    ConcreteCategory.congr_hom (Reg.inc_resO _) g]

lemma equipped [Points k] [NeZero n] {m : Metering K} (e : m.Enabled) :
    Equipped U.ord X F m (U.dec X) :=
  ⟨e.valid,e.fresh b,h.packed e,h.shield⟩

end Ready

public theorem canRate (k : Type) [Field k] [Points k] [HaveOmega k]
    [Points.HeightAPI k] [Points.AccessAPI k] :
    CanRate k where
  rated br _ _ _ _ e _ _ _ h := (h.equipped e).rated (h.mobile e) br

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
