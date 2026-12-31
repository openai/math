module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ResidualClosure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Stock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Length

/-! Vanishing on wandering. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith WireSys.SubRightAct

variable {B : Base} [B.R.NeutralTensor] [SlopeTensor B.R] [EvalPointKit B.R]
    [TotalOnKit B.R] [HavePointCore]
    {G : Type} [Group G] [TopologicalSpace G]
    {D : B.R.wires.SubRightAct (TimeGroup G)}

theorem OrbitStock.vanish (b : B.CompactLaw) (h : OrbitStock B D)
    {M} [IsTorsion M] (r : residual B.compact (D.realization.c M) = 0)
    {x : D.Pt} (hx : ¬ IsCompact (MulAction.orbit (TimeGroup G) x)) :
    x M = 0 := by
  by_contra ne
  let U := MulAction.orbit (TimeGroup G) x
  have hc := (Pt.embedding.isOpenMap U (h.orbit x).isOpen_range).isClosed_compl.isCompact
  refine tangent_closure b.coprime D.realization r x (h.ratio x)
    (lt_of_le_of_ne (x.nonneg M) (Ne.symm ne)) (h.maximal x) hc ?_
    ⟨x,MulAction.mem_orbit_self _,rfl⟩
  rintro v e ⟨_,⟨z,rfl⟩,he⟩
  have eq : z • x = (h.calibrated v).pt e := Pt.injective he
  apply hx
  rw [← MulAction.orbit_smul z x,eq]
  exact (h.calibrated v).compact_orbit _

variable [HaveCompact] [TowerOrbitAPI] [B.Valid] {T : Tower B} [T.Valid]

theorem Tower.Level.vanish (L : T.Level)
    {X : L.H.C} [IsTorsion X]
    (h : L.H.deg X = ∑' v, L.compactLength v X)
    {x : L.Pt} (hx : ¬ IsCompact (MulAction.orbit L.Z x)) : x X = 0 :=
  (TowerOrbitAPI.level L).vanish ⟨HaveCompact.weight B, HaveCompact.coprime B⟩
    (sub_eq_zero.mpr ((L.D.realization.deg_eq X).trans h)) hx

end OAI.NumberTheory.Langlands.FundamentalCurve
