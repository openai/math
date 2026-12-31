module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Thread
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Ledger
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Edge

/-! Simultaneously crush a torsion object everywhere, with negligible
residual charge. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

open WireSys.SubRightAct

namespace Ledger
variable {r : L.H.C → ℝ}
variable (P : D.Ledger r)

lemma cheap [Grid L] (P : D.Ledger r) (F : D.Funded) {V} (c : Cell V)
    {s ε : ℝ} (hs : 0 < s) (he : 0 < ε) :
    ∃ f : Gauge L.H, r f.U.quot ≤ ε * f.B.rank ∧ ∀ x ∈ V, s ≤ D.thread f x s := by
  obtain ⟨f,m,h⟩ := F.budget c hs (div_pos he c.real_pos)
  refine ⟨f,?_,fun x hx => (le_div_iff₀' f.pos).mpr (h x (subset_closure hx))⟩
  rw [P.eqn]
  rw [add_mul,div_mul_cancel₀ _ c.real_pos.ne'] at m
  linarith only [(div_le_iff₀ f.pos).mp m,
    P.high _ c s _ (fun x hx => h x (subset_closure hx))]

private def Cleared (D : Venue L) (r : L.H.C → ℝ) (X : L.H.C) (δ : ℝ)
    (S : Set (Point L.H)) :=
  ∀ ε, 0 < ε → ∃ f : Gauge L.H, r f.U.quot ≤ ε * f.B.rank ∧
    ∀ x : L.Pt, x.toPoint ∈ S →
      ∃ s, 0 ≤ s ∧ s ≤ D.thread f x s ∧ D.slope x X s ≤ δ

include P
variable (X : L.H.C) (δ : ℝ)

variable [SlopeTensor B.R]

private lemma union {S T' : Set (Point L.H)}
    (u : Cleared D r X δ S) (v : Cleared D r X δ T') : Cleared D r X δ (S ∪ T') := by
  intro ε he
  obtain ⟨f,c,a⟩ := u _ (half_pos he)
  obtain ⟨g,d,b⟩ := v _ (half_pos he)
  refine ⟨f.product g,?_,?_⟩
  · rw [f.product_size g P.size.toIsTorsionSize,f.rank_product]
    linarith only [mul_le_mul_of_nonneg_left c g.pos.le, mul_le_mul_of_nonneg_left d f.pos.le]
  rintro x (hx|hx)
  · obtain ⟨s,h,i,j⟩ := a x hx
    refine ⟨s,h,i.trans ?_,j⟩
    simpa [thread_zero] using D.thread_product f g x h le_rfl
  · obtain ⟨s,h,i,j⟩ := b x hx
    refine ⟨s,h,i.trans ?_,j⟩
    simpa [thread_zero] using D.thread_product f g x le_rfl h

private lemma already {S : Set (Point L.H)}
    (s : ∀ z ∈ S, z X ≤ δ) : Cleared D r X δ S := by
  intro ε he
  let f : Gauge L.H := .ofIdeal 1
  refine ⟨f,?_,?_⟩
  · have m : f.mass = 0 := by rw [Gauge.ideal_mass, Ideal.mass_one]
    have z := (div_eq_zero_iff.mp m).resolve_right f.pos.ne'
    exact (P.size.le_deg _).trans (z.trans_le (mul_nonneg he.le f.pos.le))
  · intro x hx
    exact ⟨0,le_rfl,(D.thread_zero ..).symm.le,(P.at_zero x X).trans_le (s _ hx)⟩

variable [HaveSpectrum] [B.Valid] [T.Valid] [TotalOnKit B.R] [Grid L] [IsTorsion X]

private lemma cleared (F : D.Funded) (hd : 0 < δ) : Cleared D r X δ univ := by
  refine isCompact_univ.induction_on ?_ ?_ ?_ ?_
  · exact P.already X δ (by simp)
  · intro S T' i h ε he
    obtain ⟨f,c,a⟩ := h ε he
    exact ⟨f,c,fun _ hx => a _ (i hx)⟩
  · exact fun _ _ a b => P.union X δ a b
  · intro z _
    rw [nhdsWithin_univ]
    by_cases g : z.IsGeneric
    · exact ⟨{y | y X < δ}, (isOpen_lt (Point.continuous_apply _) continuous_const).mem_nhds
        (((g X).trans (IsTorsion.rk_eq _)).trans_lt hd),
        P.already X δ (fun _ h => le_of_lt h)⟩
    let x : L.Pt := ⟨z,g⟩
    obtain ⟨V,c,hx⟩ := cell_cover x
    obtain ⟨s,hs,h⟩ := P.shorter x X ((IsTorsion.rk_eq _).trans_lt hd)
    have o := c.isOpen.inter
      (isOpen_lt ((P.cont_trace X s).div_const s) (continuous_const (y := δ)))
    refine ⟨_,(Pt.embedding.isOpenMap _ o).mem_nhds ⟨x,⟨hx,h⟩,rfl⟩,?_⟩
    intro ε he
    obtain ⟨f,d,a⟩ := P.cheap F c hs he
    refine ⟨f,d,?_⟩
    rintro y ⟨w,⟨hw,k⟩,e⟩
    obtain rfl := Pt.injective e
    exact ⟨s,hs.le,a w hw, ((le_div_iff₀ hs).mpr
      ((D.eye w).trace_bounds _ hs.le).1).trans (le_of_lt k)⟩

lemma sting (F : D.Funded) (hd : 0 < δ) :
    ∃ f : Gauge L.H, r f.U.quot ≤ δ * f.B.rank ∧
      ∀ z : Point L.H, z (f.probe X) ≤ δ * f.B.rank := by
  obtain ⟨f,d,a⟩ := P.cleared X δ F hd δ hd
  refine ⟨f,d,?_⟩
  intro z
  by_cases g : z.IsGeneric
  · exact ((g _).trans (IsTorsion.rk_eq _)).trans_le (mul_nonneg hd.le f.pos.le)
  let x : L.Pt := ⟨z,g⟩
  obtain ⟨s,h,i,j⟩ := a x trivial
  exact (P.probe_le f x h i X).trans (mul_le_mul_of_nonneg_right j f.pos.le)

end Ledger
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
