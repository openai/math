module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchClip
import OAI.NumberTheory.Langlands.FundamentalCurve.Length

/-! # A wire separator -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

open Set Filter Topology Transverse Tower.Level

variable {L : T.Level} [L.CompactLaws] [SlopeKit B.R]
variable {C H : Set L.CompactPt}

private theorem window (c : IsCompact C) {v} (hv : ∀ x ∈ C, x.label = v)
    (D) (n : ℝ) (h : ∀ x ∈ C, n < x.point D) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ C, n < x.slope D t := by
  let U (t : Ioi (0:ℝ)) := {e : (B.compact v).Eval | n < e.slope ((i L).c D) t}
  have op (t) : IsOpen (U t) :=
    (SlopeKit.lowerSemicontinuous_slope (B.compact v) _ t).isOpen_preimage _
  have dir : Directed (· ⊆ ·) U := by
    intro a b
    refine ⟨min a b,fun e x => ?_,fun e x => ?_⟩
    · exact lt_of_lt_of_le x (e.slope_anti _ (min_le_left ..))
    · exact lt_of_lt_of_le x (e.slope_anti _ (min_le_right ..))
  have cover : (L.compactPt v ⁻¹' C) ⊆ ⋃ t, U t := by
    intro e k
    have a := h (L.compactPt v e) k
    rw [← CompactPt.slope_zero, L.slope_compactPt] at a
    obtain ⟨t,b,pos⟩ := (((e.slope_right _ _).eventually
      (lt_mem_nhds a)).and eventually_mem_nhdsWithin).exists
    exact mem_iUnion.mpr ⟨⟨t,pos⟩,b⟩
  obtain ⟨t,p⟩ := (c.isClosed.preimage (L.continuous_compactPt v)).isCompact.elim_directed_cover _
    op cover dir
  refine ⟨t,t.2,fun x k => ?_⟩
  have hv' := hv x k
  subst v
  exact @p x.eval (by simpa)

/-- If one parcel approximately separates C from H,
one can separate through a whole window. -/
theorem burst [EvalPointKit B.R]
    (h : Strong (fun U : B.R.N.op => r B U.unop))
    (c : IsCompact C) {v} (hv : ∀ x ∈ C, x.label = v)
    {m D} (mpos : 0 < m) (d : Box L m D)
    (hi : ∀ x ∈ C, (9/10) * m ≤ x.point D)
    (lo : ∀ x ∈ H, x.point D ≤ m/10) :
    ∃ n, 0 < n ∧ ∃ E, Box L n E ∧
      (∃ t, 0 < t ∧ ∀ x ∈ C, n ≤ x.slope E t) ∧
      (∀ x ∈ H, x.point E = 0) := by
  obtain ⟨F,f,k⟩ := (clip h d (n := m/10) (by positivity)).2
  obtain ⟨E,e,b,a⟩ := (clip h f (n := m/2) (by positivity)).1
  have high (x) (hx : x ∈ C) : m/2 < x.point F := by
    rw [k]
    linarith [hi x hx,min_le_right (x.point D) (m/10)]
  obtain ⟨t,pos,w⟩ := window c hv F _ high
  refine ⟨_,by positivity,E,e,⟨t,pos,fun x hx =>
    (le_min (w x hx).le le_rfl).trans (b x t pos.le)⟩, ?_⟩
  intro x hx
  apply le_antisymm ((a x).trans ?_) (x.point.nonneg _)
  rw [k,min_eq_left (lo x hx),sub_self]

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

