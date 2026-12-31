module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Structure
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation.SeparationClips

/-!
# Arbitrarily thin tests on a tape
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Set Filter Topology

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] (l : t.Label G)

/-- A regular lsc profile of positive mass inside a box. -/
structure LampTest (B : Box L) (f : Profile G) : Prop where
  regular : l.Regular f
  lsc : LowerSemicontinuous f.toFun
  pos : 0 < f.mass
  bound : f.toFun ≤ B.interiorBar Set.univ

namespace LampTest

variable {l}

/-- Near identity. Also through open subgroup colors. -/
structure Craft (l : t.Label G) : Prop where
  lie (U) (h : U ∈ 𝓝 1) (c : ℝ) (hc : 0 < c) :
    ∃ B f, LampTest l B f ∧ f.Thin U c 1
  fixed (J : Subgroup G) (hj : IsOpen (J : Set G))
      (ε : ℝ) (he : 0 < ε) :
    ∃ B f, LampTest l B f ∧ f.toFun = B.interiorBar J ∧ ThinStep J f ε


private theorem make (sep : l.Separation) (pos : 0 < L) {K U : Set G}
    (ck : IsCompact K) (ou : IsOpen U) (ku : K ⊆ U) (hk : K ∈ 𝓝 1)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ B f, LampTest l B f ∧ B.interiorBar K ≤ f.toFun ∧ f.toFun ≤ B.interiorBar U ∧
      (∀ x, f x ≤ c) ∧ (∀ x, f x ≠ 0 → |x.1.toAdd| < r ∧ x.2 ∈ U) := by
  obtain ⟨δ,p,w⟩ := sep K U ck ou ku
  obtain ⟨z,pz,hz⟩ := exists_between (lt_min hr (lt_min pos p))
  simp only [lt_min_iff] at hz
  let B : Box L := ⟨⟨-(z/2),z/2,by linarith,by linarith⟩,c,hc⟩
  obtain ⟨_,_,h⟩ := w z pz hz.2.2.le
  obtain ⟨f,hf⟩ := h B (by change z/2 - -(z/2) = z; ring)
  have supp (x : TimeGroup G) (ne : f x ≠ 0) :
      x.1.toAdd ∈ B.band.interior ∧ x.2 ∈ U := by
    by_contra e
    have b := hf.upper x
    rw [Box.interiorBar, indicator_of_notMem] at b
    · exact ne (le_antisymm b (f.nonneg _))
    exact e
  have b (x) : f x ≤ c :=
    (hf.upper x).trans (indicator_apply_le' (fun _ => le_rfl) (fun _ => hc.le))

  refine ⟨B,f,⟨hf.regular,hf.lsc,?_,?_⟩,hf.le,hf.upper,b,?_⟩
  · have band : B.band.interior ∈ 𝓝 0 := Ioo_mem_nhds
      (show -(z/2) < 0 by linarith) (show 0 < z/2 by linarith)
    have nh : {x | f x ≠ 0} ∈ 𝓝 1 := by
      have band' : Multiplicative.toAdd ⁻¹' B.band.interior ∈ 𝓝 1 := band
      filter_upwards [prod_mem_nhds band' hk] with x hx
      have a := hf.le x
      rw [Box.interiorBar, indicator_of_mem] at a
      · exact ne_of_gt (hc.trans_le a)
      exact hx
    exact lt_of_le_of_ne f.mass_nonneg (fun e =>
      ((TimeGroup.kappa G).measure_pos_of_mem_nhds nh).ne' ((Profile.mass_eq_zero_iff f).mp e.symm))
  · intro x
    apply (hf.upper x).trans
    unfold Box.interiorBar
    by_cases hx : x.1.toAdd ∈ B.band.interior
    · simp only [mem_univ, and_true]
      rw [indicator_of_mem (show x ∈ {z : TimeGroup G | z.1.toAdd ∈ B.band.interior} from hx)]
      exact indicator_apply_le' (fun _ => le_rfl) (fun _ => hc.le)
    simp [hx]
  · intro x ne
    have e := supp x ne
    have : -(z/2) < x.1.toAdd ∧ x.1.toAdd < z/2 := e.1
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, e.2⟩


theorem craft (sep : l.Separation) (pos : 0 < L) : Craft l where
  lie U h c hc := by
    rw [nhds_prod_eq] at h
    obtain ⟨V,v,X,x,sub⟩ := mem_prod_iff.mp h
    obtain ⟨r,hr,sv⟩ := Metric.mem_nhds_iff.mp (show V ∈ 𝓝 (0 : ℝ) from v)
    obtain ⟨K,ck,k,s⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr x)
    obtain ⟨B,f,hf,_,_,b,supp⟩ := make sep pos ck isOpen_interior s
      (mem_interior_iff_mem_nhds.mp k) hr hc
    refine ⟨B,f,hf, Profile.thin_one.mpr ⟨?_,b⟩⟩
    intro z hz
    have e := supp z hz
    exact sub ⟨sv (show dist z.1.toAdd 0 < r by simpa only [Real.dist_eq,sub_zero] using e.1), interior_subset e.2⟩
  fixed J hj ε he := by
    obtain ⟨B,f,hf,lo,hi,b,supp⟩ := make sep pos (J.isClosed_of_isOpen hj).isCompact hj
      .rfl (hj.mem_nhds J.one_mem) he he
    refine ⟨B,f,hf,le_antisymm hi lo,?_,fun t h => (supp _ h).1.le,fun t => b _⟩
    intro t g
    rw [le_antisymm hi lo]
    rw [Box.interiorBar]
    split
    · rename_i k
      by_cases h : t.toAdd ∈ B.band.interior
      · rw [indicator_of_mem, indicator_of_mem]
        · exact ⟨h,J.one_mem⟩
        · exact ⟨h,k⟩
      · rw [indicator_of_notMem, indicator_of_notMem]
        · exact fun e => h e.1
        · exact fun e => h e.1
    · rename_i k
      exact indicator_of_notMem (fun e => k e.2) _

end LampTest
end OAI.NumberTheory.Langlands.FundamentalCurve
