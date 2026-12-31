module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Disc

/-!
# Two-sided discs
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Disc

open FundamentalCurve Pattern
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [CylRules K]
  {S U : Set (TimeGroup K)} (b r : Disc S)

/-- Fit a disc strictly on each side, to precision `ε • r`. -/
public lemma fit_pair {ε : ℝ} (h : ∀ x ∈ b.face.carrier, 0 < r.cc x) (he : 0 < ε) :
    ∃ lo hi, Inside lo b ∧ b.Inside hi ∧
      b.cc ≤ lo.cc + ε • r.cc ∧ hi.cc ≤ b.cc + ε • r.cc := by
  let d : ℝ≥0 := ⟨ε,he.le⟩
  let p : Pattern (TimeGroup K) :=
    { carrier := b.face.carrier ∩ {x | ε * r.cc x ≤ b.cc x}
      height := fun x => max (b.cc x - ε * r.cc x) 0
      isCompact := b.face.isCompact.inter_right
        (isClosed_le (continuous_const.mul r.cc.continuous) b.cc.continuous)
      nonneg := fun _ => le_max_right ..
      upper := ((b.cc.continuous.sub (continuous_const.mul r.cc.continuous)).max
        continuous_const).upperSemicontinuous
      support_subset := by
        intro x hx
        have e : ε * r.cc x < b.cc x := lt_of_not_ge fun g => hx (max_eq_right (sub_nonpos.mpr g))
        exact ⟨mem_carrier (a := b.face)
          ((mul_nonneg he.le (r.nn x)).trans_lt e),e.le⟩ }
  have pb : p.Envelope b.face := ⟨b.prof.cutoff, fun x hx =>
    let pos := mul_pos he (h x hx.1)
    max_lt (sub_lt_self (b.cc x) pos) (pos.trans_le hx.2)⟩
  obtain ⟨a,ap,pa,ab⟩ := pb.profile_between
  let lo : Disc S := ⟨a,ap,ab.margin.le.1.trans b.fits⟩
  let hi : Disc S := ⟨_, b.prof.add (r.prof.smul (show 0 < d from he)), by
    rw [carrier_add, carrier_smul]; exact Set.union_subset b.fits r.fits⟩
  refine ⟨lo,hi,ab,⟨hi.prof.cutoff,fun x hx => ?_⟩,fun x => ?_,fun x => le_rfl⟩
  · exact lt_add_of_pos_right (b.cc x) (mul_pos he (h x hx))
  · exact sub_le_iff_le_add.mp ((le_max_left ..).trans (pa.margin.le.2 x))

/-- Reserve disc on an open, strictly above one on the compact. -/
public lemma exists_reserve [T2Space K] (hs : IsCompact S) (hu : IsOpen U) (e : S ⊆ U) :
    ∃ r : Disc U, ∀ x ∈ S, 1 < r.cc x := by
  let p := Pattern.const _ hs 1
  obtain ⟨a,pa,ap,sub⟩ := canBlend_cyl.exists_envelope_under p (fun x _ => x ∈ U)
    (fun _ _ _ _ _ m => m)
    (fun x hx => ⟨_, lt_add_one (p x), hu.mem_nhds (e hx)⟩)
  refine ⟨⟨a,⟨pa.cutoff,ap⟩,fun {_} => sub _⟩,fun x hx => ?_⟩
  have ep : p x = 1 := by simpa [p, const_apply] using Set.indicator_of_mem hx (fun _ => (1:ℝ))
  rw [← ep]
  exact pa.margin x hx

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Disc
