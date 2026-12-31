module

public import OAI.NumberTheory.Langlands.Voice
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Tree

/-!
# Window-reading dictionary for SkySamples

`exists_rise`, `rise_le_iff_le`: In arithmetic itself, an offer (or stack) from
ordinary duration-tail rectangles can be expressed as an arithmetic window subobject.
`net_arith`: literal meaning as an arithmetic window.
`read_rise_iff`: In any sample, sampled expression agrees with whatever
subobject of its window represents the sampled offer.

Applies whenever heights don't exceed window width: `pile_bounds`, `packet_bounds`.
Uniformity wrt stations and programme, playback etc. separately.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Acoustic

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Arith.Place

variable {R : Arith} {v : R.Place} [v.Central] [HaveSys]

abbrev Box (v : R.Place) [v.Central] (A : Row R.B) (W : ℝ) :=
  Sb (win W (v.formal A.bdl))

variable {A : Row R.B} {W : ℝ}

/-- Arithmetic lattice over the segment [-W,0] specified by a window subobject. -/
def net (X : Box v A W) : v.Lat A.bdl :=
  v.grow (-W) 0 A.bdl (v.formalWinSb A.bdl W X)

/-- Move the segment to [0,W], in LMS. -/
def rise (X : Box v A W) : v.system A :=
  shift (net X).pt W

lemma rise_le_iff_le (X Y : Box v A W) : rise X ≤ rise Y ↔ X ≤ Y := by
  rw [rise, rise, shift_le_shift_iff, Lat.pt_le, net, net, grow_le_grow]
  exact OrderIso.le_iff_le _

lemma exists_rise [Complete R] (h : 0 ≤ W) {x : v.system A} (lo : 0 ≤ x)
    (hi : x ≤ shift 0 W) :
    ∃ X : Box v A W, rise X = x := by
  have hlo := shift_mono lo (le_refl (-W))
  have hhi := shift_mono hi (le_refl (-W))
  rw [shift_shift, add_neg_cancel] at hhi
  obtain ⟨L, hL⟩ := (exists_pt_iff _).mpr (IsScalarBound.of_le hlo hhi)
  have hm : L ∈ Set.Icc (v.scalarLat _ (min (-W) 0)) (v.scalarLat _ 0) := by
    rw [Set.mem_Icc, ← Lat.pt_le, ← Lat.pt_le (x := L),
      Lat.pt_scalarLat, Lat.pt_scalarLat, min_eq_left (neg_nonpos.mpr h), hL]
    exact ⟨hlo,hhi⟩
  obtain ⟨Y,hy⟩ := (v.growEquiv ..).surjective ⟨_,hm⟩
  obtain ⟨X,rfl⟩ := (v.formalWinSb ..).surjective Y
  have he : net X = L := congrArg Subtype.val hy
  exact ⟨X, by rw [rise, he, hL, shift_shift, neg_add_cancel, shift_zero]⟩

open Duration

section

variable [SlopeTensor R]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] (s : SkySample v C)

def read (x : v.system A) : FB.system C (s.rows.row A) :=
  s.emb (v.sections.rep x s.e)

lemma read_rise (h : 0 ≤ W) (X : Box v A W) :
    read s (rise X) =
      shift ((s.rows.row A).point (BL.ofSb (s.F.sub X))) W := by
  rw [read, rise, (net X).good_pt.rep_shift, Lat.rep_pt]
  have hf : v.formalLat _ (net X) = BL.ofSb X := by
    rw [net, formalLat_grow _ h, OrderIso.symm_apply_apply]
  have he := s.h.emb_pt s.e s.k (net X)
  erw [hf, AF.LocalExact.bl_ofSb _ h] at he
  exact (s.emb.map_shift _ _).trans (congrArg (shift · W) he)

/-- In particular, any window interpretation (lengths in the sampled world)
is forced to be the sample of the original arithmetic window. -/
lemma read_rise_iff (h : 0 ≤ W) (X : Box v A W)
    (Y : Sb (win W (s.rows.row A).obj)) :
    read s (rise X) = shift ((s.rows.row A).point (BL.ofSb Y)) W ↔ s.F.sub X = Y := by
  erw [read_rise _ h, le_antisymm_iff, shift_le_shift_iff, shift_le_shift_iff,
    Row.point_le_point, Row.point_le_point, BL.Layer.lift_le_lift,
    BL.Layer.lift_le_lift, ← le_antisymm_iff]
  exact Iff.rfl

lemma read_packet [Complete R] (x : v.system A) (hx : IsScalarBound 0 x) (z : ℝ) :
    read s (packet 0 x z) = packet 0 (read s x) z := by
  have hg := v.allBounded hx
  rw [read, packet, (hg.shift z).rep_sup (v.sections.good_zero A), hg.rep_shift,
    LMS.Sections.rep_zero_exact, s.emb.map_sup, s.emb.map_shift, s.emb.map_zero]
  rfl

lemma read_pile [Complete R] {ι : Type} {T : ι → v.system A} {a : Finset ι}
    {b : ι → ℝ} (h : ∀ i, IsScalarBound 0 (T i)) :
    read s (choosePile 0 a T b) = choosePile 0 a (read s ∘ T) b := by
  rw [read, rep_choosePile _ v.allBounded _ h,
    choosePile_map _ (s.emb.map_sup) (s.emb.map_shift), s.emb.map_zero]
  rfl

end

omit [v.Central] in
lemma pile_bounds {ι : Type} {T : ι → v.system A} {a : Finset ι}
    {b : ι → ℝ} (h : 0 ≤ W)
    (ht : ∀ i ∈ a, T i ≤ 0) (hb : ∀ i ∈ a, b i ≤ W) :
    0 ≤ choosePile 0 a T b ∧ choosePile 0 a T b ≤ shift 0 W :=
  ⟨le_pile .., choosePile_le.mpr ⟨le_shift _ h,
    fun i hi => shift_mono (ht i hi) (hb i hi)⟩⟩

omit [v.Central] in
lemma packet_bounds {x : v.system A} {z : ℝ} (h : 0 ≤ W)
    (hx : x ≤ 0) (hz : z ≤ W) :
    0 ≤ packet 0 x z ∧ packet 0 x z ≤ shift 0 W :=
  ⟨le_sup_right, sup_le (shift_mono hx hz) (le_shift _ h)⟩

omit [HaveSys] in
lemma net_arith (h : 0 ≤ W) (X : Box v A W) :
    let a := A.bdl
    let j := v.trans (-W) 0 a.obj
    let p := v.proj (-W) 0 a.obj
    let L := (net X).form.rep
    let aw := a.shift v (-W)
    let a0 := a.shift v 0
    (∀ t, (v.scalarLat a t).form = (a.shift v t).form) ∧
    ShortExactA j p ∧ aw.map a0 j = aid _ ∧
      L.form = (net X).form ∧
      ∃ g : Mor L.obj a0.obj, g.Monic ∧ L.map a0 g = aid _ ∧
        g.range = p.pull (v.forget.sub X) := by
  intro a j p L aw a0
  have k : -W ≤ 0 := neg_nonpos.mpr h
  refine ⟨fun t => (form_scalarLat v a t).trans (a.shift_form v t), ?_⟩
  refine ⟨v.proj_short k _, v.map_trans k _, Form.form_rep _, ?_⟩
  have hi : (net X).form ≤ a0.form := Lat.le_scalarLat_iff.mp (v.grow_upper _ _ _ _)
  refine ⟨a0.fromForm hi, a0.fromForm_monic hi, a0.map_fromForm hi, ?_⟩
  rw [Bundle.range_fromForm, forget_sub]
  exact part_grow ..

end Acoustic

end OAI.NumberTheory.Langlands.LatticeModifications
