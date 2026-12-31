module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic
public import OAI.NumberTheory.Langlands.TowerSpectrum

/-! Geometry of strips. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open Langlands

open Langlands.ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Langlands.Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}


open Tower.Level

/-- Geometric background on an axis. -/
class Grid (L : T.Level) : Prop extends L.CompactLaws where
  isOpen (x : L.Pt) : IsOpenMap (fun z : L.Z => z • x)

instance [HaveCompact] [HaveSpectrum] [B.Valid] [T.Valid] (L : T.Level) : Grid L where
  toCompactLaws := HaveCompact.laws L
  isOpen := L.structured.orbit

abbrev track (x : L.Pt) := MulAction.orbit L.Z x

variable {x y : L.Pt} {a b : ℝ} {V : Set L.Pt}

lemma strip_track : strip x a b ⊆ track x :=
  image_subset_range ..

lemma strip_nonempty (h : a < b) : (strip x a b).Nonempty := by
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr h
  exact Nonempty.image _ ⟨(Multiplicative.ofAdd t, 1), ht⟩

lemma Cell.nonempty (c : Cell V) : V.Nonempty := by
  cases c with
  | compact x => exact ⟨x.pt,MulAction.mem_orbit_self _⟩
  | strip _ h => exact strip_nonempty h.1

lemma SmallPair.add (h : SmallPair a b) (t : ℝ) : SmallPair (a+t) (b+t) :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

lemma Away.smul (h : Away x) (z : L.Z) : Away (z • x) := by
  unfold Away
  rw [MulAction.orbit_smul]
  exact h

lemma strip_move (x : L.Pt) (a b : ℝ) (z : L.Z) :
    strip (z • x) a b = strip x (a + z.1.toAdd) (b + z.1.toAdd) := by
  apply Subset.antisymm
  · rintro _ ⟨w,h,rfl⟩
    exact ⟨w*z, ⟨add_lt_add_left h.1 _, add_lt_add_left h.2 _⟩, mul_smul ..⟩
  · rintro _ ⟨w,⟨l,r⟩,rfl⟩
    exact ⟨w*z⁻¹, ⟨lt_sub_iff_add_lt.mpr l, sub_lt_iff_lt_add.mpr r⟩,
      by simp [← mul_smul]⟩

lemma strip_preimage (x : L.Pt) (a b : ℝ) (z : L.Z) :
    (z • ·) ⁻¹' strip x a b = strip x (a - z.1.toAdd) (b - z.1.toAdd) := by
  ext y
  constructor
  · rintro ⟨w,h,e⟩
    refine ⟨z⁻¹*w, ⟨?_,?_⟩, by dsimp only at e ⊢; rw [mul_smul,e,inv_smul_smul]⟩ <;>
      simp only [Prod.fst_mul, Prod.fst_inv, toAdd_mul, toAdd_inv] <;> linarith [h.1,h.2]
  · rintro ⟨w,h,rfl⟩
    refine ⟨z*w, ⟨?_,?_⟩, mul_smul ..⟩ <;>
      simp only [Prod.fst_mul, toAdd_mul] <;> linarith [h.1,h.2]

lemma track_eq (h : (track y ∩ track x).Nonempty) : track y = track x := by
  obtain ⟨v,⟨z,rfl⟩,w,e⟩ := h
  dsimp only at e
  unfold track
  rw [← MulAction.orbit_smul z y, ← e, MulAction.orbit_smul]

lemma Cell.track_form (c : Cell V) (h : (V ∩ track x).Nonempty) :
    (¬ Away x ∧ V = track x) ∨
    (Away x ∧ ∃ a b, SmallPair a b ∧ V = Strand.strip x a b) := by
  cases c with
  | compact y =>
    have e := track_eq h
    exact .inl ⟨fun k => k (show IsCompact (track x) from e ▸ y.compact), e⟩
  | @strip y hy a b k =>
    have e := track_eq (h.mono (inter_subset_inter_left _ strip_track))
    have hx : Away x := fun u => hy (show IsCompact (track y) from e.symm ▸ u)
    obtain ⟨z,rfl⟩ : y ∈ track x := e ▸ MulAction.mem_orbit_self _
    exact .inr ⟨hx,_,_,k.add _,strip_move ..⟩

lemma Cell.preimage (c : Cell V) (z : L.Z) : Cell ((z • ·) ⁻¹' V) := by
  cases c with
  | compact x =>
    suffices e : (z • ·) ⁻¹' track x.pt = track x.pt from e.symm ▸ Cell.compact x
    ext
    constructor
    · rintro ⟨w,h⟩
      exact ⟨z⁻¹*w, by dsimp only at h ⊢; rw [mul_smul,h,inv_smul_smul]⟩
    · rintro ⟨w,rfl⟩
      exact ⟨z*w,mul_smul ..⟩
  | strip hx k => rw [strip_preimage]; exact .strip hx (k.add _)

variable [Grid L]

lemma Away.injective (h : Away x) : Function.Injective (fun z : L.Z => z • x) := by
  intro z w e
  have : w⁻¹*z = 1 := wandering h _ (by dsimp only at e; rw [mul_smul,e,inv_smul_smul])
  exact (inv_mul_eq_one.mp this).symm

lemma Away.mem (h : Away x) (z : L.Z) :
    z • x ∈ strip x a b ↔ z.1.toAdd ∈ Ioo a b := h.injective.mem_set_image

lemma Away.mem0 (h : Away x) :
    x ∈ strip x a b ↔ (0 : ℝ) ∈ Ioo a b := by simpa using h.mem (a := a) (b := b) 1

lemma open_track (x : L.Pt) : IsOpen (track x) :=
  L.open_ptOrbit x

lemma Cell.isOpen (c : Cell V) : IsOpen V := by
  cases c with
  | compact x => exact open_track x.pt
  | strip _ _ => exact Grid.isOpen _ _ (isOpen_Ioo.preimage continuous_fst.toAdd)

lemma Cell.measurable (c : Cell V) : MeasurableSet V := c.isOpen.measurableSet

omit [Grid L] in
lemma Cell.compact_closure (c : Cell V) : IsCompact (closure V) := by
  cases c with
  | compact x => rw [x.compact.isClosed.closure_eq]; exact x.compact
  | @strip x _ a b _ =>
    have k : IsCompact {z : L.Z | z.1.toAdd ∈ Icc a b} := by
      have q :=
        ((show IsCompact {t : Multiplicative ℝ | t.toAdd ∈ Icc a b} from isCompact_Icc (a := a) (b := b)).prod
          (isCompact_univ (X := L.K)))
      rw [Set.prod_univ] at q
      exact q
    have i := k.image (show Continuous (fun z : L.Z => z • x) by fun_prop)
    exact i.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono (fun _ h => Ioo_subset_Icc_self h)) i.isClosed)

lemma Cell.refine {U} (v : Cell V) (u : Cell U) (xv : x ∈ V) (xu : x ∈ U) :
    ∃ J, Cell J ∧ x ∈ J ∧ J ⊆ V ∧ J ⊆ U := by
  have xx : x ∈ track x := MulAction.mem_orbit_self _
  rcases v.track_form ⟨x,xv,xx⟩ with ⟨h,rfl⟩|⟨h,a,b,p,rfl⟩ <;>
    rcases u.track_form ⟨x,xu,xx⟩ with ⟨k,rfl⟩|⟨k,d,e,q,rfl⟩
  · exact ⟨_,v,xv,Subset.rfl,Subset.rfl⟩
  · exact (h k).elim
  · exact (k h).elim
  rw [h.mem0] at xv xu
  have hm := max_lt xv.1 xu.1
  have hn := lt_min xv.2 xu.2
  refine ⟨Strand.strip x (max a d) (min b e), ?_, ?_, ?_, ?_⟩
  · exact Cell.strip h ⟨hm.trans hn, (sub_le_sub (min_le_left ..)
      (le_max_left ..)).trans_lt p.2⟩
  · exact h.mem0.mpr ⟨hm,hn⟩
  · exact image_mono (fun _ p => Ioo_subset_Ioo (le_max_left ..) (min_le_left ..) p)
  · exact image_mono (fun _ p => Ioo_subset_Ioo (le_max_right ..) (min_le_right ..) p)

lemma cell_cover (x : L.Pt) : ∃ V, Cell V ∧ x ∈ V := by
  by_cases h : Away x
  · exact ⟨strip x (-1/1000) (1/1000), .strip h ⟨by norm_num, by norm_num⟩,
      h.mem0.mpr ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨track x, .compact ⟨x, not_not.mp h⟩, MulAction.mem_orbit_self _⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
