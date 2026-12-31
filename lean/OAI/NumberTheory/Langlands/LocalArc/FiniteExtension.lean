module

public import OAI.NumberTheory.Langlands.MoveFinite
public import OAI.NumberTheory.Langlands.FullFiniteContact.FiniteContact
public import OAI.NumberTheory.Langlands.UpperRam.RamExtension
import OAI.NumberTheory.Langlands.ContactTransport
import OAI.NumberTheory.Langlands.KernelExtension

/-!
# Finite kernel field passage and outside term
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace LocalArc
open _root_.MeasureTheory _root_.Topology Set
open scoped Pointwise ENNReal
open WeilDegree

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [FullLocal K] [FullLocalBasic K] [FullLocalMoveFinite K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {v : FinPlace F} {P : Prolong K ι v} {w : FinPlace E} {Q : Prolong K ι' w}
  (b : LocalArc P Q)

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] in
private lemma range_mapFin :
    Set.range b.mapFin = range b.mapW ×ˢ univ := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨x,y⟩,e⟩
    exact ⟨⟨_,congrArg Prod.fst e⟩,trivial⟩
  · rintro ⟨⟨z,rfl⟩,-⟩
    exact ⟨(z,y),rfl⟩

/-- The finite contact formula extends up to a finite extension. -/
theorem finite_contact_extension (hb : b.StrictFinite)
    {e δ : ℕ} {g : ℝ ≃o ℝ}
    (h : UpperRam.Extension b.mapW g e δ)
    (hn : absDegree w.Comp = e * h.compatible.d * absDegree v.Comp)
    (hP : ∀ m : ℕ, P.fieldContact.restrict {z | z.1.toAdd = m * Real.log v.q} =
      ENNReal.ofReal (Real.log v.q) • mapOffOne P.locFin (kernelSlice P.W m))
    (m : ℕ) :
    Q.fieldContact.restrict {z | z.1.toAdd = m * Real.log w.q} =
      ENNReal.ofReal (Real.log w.q) • mapOffOne Q.locFin (kernelSlice Q.W m) := by
  have hlog : Real.log w.q = h.compatible.d * Real.log v.q := by
    rw [← Q.q_eq, h.compatible.q_eq, P.q_eq, Nat.cast_pow, Real.log_pow]
  refine ext_offOne ?_ fun s hs h1 => ?_
  · rw [Measure.smul_apply, mapOffOne_one, smul_zero]
    exact (Measure.restrict_le_self _).trans (Q.good_fieldContact.finite.zero.le) |>.antisymm bot_le
  let t := ↑(h.compatible.d * m) * Real.log v.q
  have he : m * Real.log w.q = t := by unfold t; rw [hlog, Nat.cast_mul]; ring
  let A : Set (ZF K ι) := {z | z.1.toAdd = t}
  rw [he]
  change Q.fieldContact.restrict (b.a.map ⁻¹' A) s = _
  have hm := b.a.map_isOpenEmbedding.measurableEmbedding
  have hs' := hm.measurableSet_image' hs
  have h1' : 1 ∉ b.a.map '' s := by
    rintro ⟨z,hz,hz1⟩
    exact h1 ((hm.injective (hz1.trans (map_one _).symm)) ▸ hz)
  let B := P.locFin ⁻¹' (b.a.map '' s)
  have hB : MeasurableSet B := hs'.preimage (by fun_prop)
  have hBB : Q.locFin ⁻¹' s = b.mapFin ⁻¹' B := by
    ext x; simp [B, hb.locFin_mapFin, hm.injective.mem_set_image]
  have hBR : B ⊆ range b.mapW ×ˢ univ := by
    rw [← range_mapFin]
    exact fun _ hx => (b.mem_range_mapFin _).mpr (image_subset_range _ _ hx)
  have hmap : Measure.map b.mapFin _ = _ := h.map_kernelSlice m
  rw [Measure.restrict_apply hs, b.fieldContact_comap hn, Measure.smul_apply, hm.comap_apply,
      image_inter_preimage, ← Measure.restrict_apply hs',
      show P.fieldContact.restrict A = _ from hP _, Measure.smul_apply, Measure.smul_apply,
      mapOffOne_apply (by fun_prop) hs' h1', mapOffOne_apply (by fun_prop) hs h1, hBB,
      ← Measure.map_apply (by fun_prop) hB, hmap, Measure.smul_apply,
      Measure.restrict_apply hB, inter_eq_left.mpr hBR,
      hlog, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  simp only [nsmul_eq_mul, Nat.cast_mul, smul_eq_mul, B]
  ring

theorem finite_outside_relative [FullFiniteContact K] {g : ℝ ≃o ℝ} {e δ : ℕ}
    (h : UpperRam.Extension b.mapW g e δ) :
    ((e * h.compatible.d : ℕ) : ℝ≥0∞) *
      P.fieldContact {z | z.1 = 1 ∧ z ∉ range b.a.map} =
    δ * ENNReal.ofReal (Real.log w.q) := by
  have hlog : Real.log w.q = h.compatible.d * Real.log v.q := by
    rw [← Q.q_eq, h.compatible.q_eq, P.q_eq, Nat.cast_pow, Real.log_pow]
  have hp : P.fieldContact.restrict {z | z.1 = 1} =
      ENNReal.ofReal (Real.log v.q) • mapOffOne P.locFin (kernelSlice P.W 0) := by
    simpa only [Nat.cast_zero, zero_mul] using! FullFiniteContact.formula P 0
  have hs := b.a.map_isOpenEmbedding.isOpen_range.measurableSet.compl
  have he : P.locFin ⁻¹' (range b.a.map)ᶜ = (range b.mapW)ᶜ ×ˢ univ := by
    ext x; simp [← b.mem_range_mapFin, range_mapFin]
  change _ * P.fieldContact ({z | z.1 = 1} ∩ (range b.a.map)ᶜ) = _
  rw [inter_comm, ← Measure.restrict_apply hs, hp, Measure.smul_apply,
    mapOffOne_apply (by fun_prop) hs (fun he => he ⟨_,map_one _⟩), he,
    hlog, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, Nat.cast_mul,
    smul_eq_mul, ← h.outside_kernelSlice]
  ring

theorem finite_outside_rat [FullFiniteContact K] {ι₀ : ClosureHom ℚ ℚ} {p : FinPlace ℚ}
    {P₀ : Prolong K ι₀ p} (b : LocalArc P₀ Q) {g : ℝ ≃o ℝ} {e δ : ℕ}
    (h : UpperRam.Extension b.mapW g e δ)
    (hn : absDegree w.Comp = e * h.compatible.d * absDegree p.Comp) :
    (absDegree w.Comp : ℝ≥0∞) *
      Q.pt.contact {z | z.1 = 1 ∧ z.2 ∉ KF K ι'} =
    δ * ENNReal.ofReal (Real.log w.q) := by
  let i := ZF.subtype K ι₀
  let j := ZF.subtype K ι'
  let c := fun z : TimeGroup K => (1,b.a.k) * z * (1,b.a.k)⁻¹
  have hc : Function.Injective c := fun _ _ h => mul_left_cancel (mul_right_cancel h)
  have hi : MeasurableEmbedding i := (ZF.subtype_isOpenEmbedding _ _).measurableEmbedding
  let B := {z | z.1 = 1 ∧ z ∉ range b.a.map}
  have hm : MeasurableSet B := (measurableSet_eq_fun measurable_fst measurable_const).inter
    b.a.map_isOpenEmbedding.isOpen_range.measurableSet.compl
  have he : c ⁻¹' (i '' B) = {z | z.1 = 1 ∧ z.2 ∉ KF K ι'} := by
    ext z
    obtain ⟨y,hy⟩ := ZF.subtype_surjective K ι₀ (c z)
    change i y = c z at hy
    have ht : y.1 = z.1 := by simpa [c,i] using congrArg Prod.fst hy
    have hr : y ∈ range b.a.map ↔ z ∈ range j := by
      refine exists_congr fun x => ?_
      rw [← hi.injective.eq_iff, hy, show i (b.a.map x) = c (j x) from b.a.subtype_map x,
        hc.eq_iff]
    rw [mem_preimage, ← hy, hi.injective.mem_set_image]
    have hj : z ∈ range j ↔ z.2 ∈ KF K ι' := TimeGroup.mem_range_incl _ z
    simp only [B, mem_ofPred, ht, hr, hj]
  rw [hn, Nat.cast_mul, mul_assoc, ← b.finite_outside_relative h, P₀.fieldContact_eq,
      Measure.smul_apply, hi.comap_apply, ← PlacePt.transport_contact b.carries,
      Measure.map_apply (by fun_prop) (hi.measurableSet_image' hm), he, nsmul_eq_mul]
