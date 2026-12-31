module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ProfileDegree

/-! Compact orbit support slices. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open TopologicalSpace
open scoped CompactlySupported

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  (L : T.Level) [L.CompactLaws]

abbrev Pitch := Option Nat.Primes

variable (s : Finset Pitch)

/-- Compact union of finitely many compact orbits. -/
def venue : Compacts L.CompactPt where
  carrier := {x | x.label ∈ s}
  isCompact' := by
    have : {x : L.CompactPt | x.label ∈ s} = ⋃ v ∈ s, {x | x.label = v} := by ext; simp
    rw [this]
    exact s.finite_toSet.isCompact_biUnion (fun _ _ => CompactPt.isCompact_label _)

theorem mem_venue (x) : x ∈ L.venue s ↔ x.label ∈ s := .rfl

theorem isOpen_venue : IsOpen (L.venue s : Set L.CompactPt) :=
  CompactPt.isLocallyConstant_label (L := L) s

/-- Unit envelope on the slice. -/
def octave : C_c(L.CompactPt, ℝ) := ∑ v ∈ s, L.cycleUnit v

open Classical in
theorem octave_apply (x) : L.octave s x = if x.label ∈ s then 1 else 0 := by
  simp [octave, CompactlySupportedContinuousMap.sum_apply, cycleUnit_apply]

theorem octave_nonneg : 0 ≤ L.octave s := by
  intro x; change 0 ≤ L.octave s x
  rw [octave_apply]
  split <;> norm_num

theorem divDeg_octave : L.divDeg (L.octave s) = s.card := by simp [octave, divDeg_unit]

variable {s} {v : Pitch}

theorem unit_nonneg (v) : 0 ≤ L.cycleUnit v := by
  intro x; change 0 ≤ L.cycleUnit v x; rw [cycleUnit_apply]; split <;> norm_num

theorem unit_le (hv : v ∈ s) : L.cycleUnit v ≤ L.octave s :=
  Finset.single_le_sum (fun v _ => L.unit_nonneg v) hv

theorem unit_le_scale (hv : v ∈ s) {a b : ℝ} (h : |a| ≤ b) :
    |a • L.cycleUnit v| ≤ b • L.octave s := by
  intro x
  change |a * L.cycleUnit v x| ≤ b * L.octave s x
  rw [abs_mul, abs_of_nonneg (show 0 ≤ L.cycleUnit v x from L.unit_nonneg v x)]
  exact mul_le_mul h (L.unit_le hv x) (L.unit_nonneg v x) ((abs_nonneg _).trans h)

variable (s)

/-- Profile strictly positive on a venue, zero elsewhere. -/
structure Forte (p : C_c(L.CompactPt, ℝ)) : Prop where
  pos (x : L.CompactPt) : x.label ∈ s → 0 < p x
  off (x : L.CompactPt) : x.label ∉ s → p x = 0

theorem forte_octave : L.Forte s (L.octave s) :=
  ⟨fun x hx => by rw [octave_apply,ite_eq_left hx]; exact zero_lt_one,
   fun x hx => by rw [octave_apply,ite_eq_right hx]⟩

variable {L s} {p q : C_c(L.CompactPt, ℝ)}

theorem Forte.tsupport (h : L.Forte s p) : _root_.tsupport p ⊆ L.venue s :=
  closure_minimal (fun x hx => by_contra fun hn => hx (h.off x hn))
    (L.venue s).isCompact.isClosed

omit [L.CompactLaws] in
theorem Forte.nonneg (h : L.Forte s p) : 0 ≤ p := by
  intro x
  by_cases hx : x.label ∈ s
  · exact (h.pos x hx).le
  · exact (h.off x hx).ge

theorem Forte.lower (h : L.Forte s p) : ∃ δ : ℝ, 0 < δ ∧ δ • L.octave s ≤ p := by
  obtain ⟨δ,hδ,h⟩ := (L.venue s).isCompact.exists_forall_le' p.continuous.continuousOn
    (fun x hx => h.pos x hx)
  refine ⟨δ,hδ,fun x => ?_⟩
  change δ * L.octave s x ≤ p x
  rw [octave_apply]
  split
  · rw [mul_one]; exact h x ‹_›
  · rw [mul_zero]; exact ‹L.Forte s p›.nonneg x

theorem Forte.degree_pos (h : L.Forte s p) (hs : s.Nonempty) : 0 < L.divDeg p := by
  obtain ⟨δ,hδ,h⟩ := h.lower
  refine lt_of_lt_of_le ?_ (L.divDeg_mono h)
  rw [map_smul, divDeg_octave]
  exact mul_pos hδ (Nat.cast_pos.mpr hs.card_pos)

/-- Every profile is a difference of two strictly positive profiles
on a finite union including a specified orbit. -/
theorem forte_split (p : C_c(L.CompactPt, ℝ)) (v : Pitch) :
    ∃ s, v ∈ s ∧ ∃ p₁ p₂, L.Forte s p₁ ∧ L.Forte s p₂ ∧ p = p₁ - p₂ := by
  classical
  have h := Grade.finite_labels CompactPt.isLocallyConstant_label p.hasCompactSupport
  let s := insert v h.toFinset
  let p₂ := L.octave s + |p|
  have off (x : L.CompactPt) (hx : x.label ∉ s) : p x = 0 := by
    by_contra hn
    exact hx (Finset.mem_insert_of_mem (h.mem_toFinset.mpr ⟨_,subset_tsupport _ hn,rfl⟩))
  have hb : L.Forte s p₂ := by
    constructor
    · intro x hx; exact add_pos_of_pos_of_nonneg ((L.forte_octave s).pos _ hx) (abs_nonneg _)
    · intro x hx
      change L.octave s x + |p x| = 0
      rw [(L.forte_octave s).off _ hx,off _ hx,abs_zero,add_zero]
  refine ⟨s,Finset.mem_insert_self ..,p₂+p,p₂,?_,hb,(add_sub_cancel_left ..).symm⟩
  constructor
  · intro x hx
    change 0 < L.octave s x + |p x| + p x
    linarith [(L.forte_octave s).pos _ hx, neg_abs_le (p x)]
  · intro x hx
    change p₂ x + p x = 0
    rw [hb.off _ hx, off _ hx, add_zero]

variable (L)

/-- Remove the degree using a reference pitch. -/
def tune (v : Pitch) : C_c(L.CompactPt, ℝ) →ₗ[ℝ] C_c(L.CompactPt, ℝ) :=
  LinearMap.id - L.divDeg.smulRight (L.cycleUnit v)

theorem tune_apply (v : Pitch) (p) : L.tune v p = p - L.divDeg p • L.cycleUnit v := rfl

variable {L}

theorem tune_bound {ε : ℝ} (hp : |p| ≤ ε • L.octave s) (hv : v ∈ s) :
    |L.tune v p| ≤ (ε * (1 + s.card)) • L.octave s := by
  have lo := L.divDeg_mono (neg_le_neg hp |>.trans (show -|p| ≤ p from fun x => neg_abs_le (p x)))
  have hi := L.divDeg_mono ((le_abs_self p).trans hp)
  rw [map_neg] at lo
  rw [map_smul, divDeg_octave] at lo hi
  rw [tune_apply,mul_add,mul_one,add_smul ε _ (L.octave s)]
  intro x
  exact (abs_sub (p x) _).trans
    (add_le_add (hp x) (L.unit_le_scale hv (abs_le.mpr ⟨lo,hi⟩) x))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
