module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.LensBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Tangent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GapDepth

/-!
# Tangent pitch comparison

In a tangent lattice (at a prime), pitches even at equal age will
coincide. One can pair meters at any pitch. This gives the second
marginal of the lens law and shows independence of depth.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}
    {X : Type} [MeasurableSpace X] {σ : Measure X}
    {t : SlotTape R L X} {B C : Box L} {q : Probe L}
    {p : Nat.Primes} {j : ℤ} {r : ℝ}

open Meter (Binary)

section Tangent

variable {A : R.Bundle} {v : R.Place} {s : Arith.Specialization v} [s.Good]

/-- If a specialized cut splits along two others
(such as two target marker cells), and these are tangent-disjoint,
the overlap comparison is exact. -/
theorem Tangent.of_split (g : Tangent s A) {V M N : A.Cut} (hr : 0 < r)
    (hd : Disjoint (g.map M) (g.map N))
    (hs : Binary (s.sp 0 r A M) (s.sp 0 r A N) (s.sp 0 r A V))
    (hs' : Disjoint (s.sp 0 r A M) (s.sp 0 r A N)) :
    Binary (g.map M) (g.map N) (g.map V) ∧
    rk (s.sp 0 r A V ⊓ s.sp 0 r A M) = v.weight * r * rk (g.map V ⊓ g.map M) := by
  have h₁ := g.overlap hr V M
  have h₂ := g.overlap hr V N
  have h₃ := rk_sup_add_rk_inf (s.sp 0 r A V ⊓ s.sp 0 r A M)
    (s.sp 0 r A V ⊓ s.sp 0 r A N)
  have h₄ := rk_sup_add_rk_inf (g.map V ⊓ g.map M) (g.map V ⊓ g.map N)
  rw [hs, (hs'.mono inf_le_right inf_le_right).eq_bot, Arith.rk_sb_bot, add_zero,
    s.rk_sp, Arith.width, sub_zero, max_eq_left hr.le, ← g.rk_map V] at h₃
  rw [(hd.mono inf_le_right inf_le_right).eq_bot, g.rk_bot, add_zero] at h₄
  have h₅ : (g.map V ⊓ g.map M) ⊔ (g.map V ⊓ g.map N) = g.map V := by
    apply eq_of_le_of_rk_ge (sup_le inf_le_left inf_le_left)
    apply (mul_le_mul_iff_right₀ (mul_pos v.weight_pos hr)).mp
    rw [h₄, mul_add, h₃]
    exact add_le_add h₁ h₂
  refine ⟨h₅, le_antisymm h₁ ?_⟩
  rw [h₅] at h₄
  rw [h₄, mul_add] at h₃
  exact le_of_add_le_add_right (h₃.le.trans (add_le_add le_rfl h₂))

theorem tangent_nonempty [Arith.Excess R] [Arith.IsDense R] :
    Nonempty (Tangent s A) :=
  tangent_nonempty_aux (s.monotoneOn_gap)

end Tangent

namespace SlotTape

def atTan (t : SlotTape R L X) (g : Tangent (P.spec p) t.base) (B : Box L) :=
  (t.mark B).image g.map

namespace Valid

variable (v : t.Valid P U σ) (g : Tangent (P.spec p) t.base)
include v

theorem specializes_tan (hp : p ∈ U) (hb : B.mass < t.width) :
    (t.mark B).Image g.map :=
  PMeter.image_of_disjoint g.map fun _ hs =>
    g.disjoint fun _ hr => (v.specializes hp hb hr).disjoint hs

theorem atTan_cell (hp : p ∈ U) (hb : B.mass < t.width) (s) :
    (t.atTan g B).cell s = g.map ((t.mark B).cell s) :=
  (v.specializes_tan g hp hb).cell s

theorem atTan_carrier (hp : p ∈ U) (hb : B.mass < t.width) :
    (t.atTan g B).carrier = g.map (t.slot B) :=
  (v.specializes_tan g hp hb).carrier.trans (congrArg _ (v.carrier hb))

theorem atTan_mono (hp : p ∈ U) (hle : B ≤ C) (hc : C.mass < t.width) :
    t.atTan g B ≤ t.atTan g C :=
  (v.specializes_tan g hp ((mass_mono hle).trans_lt hc)).mono
    (v.specializes_tan g hp hc) g.map.monotone (v.mark_mono hle hc)

variable [(P.spec p).Good]

theorem tan_pitch (hp : p ∈ U) (hb : B.mass < t.width) (j : ℤ) :
    g.map (t.slot (pitch B p j)) = g.map (t.slot B) := by
  have hc : (pitch B p j).mass < t.width := by rwa [pitch_mass]
  have hr : rk (g.map (t.slot (pitch B p j))) = rk (g.map (t.slot B)) := by
    rw [g.rk_map, g.rk_map, v.rk_slot hc.le, v.rk_slot hb.le, pitch_mass]
  suffices rk (g.map (t.slot (pitch B p j)) ⊔ g.map (t.slot B)) ≤ rk (g.map (t.slot B)) from
    (eq_of_le_of_rk_ge le_sup_left (this.trans hr.ge)).trans
      (eq_of_le_of_rk_ge le_sup_right this).symm
  rw [g.rk_map, v.rk_slot hb.le]
  by_contra! hx
  have hmin := lt_min hb ((lt_div_iff₀' v.mult_pos).mpr hx)
  rw [← pitch_mass B p j] at hmin
  obtain ⟨D,hD,ha,hm⟩ := enlarge _ hmin
  obtain ⟨hfit,hd⟩ := lt_min_iff.mp hm
  have h : t.Reads U p j B D (aperture p j B D.age) :=
    ⟨⟨hD.ge,ha,aperture_pos p j (B := B) ha,le_rfl⟩, hp,hb,hfit⟩
  apply not_le.mpr ((lt_div_iff₀' v.mult_pos).mp hd)
  rw [← v.rk_slot hfit.le, ← g.rk_map]
  apply rk_mono
  exact sup_le (g.map.monotone (v.mono h.pitch_le hfit.le))
    (g.le_of_sp_le h.pos (v.lens_pair_sp h))

theorem atTan_carrier_pitch (hp : p ∈ U) (hb : B.mass < t.width) (j : ℤ) :
    (t.atTan g (pitch B p j)).carrier = (t.atTan g B).carrier := by
  rw [v.atTan_carrier g hp (by rwa [pitch_mass]), v.atTan_carrier g hp hb, v.tan_pitch g hp hb]

/-- Transfer of a splitting incidence to the pitch of equal age. -/
theorem splits_pitch (h : t.Reads U p j B C r) {V} (hV : V ≤ t.slot B)
    (hs : (t.markAt P p r C).Splits (P.sp p 0 r t.base V)) :
    (t.atTan g (pitch B p j)).Splits (g.map V) ∧
    ∀ {s}, MeasurableSet s →
      rk (P.sp p 0 r t.base V ⊓ P.sp p 0 r t.base ((t.mark C).cell s)) =
        (P.place p).weight * r * rk (g.map V ⊓ g.map ((t.mark (pitch B p j)).cell s)) := by
  have k : g.map V ≤ (t.atTan g (pitch B p j)).carrier := by
    rw [v.atTan_carrier_pitch g h.mem h.src, v.atTan_carrier g h.mem h.src]
    exact g.map.monotone hV
  have m := v.atTan_mono g h.mem h.pitch_le h.tgt
  have hg := fun (s) (he : MeasurableSet s) =>
    g.of_split (V := V) h.pos
      ((v.specializes_tan g h.mem h.tgt).disjoint he)
      (by
        have hh := hs.binary he
        rw [v.markAt_cell h.mem h.tgt h.pos, v.markAt_cell h.mem h.tgt h.pos] at hh
        exact hh)
      ((v.specializes h.mem h.tgt h.pos).disjoint he)
  constructor
  · refine (PMeter.splits_iff_of_le m).mpr ⟨fun s he => ?_, k⟩
    rw [v.atTan_cell g h.mem h.tgt, v.atTan_cell g h.mem h.tgt]
    exact (hg s he).1
  · intro s he
    rw [← v.atTan_cell g h.mem (B := pitch B p j) (by rw [pitch_mass]; exact h.src),
      ← PMeter.inf_cell_of_le m, ← inf_assoc, inf_eq_left.mpr k,
      v.atTan_cell g h.mem h.tgt]
    exact (hg s he).2

theorem commute_pitch (hp : p ∈ U) (hb : B.mass < t.width) (j : ℤ) :
    (t.atTan g B).Commute (t.atTan g (pitch B p j)) := by
  obtain ⟨C, r, h⟩ := exists_reads hp j hb
  refine PMeter.Commute.symm ⟨v.atTan_carrier_pitch g hp hb j, fun s _ => ?_⟩
  rw [v.atTan_cell g hp hb]
  exact (v.splits_pitch g h (v.cell_le hb _) (by
    rw [← v.markAt_cell hp hb h.pos]
    exact (v.fits h).splits_cell s)).1

theorem tan_overlap (h : t.Reads U p j B C r) {s s'} (hs : MeasurableSet s)
    (hs' : MeasurableSet s') :
    rk ((t.atTan g B).cell s ⊓ (t.atTan g (pitch B p j)).cell s') =
      t.mult * B.mass * (t.lensPair P p r B C).law.real (s ×ˢ s') := by
  apply mul_left_cancel₀ (mul_pos (P.place p).weight_pos h.pos).ne'
  rw [v.atTan_cell g h.mem h.src, v.atTan_cell g h.mem (by rw [pitch_mass]; exact h.src),
    ← mul_assoc ((P.place p).weight * r), ← v.lensPair_rk_rect h hs hs']
  exact ((v.splits_pitch g h (v.cell_le h.src _) (by
    rw [← v.markAt_cell h.mem h.src h.pos]
    exact (v.fits h).splits_cell s)).2 hs').symm

include g in
/-- Second marginal via tangent. -/
theorem lensPair_map_snd_of_tan (h : t.Reads U p j B C r) :
    (t.lensPair P p r B C).law.map Prod.snd = σ := by
  have := v.prob
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_snd hs, ← univ_prod]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply mul_left_cancel₀ (mul_pos v.mult_pos B.mass_pos).ne'
  have hq : (pitch B p j).mass < t.width := (pitch_mass ..).trans_lt h.src
  change _ * (t.lensPair P p r B C).law.real _ = _ * σ.real s
  rw [← v.tan_overlap g h .univ hs, PMeter.cell_univ,
    ← v.atTan_carrier_pitch g h.mem h.src j, inf_eq_right.mpr (PMeter.cell_le ..),
    v.atTan_cell g h.mem hq, g.rk_map, v.rk_cell hq hs, pitch_mass]

include g in
theorem lensPair_law_eq_of_tan (h : t.Reads U p j B C r) {C' r'} (h' : t.Reads U p j B C' r') :
    (t.lensPair P p r B C).law = (t.lensPair P p r' B C').law := by
  apply Measure.ext_prod
  intro s s' hs hs'
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply mul_left_cancel₀ (mul_pos v.mult_pos B.mass_pos).ne'
  exact (v.tan_overlap g h hs hs').symm.trans (v.tan_overlap g h' hs hs')

variable [Arith.Excess R] [Arith.IsDense R]

theorem lensPair_map_snd (h : t.Reads U p j B C r) :
    (t.lensPair P p r B C).law.map Prod.snd = σ :=
  v.lensPair_map_snd_of_tan tangent_nonempty.some h

theorem lensPair_law_eq (h : t.Reads U p j B C r) {C' r'} (h' : t.Reads U p j B C' r') :
    (t.lensPair P p r B C).law = (t.lensPair P p r' B C').law :=
  v.lensPair_law_eq_of_tan tangent_nonempty.some h h'

end Valid
end SlotTape
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
