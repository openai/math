module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Tape
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Boxes
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotScalar.Valid.Rank
public import OAI.NumberTheory.Langlands.PartialRankMono
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Reading a slot tape on a lens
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

theorem aperture_pos (p : Nat.Primes) (j : ℤ) {a : ℝ} (ha : B.age < a) :
    0 < aperture p j B a :=
  mul_pos (mul_pos (sub_pos.mpr ha) (lt_min (Real.exp_pos _) (Real.exp_pos _))) (logPrime_pos p)

/-- The pitched box (equal age). -/
def pitch (B : Box L) (p : Nat.Primes) (j : ℤ) := B.shift (j * logPrime p)

@[simp] theorem pitch_mass (B : Box L) (p : Nat.Primes) (j : ℤ) :
    (pitch B p j).mass = B.mass := mass_shift ..

theorem Lens.pitch_le (h : Lens p j B C r) : pitch B p j ≤ C := ⟨h.band, h.age.le⟩

/-- Slightly larger fitting box (same band). -/
theorem enlarge (B : Box L) {d : ℝ} (hb : B.mass < d) :
    ∃ C : Box L, C.band = B.band ∧ B.age < C.age ∧ C.mass < d := by
  obtain ⟨m,h₁,h₂⟩ := exists_between hb
  exact ⟨boxOn B.band m (B.mass_pos.trans h₁), rfl, (lt_div_iff₀ B.band.len_pos).mpr h₁,
    by rwa [boxOn_mass]⟩

namespace SlotTape

theorem exists_reads (hp : p ∈ U) (j : ℤ) (hb : B.mass < t.width) :
    ∃ C r, t.Reads U p j B C r := by
  obtain ⟨C,he,ha,hc⟩ := enlarge (pitch B p j) (by rwa [pitch_mass])
  exact ⟨C, _, ⟨⟨he.ge, ha, aperture_pos (B := B) p j ha, le_rfl⟩, hp, hb, hc⟩⟩

namespace Valid

variable (v : t.Valid P U σ)
include v

theorem cell_le (hb : B.mass < t.width) (s) : (t.mark B).cell s ≤ t.slot B :=
  ((t.mark B).cell_le s).trans (v.carrier hb).le

theorem rk_cell (hb : B.mass < t.width) {s} (hs : MeasurableSet s) :
    rk ((t.mark B).cell s) = (t.mult * B.mass) * σ.real s := by
  simpa only [v.law hb, v.carrier hb, v.rk_slot hb.le, Sb.rk_bot, sub_zero]
    using (t.mark B).rk_cell hs

theorem markAt_cell (hp : p ∈ U) (hb : B.mass < t.width) (hr : 0 < r) (s) :
    (t.markAt P p r B).cell s = P.sp p 0 r t.base ((t.mark B).cell s) :=
  (v.specializes hp hb hr).cell s

theorem markAt_carrier (hp : p ∈ U) (hb : B.mass < t.width) (hr : 0 < r) :
    (t.markAt P p r B).carrier = P.sp p 0 r t.base (t.slot B) :=
  (v.specializes hp hb hr).carrier.trans (congrArg _ (v.carrier hb))

theorem lensPair_fst (h : t.Reads U p j B C r) :
    (t.lensPair P p r B C).fst = t.markAt P p r B :=
  (v.fits h).fst

theorem lensPair_snd (h : t.Reads U p j B C r) :
    (t.lensPair P p r B C).snd ≤ t.markAt P p r C :=
  (v.fits h).snd

theorem lensPair_carrier (h : t.Reads U p j B C r) :
    (t.lensPair P p r B C).carrier = P.sp p 0 r t.base (t.slot B) :=
  (v.fits h).carrier_pair.trans (v.markAt_carrier h.mem h.src h.pos)

theorem lensPair_rect (h : t.Reads U p j B C r) {s s'} (hs : MeasurableSet s)
    (hs' : MeasurableSet s') :
    (t.lensPair P p r B C).cell (s ×ˢ s') =
      P.sp p 0 r t.base ((t.mark B).cell s) ⊓ P.sp p 0 r t.base ((t.mark C).cell s') := by
  rw [lensPair, (v.fits h).cell_pair hs hs', v.markAt_cell h.mem h.src h.pos,
    v.markAt_cell h.mem h.tgt h.pos]

theorem lens_pair_sp (h : t.Reads U p j B C r) :
    P.sp p 0 r t.base (t.slot B) ≤ P.sp p 0 r t.base (t.slot C) := by
  rw [← v.markAt_carrier h.mem h.src h.pos, ← v.markAt_carrier h.mem h.tgt h.pos]
  exact (v.fits h).le

variable [(P.spec p).Good]

theorem rk_sp (hb : B.mass ≤ t.width) (hr : 0 < r) :
    rk (P.sp p 0 r t.base (t.slot B)) = (P.place p).weight * r * (t.mult * B.mass) := by
  rw [PrimePlaces.sp, (P.spec p).rk_sp, Arith.width, sub_zero, max_eq_left hr.le, v.rk_slot hb]

theorem markAt_mono (hp : p ∈ U) (hle : B ≤ C) (hc : C.mass < t.width) (hr : 0 < r) :
    t.markAt P p r B ≤ t.markAt P p r C :=
  (v.specializes hp ((mass_mono hle).trans_lt hc) hr).mono
    (v.specializes hp hc hr) ((P.spec p).sp_mono ..) (v.mark_mono hle hc)

theorem markAt_law (hp : p ∈ U) (hb : B.mass < t.width) (hr : 0 < r) :
    (t.markAt P p r B).law = σ :=
  ((v.specializes hp hb hr).law_image ((P.spec p).spMono ..) (by
    rw [Arith.Specialization.spMono_scale, Arith.width, sub_zero, max_eq_left hr.le]
    exact mul_pos (P.place p).weight_pos hr)).trans (v.law hb)

theorem lensPair_map_fst (h : t.Reads U p j B C r) :
    (t.lensPair P p r B C).law.map Prod.fst = σ := by
  rw [← PMeter.law_fst, v.lensPair_fst h, v.markAt_law h.mem h.src h.pos]

theorem lensPair_prob (h : t.Reads U p j B C r) :
    IsProbabilityMeasure (t.lensPair P p r B C).law := by
  refine ⟨?_⟩
  simpa only [← v.lensPair_map_fst h, Measure.map_apply measurable_fst MeasurableSet.univ,
    preimage_univ] using v.prob.measure_univ

theorem lensPair_rk_cell (h : t.Reads U p j B C r) {E} (hE : MeasurableSet E) :
    rk ((t.lensPair P p r B C).cell E) =
      ((P.place p).weight * r * (t.mult * B.mass)) * (t.lensPair P p r B C).law.real E := by
  simpa only [Arith.rk_sb_bot, sub_zero, v.lensPair_carrier h, v.rk_sp h.src.le h.pos]
    using (t.lensPair P p r B C).rk_cell hE

theorem lensPair_rk_rect (h : t.Reads U p j B C r) {s s'} (hs : MeasurableSet s)
    (hs' : MeasurableSet s') :
    rk (P.sp p 0 r t.base ((t.mark B).cell s) ⊓ P.sp p 0 r t.base ((t.mark C).cell s')) =
      ((P.place p).weight * r * (t.mult * B.mass)) *
        (t.lensPair P p r B C).law.real (s ×ˢ s') := by
  rw [← v.lensPair_rect h hs hs', v.lensPair_rk_cell h (hs.prod hs')]

theorem lensPair_mono (h : t.Reads U p j B C r) {B' C' : Box L} {j'}
    (h' : t.Reads U p j' B' C' r) (hb : B ≤ B') (hc : C ≤ C') :
    t.lensPair P p r B C ≤ t.lensPair P p r B' C' :=
  (v.fits h).pair_le (v.fits h') (v.markAt_mono h.mem hb h'.src h.pos)
    (v.markAt_mono h.mem hc h'.tgt h.pos)

end Valid
end SlotTape
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
