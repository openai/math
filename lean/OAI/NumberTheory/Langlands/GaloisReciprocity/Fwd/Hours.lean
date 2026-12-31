module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.TangentLens
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Incidence
import OAI.NumberTheory.Langlands.Meter.Joint

/-!
# Hour laws

At a slot and a place, one can put *all pitches together* in a
single law. Pair marginals for any two pitches are computed on lenses
of the corresponding displacement. In fact this works also for
incidence relative to optics.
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

theorem pitch_zero (B : Box L) (p : Nat.Primes) : pitch B p 0 = B := by
  ext <;> simp [pitch]

theorem pitch_pitch (B : Box L) (p : Nat.Primes) (i j : ℤ) :
    pitch (pitch B p i) p j = pitch B p (i+j) := by
  ext <;> simp [pitch, add_mul, add_assoc]

def two (i j : ℤ) (x : ℤ → X) := (x i, x j)

theorem measurable_two (i j : ℤ) : Measurable (two (X := X) i j) :=
  (measurable_pi_apply i).prodMk (measurable_pi_apply j)

theorem real_map {Y : Type} [MeasurableSpace Y] {f : X → Y} (hf : Measurable f)
    {v} (hv : MeasurableSet v) : (σ.map f).real v = σ.real (f ⁻¹' v) := by
  rw [Measure.real,Measure.map_apply hf hv]; rfl

theorem of_real {μ : Measure X} [IsFiniteMeasure σ] [IsFiniteMeasure μ] {s}
    (h : σ.real s = μ.real s) : σ s = μ s :=
  (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

namespace SlotTape

/-- Joint tangent pitch laws at `B`, one for each optic, not normalized
(the unrestricted law has mass multiplier times slot mass). -/
structure Hours (t : SlotTape R L X) (P : PrimePlaces R) (U : Set Nat.Primes)
    (p : Nat.Primes) (B : Box L) (ν : t.base.Cut → Measure (ℤ → X)) : Prop where
  finite (I) : IsFiniteMeasure (ν I)
  mono {I J} : t.Optic I → t.Optic J → I ≤ J → ν I ≤ ν J
  single {I} : t.Optic I → ∀ j {s}, MeasurableSet s →
    (ν I).real ((· j) ⁻¹' s) = rk (I ⊓ (t.mark (pitch B p j)).cell s)
  rect {I} : t.Optic I → ∀ {i j C r}, t.Reads U p (j-i) (pitch B p i) C r →
    ∀ {s u}, MeasurableSet s → MeasurableSet u →
      (P.place p).weight * r * (ν I).real (two i j ⁻¹' (s ×ˢ u)) =
        (t.incident P p r (pitch B p i) C I).measure.real (s ×ˢ u)

namespace Valid

variable (v : t.Valid P U σ) (g : Tangent (P.spec p) t.base) {I : t.base.Cut}
include v

private theorem tan_inf_slot (hi : t.Optic I) (hp : p ∈ U) (hb : B.mass < t.width) :
    g.map (I ⊓ t.slot B) = g.map I ⊓ g.map (t.slot B) := by
  obtain ⟨_,hc,ho⟩ := partner_off v.short hb p
  exact g.map.map_inf_binary (g.disjoint fun _ hr => v.local_pair hp hc ho hr) (hi.split hc)

private theorem tan_inf_cell (hi : t.Optic I) (hp : p ∈ U) (hb : B.mass < t.width)
    {s} (hs : MeasurableSet s) :
    g.map (I ⊓ (t.mark B).cell s) = g.map I ⊓ g.map ((t.mark B).cell s) := by
  have e := g.map.map_inf_binary ((v.specializes_tan g hp hb).disjoint hs)
    ((hi.splits hb).binary hs)
  have hl := v.cell_le hb s
  rw [inf_assoc, inf_eq_right.mpr hl, v.tan_inf_slot g hi hp hb, inf_assoc,
    inf_eq_right.mpr (g.map.monotone hl)] at e
  exact e

variable [(P.spec p).Good]

private theorem rect (hi : t.Optic I) (h : t.Reads U p j B C r)
    {s u} (hs : MeasurableSet s) (hu : MeasurableSet u) :
    (t.incident P p r B C I).measure.real (s ×ˢ u) =
      (P.place p).weight * r *
        rk ((g.map I ⊓ g.map ((t.mark B).cell s)) ⊓ g.map ((t.mark (pitch B p j)).cell u)) := by
  have e := v.lensPair_splits hi h
  rw [lensPair, (v.fits h).splits_pair] at e
  have z := e.2.inf ((v.fits h).splits_cell s)
  have a := v.cell_le h.src s
  have b : P.sp p 0 r t.base ((t.mark B).cell s) ≤ P.sp p 0 r t.base (t.slot B) :=
    ((P.spec p).spMono ..).monotone a
  rw [v.sp_inf_slot hi h.mem h.src h.pos, inf_assoc, v.markAt_cell h.mem h.src h.pos,
    inf_eq_right.mpr b, ← v.sp_inf_cell hi h.mem h.src h.pos hs] at z
  rw [PMeter.measureReal_apply _ (hs.prod hu), Arith.rk_sb_bot, sub_zero,
    v.incident_cell hi h, v.lensPair_rect h hs hu, ← inf_assoc,
    ← v.sp_inf_cell hi h.mem h.src h.pos hs, ← v.tan_inf_cell g hi h.mem h.src hs]
  exact (v.splits_pitch g h (inf_le_right.trans a) z).2 hu

variable (hp : p ∈ U) (hb : B.mass < t.width)
include hp hb

private theorem joint [StandardBorelSpace X] : ∃ m : PMeter g.Cut (ℤ → X),
    m.carrier = g.map (t.slot B) ∧ ∀ j {s}, MeasurableSet s →
    m.cell ((· j) ⁻¹' s) = (t.atTan g (pitch B p j)).cell s := by
  have hc j := (v.atTan_carrier_pitch g hp hb j).trans (v.atTan_carrier g hp hb)
  have commute i j : (t.atTan g (pitch B p i)).Commute (t.atTan g (pitch B p j)) := by
    simpa only [pitch_pitch, ← add_assoc, add_neg_cancel, zero_add] using
      (v.commute_pitch g hp (B := pitch B p i) (by rwa [pitch_mass]) (-i+j))
  obtain ⟨m, hm⟩ := Meter.exists_pi (fun j => (t.atTan g (pitch B p j)).tight (hc j))
    (fun i j => (PMeter.commute_tight ..).mpr (commute i j))
  refine ⟨m.loose,m.carrier_loose,fun j _ hs => ?_⟩
  rw [Meter.cell_loose, ← Meter.cell_marginal _ _ hs, hm]
  rfl

theorem hours [StandardBorelSpace X] [Arith.Excess R] [Arith.IsDense R] :
    ∃ ν, t.Hours P U p B ν := by
  obtain ⟨g⟩ : Nonempty (Tangent (P.spec p) t.base) := tangent_nonempty
  obtain ⟨m,mc,coord⟩ := v.joint g hp hb
  let n I := m.restrict (g.map I ⊓ g.map (t.slot B))
  have fit j : (pitch B p j).mass < t.width := by rwa [pitch_mass]
  have split {I} (hi : t.Optic I) : m.Splits (g.map I ⊓ g.map (t.slot B)) := by
    refine PMeter.splits_of_generateFrom Meter.generateFrom_pi_coords
      (inf_le_right.trans_eq mc.symm) ?_
    rintro _ ⟨j,s,hs,rfl⟩
    rw [← preimage_compl, coord _ hs, coord _ hs.compl, ← v.tan_pitch g hp hb j,
      ← v.tan_inf_slot g hi hp (fit j)]
    exact ((hi.splits (fit j)).image g.map (v.specializes_tan g hp (fit j))).binary hs
  have cell {I} (hi : t.Optic I) (S) : (n I).cell S = g.map I ⊓ m.cell S := by
    dsimp only [n]
    rw [(split hi).cell_restrict,inf_assoc,← mc,inf_eq_right.mpr (m.cell_le S)]
  refine ⟨fun I => (n I).measure, fun _ => inferInstance, ?_, ?_, ?_⟩
  · intro I J hi hj h
    exact PMeter.measure_le ((split hi).restrict_mono (split hj)
      (inf_le_inf_right _ (g.map.monotone h)))
  · intro I hi j s hs
    rw [PMeter.measureReal_apply _ (measurable_pi_apply j hs),cell hi,coord _ hs,
      v.atTan_cell g hp (fit j), ← v.tan_inf_cell g hi hp (fit j) hs, g.rk_map, g.rk_bot, sub_zero]
  · intro I hi i j C r h s u hs hu
    rw [PMeter.measureReal_apply _ (measurable_two i j (hs.prod hu)), cell hi, v.rect g hi h hs hu,
      pitch_pitch, show i + (j-i) = j by omega,
      show two i j ⁻¹' (s ×ˢ u) = (· i) ⁻¹' s ∩ (· j) ⁻¹' u from rfl,
      m.cell_inter (measurable_pi_apply i hs) (measurable_pi_apply j hu), coord _ hs, coord _ hu,
      v.atTan_cell g hp (fit i), v.atTan_cell g hp (fit j), inf_assoc, g.rk_bot, sub_zero]

end Valid

namespace Hours

variable {ν : t.base.Cut → Measure (ℤ → X)} (w : t.Hours P U p B ν)
    (v : t.Valid P U σ) [(P.spec p).Good] {i : ℤ}
include w v

theorem pair (h : t.Reads U p (j-i) (pitch B p i) C r) :
    (ν ⊤).map (two i j) = (t.mult * B.mass).toNNReal •
      (t.lensPair P p r (pitch B p i) C).law := by
  have := w.finite ⊤
  apply Measure.ext_prod
  intro s u hs hu
  apply of_real
  rw [real_map (measurable_two i j) (hs.prod hu), measureReal_nnreal_smul_apply,
    Real.coe_toNNReal _ (mul_pos v.mult_pos B.mass_pos).le]
  apply mul_left_cancel₀ (mul_pos (P.place p).weight_pos h.pos).ne'
  rw [← mul_assoc, w.rect v.optic_top h hs hu, v.incident_top h,
    PMeter.measureReal_apply _ (hs.prod hu), v.lensPair_rk_cell h (hs.prod hu), pitch_mass,
    Arith.rk_sb_bot, sub_zero]

theorem pair_zero (h : t.Reads U p j B C r) :
    (ν ⊤).map (two 0 j) = (t.mult * B.mass).toNNReal • (t.lensPair P p r B C).law := by
  simpa only [pitch_zero] using w.pair v (i := 0) (j := j) (C := C) (r := r)
    (by simpa only [sub_zero,pitch_zero])

omit v [(P.spec p).Good] in
theorem rect_zero {I} (hi : t.Optic I) (h : t.Reads U p j B C r)
    {s u} (hs : MeasurableSet s) (hu : MeasurableSet u) :
    (P.place p).weight * r * (ν I).real (two 0 j ⁻¹' (s ×ˢ u)) =
      (t.incident P p r B C I).measure.real (s ×ˢ u) := by
  simpa only [pitch_zero] using w.rect hi (i := 0) (j := j) (C := C) (r := r)
    (by simpa only [sub_zero,pitch_zero]) hs hu

end Hours
end SlotTape
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
