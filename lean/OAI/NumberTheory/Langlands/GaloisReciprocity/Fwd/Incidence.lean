module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Optics
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.LensBasic
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Incidence meter at an optic

Intersecting by an optic specializes exactly on each strict slot.
Restricting a lens meter to incidence with the optic yields a meter.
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

theorem partner_off (hL : L < Real.log 2) {d} (hb : B.mass < d) (p : Nat.Primes) :
    ∃ C, Partners d B C ∧ Off p B.band C.band := by
  have hl := logPrime_pos p
  have hl' : L < logPrime p := hL.trans_le (log_two_le_logPrime p)
  have hn : B.band.hi - B.band.lo ≤ L := B.band.short
  let x := min (B.band.hi + L) (B.band.lo + logPrime p)
  have hx := min_le_left (B.band.hi + L) (B.band.lo + logPrime p)
  have hx' : x ≤ B.band.lo + logPrime p := min_le_right ..
  let I : FBand L := ⟨B.band.hi, x, lt_min (by linarith [B.band.lt]) (by linarith),
    by unfold x; linarith⟩
  refine ⟨boxOn I _ (sub_pos.mpr hb), ⟨Apart.of_le le_rfl, by rw [boxOn_mass]; ring⟩, ?_⟩
  intro j
  rcases le_or_gt j 0 with hj|hj
  · apply Ioc_disjoint_Ioc_of_le
    change B.band.hi + j * logPrime p ≤ B.band.hi
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hj) hl.le)
  · apply Disjoint.symm
    apply Ioc_disjoint_Ioc_of_le
    exact hx'.trans (by
      change _ ≤ B.band.lo + j * logPrime p
      have : 1 ≤ (j : ℝ) := by exact_mod_cast (show (1:ℤ) ≤ j by omega)
      gcongr
      exact le_mul_of_one_le_left hl.le this)

namespace SlotTape

/-- Lens incidence with a cut I. -/
def incident (t : SlotTape R L X) (P : PrimePlaces R) (p) (r) (B C) (I : t.base.Cut) :=
  (t.lensPair P p r B C).restrict (P.sp p 0 r t.base (I ⊓ t.slot B))

namespace Valid

variable (v : t.Valid P U σ) {I : t.base.Cut} (hi : t.Optic I) [(P.spec p).Good]
include v hi

theorem sp_inf_slot (hp : p ∈ U) (hb : B.mass < t.width) (hr : 0 < r) :
    P.sp p 0 r t.base (I ⊓ t.slot B) =
      P.sp p 0 r t.base I ⊓ P.sp p 0 r t.base (t.slot B) := by
  obtain ⟨C,hc,ho⟩ := partner_off v.short hb p
  exact ((P.spec p).spMono 0 r t.base).map_inf_binary (v.local_pair hp hc ho hr)
    (hi.split hc)

theorem markAt_splits (hp : p ∈ U) (hb : B.mass < t.width) (hr : 0 < r) :
    (t.markAt P p r B).Splits (P.sp p 0 r t.base (I ⊓ t.slot B)) :=
  (hi.splits hb).image ((P.spec p).spMono 0 r t.base) (v.specializes hp hb hr)

theorem sp_inf_cell (hp : p ∈ U) (hb : B.mass < t.width) (hr : 0 < r)
    {s} (hs : MeasurableSet s) :
    P.sp p 0 r t.base (I ⊓ (t.mark B).cell s) =
      P.sp p 0 r t.base I ⊓ P.sp p 0 r t.base ((t.mark B).cell s) := by
  let f := (P.spec p).spMono 0 r t.base
  have he := f.map_inf_binary ((v.specializes hp hb hr).disjoint hs)
    ((hi.splits hb).binary hs)
  have hl := v.cell_le hb s
  have ht : f _ = f _ ⊓ f _ := v.sp_inf_slot hi hp hb hr
  rw [inf_assoc, inf_eq_right.mpr hl, ht, inf_assoc, inf_eq_right.mpr (f.monotone hl)] at he
  exact he

variable (h : t.Reads U p j B C r)
include h

theorem lensPair_splits :
    (t.lensPair P p r B C).Splits (P.sp p 0 r t.base (I ⊓ t.slot B)) := by
  have vB := v.markAt_splits hi h.mem h.src h.pos
  have vC := v.markAt_splits hi h.mem h.tgt h.pos
  have vBC := (v.fits h).splits
  rw [v.markAt_carrier h.mem h.src h.pos] at vBC
  refine (v.fits h).splits_pair.mpr ⟨vB, ?_⟩
  have i := vC.inf vBC
  rw [v.sp_inf_slot hi h.mem h.tgt h.pos, inf_assoc,
    inf_eq_right.mpr (v.lens_pair_sp h), ← v.sp_inf_slot hi h.mem h.src h.pos] at i
  exact i


theorem incident_cell (E) :
    (t.incident P p r B C I).cell E =
      P.sp p 0 r t.base I ⊓ (t.lensPair P p r B C).cell E := by
  have hl := (t.lensPair P p r B C).cell_le E
  rw [v.lensPair_carrier h] at hl
  rw [incident, (v.lensPair_splits hi h).cell_restrict,
    v.sp_inf_slot hi h.mem h.src h.pos, inf_assoc, inf_eq_right.mpr hl]

theorem incident_rect {s u} (hs : MeasurableSet s) (hu : MeasurableSet u) :
    (t.incident P p r B C I).cell (s ×ˢ u) =
      P.sp p 0 r t.base ((t.mark B).cell s) ⊓ P.sp p 0 r t.base (I ⊓ (t.mark C).cell u) := by
  rw [v.incident_cell hi h, v.lensPair_rect h hs hu,
    v.sp_inf_cell hi h.mem h.tgt h.pos hu, inf_left_comm]

theorem incident_prod_univ {s} (hs : MeasurableSet s) :
    (t.incident P p r B C I).cell (s ×ˢ univ) =
      P.sp p 0 r t.base (I ⊓ (t.mark B).cell s) := by
  have hl : P.sp p 0 r t.base ((t.mark B).cell s) ≤ P.sp p 0 r t.base (t.slot C) :=
    (((P.spec p).spMono 0 r t.base).monotone (v.cell_le h.src s)).trans
      (v.lens_pair_sp h)
  rw [v.incident_cell hi h, v.lensPair_rect h hs .univ,
    PMeter.cell_univ, v.carrier h.tgt, inf_eq_left.mpr hl,
    v.sp_inf_cell hi h.mem h.src h.pos hs]


theorem incident_mono {J} (hj : t.Optic J) (hij : I ≤ J) :
    t.incident P p r B C I ≤ t.incident P p r B C J :=
  (v.lensPair_splits hi h).restrict_mono (v.lensPair_splits hj h)
    (((P.spec p).spMono 0 r t.base).monotone (inf_le_inf_right _ hij))

omit hi [(P.spec p).Good] in
theorem incident_top :
    t.incident P p r B C ⊤ = t.lensPair P p r B C := by
  rw [incident, top_inf_eq, ← v.lensPair_carrier h, PMeter.restrict_carrier]

end Valid
end SlotTape
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
