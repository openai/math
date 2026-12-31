module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ActualHasse
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Amplitude
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Zoning
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open AG Space Wall Ordnance Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S}

/-- Section test on the selection at actual labels; with the option to use piece-ampleness
for the fully basic case. -/
def Preview (X : A.Rig) (s : X.farm.special.gd.Pixel) (L : EPicR s.gd) : Prop :=
  RealCoeff.Rational L ∧ ∀ B : Set R.I,
    (∃ᶠ a in atTop, ∀ d, ∀ᶠ q in Eon.high,
      ∀ (h : q.Valid (S.arrow B) a) (e : (X.O.level : ℕ∞) ≤ q.l),
        h.brooch.Tempered X e B → h.brooch.PassesActual X e s.set B L d) ∨
    (B = Set.univ ∧ X.r.PieceAmple s L)

/-- Approximation by Preview classes in some finite-dimensional slice. -/
def Viewable (X : A.Rig) (s : X.farm.special.gd.Pixel) (L : EPicR s.gd) : Prop :=
  ∃ (n : ℕ) (f : (Fin n → ℝ) →ₗ[ℝ] EPicR s.gd) (x : _), f x = L ∧ x ∈ closure {y | Preview X s (f y)}

/-- Row per generic point; selection means union of their closures. -/
def Castlist (X : A.Rig) (C : X.farm.Crop) : Prop :=
  ∃ p : C.ι → X.farm.special.space.Pt,
    (∀ i, ptMap X.farm.spIncl (p i) = (C.row i).center ∧ IsMin (p i)) ∧
    (∀ x, IsMin x → ∃! i, p i = x) ∧
    ∀ I, district X C I = {x | ∃ i ∈ I, p i ⤳ x}

/-- Credentials on this very model, with these rows, for using even Preview. -/
structure Stove (X : A.Rig) (C : X.farm.Crop) : Prop where
  armed : A.Armed
  body : A.Body
  wind (U : Subgroup R.JAll) : IsOpen (U : Set R.JAll) → Gust A.D U
  fuel : X.FuelLaw
  zoned : Zoned X C
  generic : Castlist X C
  preview {s L} : Preview X s L → X.HasFuel s.set L

variable {X : A.Rig} {C : X.farm.Crop}

abbrev Zoned.pixel (z : Zoned X C) (I : Set C.ι) : X.farm.special.gd.Pixel :=
  ⟨district X C I, z.closed I, z.stable I⟩

lemma Stove.air (p : Stove X C) {s L} (v : Viewable X s L) :
    X.HasAir s.set L := by
  obtain ⟨n, f, x, rfl, h⟩ := v
  exact closure_minimal (fun _ hy => (p.preview hy).air)
    (Rig.hasAir_closed ((Pattern.pi continuous_id').map f)) h

lemma Stove.safe (p : Stove X C) {I r}
    (v : Viewable X (p.zoned.pixel I) (X.onDistrict _ r)) : Safe X C I r :=
  p.zoned.safe p.fuel (p.air v)

lemma Stove.safe_each (p : Stove X C) {I : Set C.ι} {r}
    (v : ∀ i ∈ I, Viewable X (p.zoned.pixel {i}) (X.onDistrict _ r)) : Safe X C I r :=
  p.zoned.safe_each p.fuel fun i hi => p.air (v i hi)

lemma Safe.rank_trigger (c : Column X) (h g u) (I : Finset c.C.ι)
    (sig : 0 ≤ c.σ) (safe : Safe X c.C I (c.polar h))
    (cover : ∀ i, u < c.level (h - g) i → i ∈ I) :
    OpenWall X (Column.trigger X h g u) (c.polar h) ∧
      c.bill h g u ≤ ∑ i ∈ I, c.mass h i := by
  refine ⟨safe.contains _ (fun i hi => cover i ((c.positive_trigger ..).mp hi)), ?_⟩
  rw [Column.bill, ← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => cover i (Finset.mem_filter.mp hi).2)
    (fun i hi _ => mul_nonneg sig (safe.load i hi))

lemma Safe.energy_trigger (c : Column X) (h g) {I r} (safe : Safe X c.C I r)
    (cover : ∀ i, c.level g i < c.level h i → i ∈ I) :
    OpenWall X (h - g) r :=
  safe.contains _ fun i hi => cover i (sub_pos.mp (by
    rw [← c.level_sub]
    exact mul_pos A.positive hi))

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
