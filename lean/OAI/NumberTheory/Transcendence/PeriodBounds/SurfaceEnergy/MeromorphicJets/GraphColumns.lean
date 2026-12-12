module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.LocalFrames
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.MovingPoles

/-!
# Graph columns
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open Line

variable [IsSurface S] {p : Port S} {x : S} {z : ℂ}
variable {ι : Type} {P : ι → Port S} {s : Seed S ι} {i j : ι}
variable {t : Scope S} {f g h : S → ℂ} {L : Line S}

/-- Laurent coefficient at a port. -/
abbrev Seed.C (s : Seed S ι) (P : ι → Port S) (i : ι) (k : ℤ) :=
  cf (coord (P i)) (P i).center (s.portFrame i) k

abbrev Scope.C (t : Scope S) (x : S) (k : ℤ) :=
  cf t.height x t.frame k

lemma portTaylor (hp : p.center ∈ p.tile.target) (hz : coord p p.center = 0) {e : S → ℂ} (he : L.Frame e p.center)
    (hf : L.Regular f p.center) (m : ℕ) :
    cf (coord p) p.center e m f =
      PowerSeries.coeff m (taylorSeries 0 ((f / e) ∘ place p)) := by
  apply hf.cf_read (coordCoord hp) he
  filter_upwards [(p.tile.open_target.eventually_mem hp)]
    with y hy
  simp [delta,hz,place_coord hy]

open Classical in
def Seed.tip (s : Seed S ι) (P : ι → Port S) (i j : ι) (l : ℕ) : S → ℂ :=
  if i = j then s.polar P j l else 0

namespace Sound

variable [CompactSpace S] (H : Sound s P)
include H

lemma solves (j : ι) (l : ℕ) :
    s.line.Solves (P j).center (s.polar P j l) (s.sectionFn P j l) :=
  H.good.acyclic.spout (H.chart j) (H.frame j) l

lemma regular (j : ι) (l : ℕ) (h : x ≠ (P j).center) :
    s.line.Regular (s.sectionFn P j l) x :=
  (H.solves j l).2 x h

lemma mero (j : ι) (l : ℕ) (x : S) : s.line.Mero (s.sectionFn P j l) x :=
  (H.solves j l).mero (step_polar (H.chart j) (H.frame j) l).mero x

lemma lowPt (j : ι) (l : ℕ) :
    s.line.Low (s.sectionFn P j l) (P j).center (-l-1) :=
  ((H.solves j l).step (step_polar (H.chart j) (H.frame j) l) (by omega)).low

lemma rest (i j : ι) (l : ℕ) :
    s.line.Regular (s.sectionFn P j l - s.tip P i j l) (P i).center := by
  unfold Seed.tip
  split
  · subst j; exact (H.solves i l).1
  · rw [sub_zero]
    exact H.regular _ _ ((center_inj H.legal).ne ‹_›)

omit [CompactSpace S] in
lemma tip_cf [DecidableEq ι] (i j : ι) (l : ℕ) (k : ℤ) :
    s.C P i k (s.tip P i j l) = if i = j ∧ k = -l-1 then 1 else 0 := by
  obtain rfl|hne := eq_or_ne i j
  · simpa [Seed.tip] using! cf_polar (H.chart i) (H.frame i) k l
  simp [Seed.tip,hne]

lemma cf_neg [DecidableEq ι] (i j : ι) (l : ℕ) {k : ℤ} (hk : k < 0) :
    s.C P i k (s.sectionFn P j l) = if i = j ∧ k = -l-1 then 1 else 0 := by
  rw [← H.tip_cf, ← sub_eq_zero, ← map_sub]
  exact (H.rest i j l).safe.zero (H.chart i) (H.frame i) hk

lemma cf_rest (i j : ι) (m l : ℕ) :
    s.C P i m (s.sectionFn P j l - s.tip P i j l) = s.G P i j m l :=
  portTaylor ((H.legal.sound i).disk_target (P i).center_mem_disk) (H.zero i) (H.frame i) (H.rest i j l) m

lemma cf_pos (i j : ι) (m l : ℕ) :
    s.C P i m (s.sectionFn P j l) = s.G P i j m l := by
  classical
  rw [← H.cf_rest, map_sub, H.tip_cf, ite_eq_right (by omega), sub_zero]

lemma cf_jet_of (hh : Coord t.height x) (he : s.line.Frame t.frame x)
    (m : ℕ) (j : ι) (l : ℕ) (hx : x ≠ (P j).center) :
    t.C x m (s.sectionFn P j l) = s.jet P t x m j l := by
  have hs := H.regular j l hx
  rw [Scope.C,hs.cf_nat hh he,Seed.jet,taylorSeries_congr (germ_zoom hh (hs.ratio he))]

lemma cf_jet (ht : t.Ready s P) (hx : x ∈ wet P) (m : ℕ) (j : ι) (l : ℕ) :
    t.C x m (s.sectionFn P j l) = s.jet P t x m j l :=
  H.cf_jet_of (ht.coord x hx) (ht.frame x hx) m j l (wet_ne hx j)

lemma hol_jet (ht : t.Ready s P) (hx : x ∈ wet P) (m : ℕ) (j : ι) (l : ℕ) :
    HolAt (fun y => s.jet P t y m j l) x := by
  have hh := ht.coord x hx
  have he := ht.frame x hx
  have hn := wet_ne hx j
  refine hol_congr ((H.regular j l hn).hol_cf hh he m) ?_
  filter_upwards [hh.eventually, he.eventually, eventually_ne_nhds hn]
    using fun _ h₁ h₂ h₃ => H.cf_jet_of h₁ h₂ m j l h₃

section scale

omit H [IsSurface S] [CompactSpace S] in
lemma polar_widen (s : Seed S ι) (P : ι → Port S) (r : ι → ℝ) (j : ι) (l : ℕ) :
    s.polar (widen P r) j l =
      (Real.exp (r j) : ℂ)^(l+1) • s.polar P j l := by
  ext
  simp only [Seed.polar,polarMono,widen,Port.center_add,coord_add,Pi.smul_apply,smul_eq_mul]
  rw [← sub_div, div_pow, div_div_eq_mul_div, mul_comm, mul_div_assoc]

lemma widen_eq (r : ι → ℝ) (j : ι) (l : ℕ) :
    s.sectionFn (widen P r) j l =
      (Real.exp (r j) : ℂ)^(l+1) • s.sectionFn P j l := by
  rw [Seed.sectionFn, polar_widen]
  exact ((H.solves j l).smul _).part H.good.acyclic.h0

omit H [IsSurface S] [CompactSpace S] in
lemma tip_widen (s : Seed S ι) (P : ι → Port S) (r : ι → ℝ) (i j : ι) (l : ℕ) :
    s.tip (widen P r) i j l =
      (Real.exp (r j) : ℂ)^(l+1) • s.tip P i j l := by
  unfold Seed.tip
  split
  · exact polar_widen ..
  · rw [smul_zero]

lemma scale (r : ι → ℝ) (i j : ι) (m l : ℕ) :
    s.G (widen P r) i j m l =
      s.G P i j m l * (Real.exp (r i * m + r j * ((l : ℝ)+1)) : ℂ) := by
  let p := (P i).add (r i)
  have hc : p.center ∈ p.tile.target :=
    (H.legal.sound i).disk_target (P i).center_mem_disk
  have hz : coord p p.center = 0 := by simp [p,coord_add,H.zero]
  have hscale := (H.rest i j l).mero.cf_scale (H.chart i) (H.frame i)
    (coordCoord hc) (by exact_mod_cast (Real.exp_pos _).ne') (coord_add (P i) (r i)) m
  change PowerSeries.coeff m (taylorSeries 0
    (((s.sectionFn _ _ _ - s.tip (widen P r) i j l) / _) ∘ place p)) = _
  rw [H.widen_eq, tip_widen, ← smul_sub, ← portTaylor hc hz (H.frame i)
    ((H.rest i j l).smul _) m, map_smul, smul_eq_mul,
    show p.center = (P i).center from rfl, hscale, zpow_natCast,
    H.cf_rest, Real.exp_add, ← Nat.cast_add_one, mul_comm (r i), mul_comm (r j),
    Real.exp_nat_mul, Real.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_pow]
  ring

end scale

end Sound

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
