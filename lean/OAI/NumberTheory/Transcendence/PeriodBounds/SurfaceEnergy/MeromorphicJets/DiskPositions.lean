module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ColumnBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.RankBound

/-!
# Positions within ports
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open Line
open Real (exp log)

variable [IsSurface S] {x : S} {z : ℂ}
variable {L : Line S} {f g h : S → ℂ}
variable {κ : Type} {P : κ → Port S} {s : Seed S κ} {i j : κ}

abbrev Seed.MC (s : Seed S κ) (P : κ → Port S) (i : κ) (z : ℂ) (k : ℤ) :=
  cf (coord (P i)) (place (P i) z) (s.portFrame i) k

abbrev Seed.word (s : Seed S κ) (P : κ → Port S) (i : κ) (f : S → ℂ) :=
  (f / s.portFrame i) ∘ place (P i)

abbrev Seed.bar (s : Seed S κ) (P : κ → Port S) (i : κ) (z : ℂ)
    (j : κ) (w : ℂ) (m l : ℕ) :=
  s.MC P i z m (s.column P j w l)

namespace Sound

variable (H : Sound s P) {w : ℂ}
include H

lemma slot (i : κ) (hz : ‖z‖ ≤ 1) : z ∈ (deck (P i)).source :=
  unitDeck (H.legal.sound i) hz

lemma ch (i : κ) (hz : ‖z‖ ≤ 1) :
    Coord (coord (P i)) (place (P i) z) :=
  diskCoord (H.legal.sound i) (placeUnit _ hz)

omit [IsSurface S] in
lemma fr (i : κ) (hz : ‖z‖ ≤ 1) :
    s.line.Frame (s.portFrame i) (place (P i) z) :=
  H.good.frame _ _ (placeUnit _ hz)

omit [IsSurface S] in
lemma slots_ne (hne : i ≠ j) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    place (P i) z ≠ place (P j) w :=
  (H.legal.disjoint hne).ne_of_mem (placeUnit _ hz) (placeUnit _ hw)

lemma roundtrip (i : κ) (hz : ‖z‖ ≤ 1) :
    ∀ᶠ y in 𝓝 (place (P i) z), place (P i) (z + delta (coord (P i)) (place (P i) z) y) = y := by
  filter_upwards [(P i).tile.open_target.eventually_mem
    ((H.legal.sound i).disk_target (placeUnit _ hz))] with y hy
  simp [delta, coord_place (H.slot i hz), place_coord hy]

lemma read_word (hz : ‖z‖ ≤ 1) (hf : s.line.Regular f (place (P i) z)) (m : ℕ) :
    s.MC P i z m f = PowerSeries.coeff m (taylorSeries z (s.word P i f)) :=
  hf.cf_read (H.ch i hz) (H.fr i hz)
    ((H.roundtrip i hz).mono fun _ e => congrArg (f / s.portFrame i) e.symm) m

variable [CompactSpace S]

lemma col (i : κ) (hz : ‖z‖ ≤ 1) (l : ℕ) :
    s.line.Solves (place (P i) z)
      (polarMono (coord (P i)) (s.portFrame i) (place (P i) z) l)
      (s.column P i z l) :=
  H.good.acyclic.spout (H.ch i hz) (H.fr i hz) l

lemma col_low (i : κ) (hz : ‖z‖ ≤ 1) (l : ℕ) (x : S) :
    s.line.Low (s.column P i z l) x (-l-1) := by
  obtain rfl|hne := eq_or_ne x (place (P i) z)
  · exact ((H.col i hz l).step (step_polar (H.ch i hz) (H.fr i hz) l) (by omega)).low
  exact ((H.col i hz l).2 x hne).safe.mono (by omega)

lemma col_neg [DecidableEq κ] (i j : κ) (hz : ‖z‖ ≤ 1) (l m : ℕ) :
    s.MC P i z (-m-1) (s.column P j z l) =
      if i = j ∧ m = l then 1 else 0 := by
  obtain rfl|hne := eq_or_ne i j
  · rw [Seed.MC, (H.col _ hz l).cf_neg (H.ch _ hz) (H.fr _ hz) (by omega)]
    simp
  rw [ite_eq_right (by simp [hne])]
  exact ((H.col _ hz l).2 _ (H.slots_ne hne hz hz)).safe.zero
    (H.ch _ hz) (H.fr _ hz) (by omega)

lemma bar_zero (i j : κ) (m l : ℕ) :
    s.bar P i 0 j 0 m l = s.G P i j m l := by
  rw [Seed.bar, Seed.MC, s.col_zero, place_zero]
  exact H.cf_pos ..

lemma bar_taylor (hne : i ≠ j) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (m l : ℕ) :
    s.bar P i z j w m l =
      PowerSeries.coeff m (taylorSeries z (s.word P i (s.column P j w l))) :=
  H.read_word hz ((H.col _ hw l).2 _ (H.slots_ne hne hz hw)) m

end Sound

variable {ι : Type}

/-- Between two subfamilies, at moved centers. -/
def Seed.cross (s : Seed S κ) (P : κ → Port S) (o t : ι → κ) (η δ : ℂ) (m l : ℕ) :
    Matrix (ι × Fin m) (ι × Fin l) ℂ :=
  .of fun i j => s.bar P (o i.1) η (t j.1) δ i.2 j.2

abbrev Seed.sweep (s : Seed S (ι ⊕ ι)) (P : ι ⊕ ι → Port S) :=
  s.cross P Sum.inr Sum.inl

lemma AtWorst.low {k : ℕ} (h : AtWorst f x k) : (bare S).Low f x (-k) := by
  have hf := h _ _ (chart x).source (chart x).zero
  have hm := (bare_read (chart x)).mpr hf.1
  exact ⟨hm,(bare_ord hm (chart x)).symm ▸ hf.2⟩

namespace Sound

variable (H : Sound s P)
include H

lemma input (hz : ‖z‖ ≤ 1) {c : ℂ} {l : ℕ} {a : Fin l}
    (hf : ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ), f (place (P i) (z+w)) = c * w ^ ((a.val : ℤ) - l) + r w)
    (hg : s.line.Regular g (place (P i) z)) :
    s.line.Low (f*g) (place (P i) z) (-l) ∧
      ∀ k : Fin l, s.MC P i z (-k.val-1) (f*g) =
        c * s.MC P i z ((k.rev.val : ℤ) - a.val) g := by
  let x := place (P i) z
  let m := mono (coord (P i)) x 1 ((a.val : ℤ) - l)
  have hh := H.ch i hz
  have he := H.fr i hz
  obtain ⟨r,hr,eq⟩ := hf
  have toward : Tendsto (delta (coord (P i)) x) (𝓝[≠] x) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh.toward.mono_left nhdsWithin_le_nhds,hh.dz⟩
  have hr' : (bare S).Safe (f - c • m) x := by
    have hr'' : HolAt (r ∘ delta (coord (P i)) x) x :=
      (holAt_iff_analyticAt.mpr (by rwa [delta_self])).comp x hh.center.1
    refine (bare_safe hr'').congr ?_
    filter_upwards [toward.eventually eq, (H.roundtrip i hz).filter_mono nhdsWithin_le_nhds]
      with y hy e
    rw [e] at hy
    simp [hy,m,mono]
  have hm := step_mono hh bare_frame ((a.val : ℤ) - l)
  constructor
  · have hh' : (bare S).Low f x ((a.val : ℤ) - l) := by
      simpa [m,x] using (hm.low.smul c).add (hr'.mono (by omega))
    exact (hh'.mul hg.safe).mono (by omega)
  intro k
  have eq' := (hr'.mul hg.safe).zero hh he (i := -k.val-1) (by omega)
  rw [sub_mul, map_sub, sub_eq_zero, smul_mul_assoc, map_smul, smul_eq_mul] at eq'
  rw [Seed.MC,eq']
  congr 1
  rw [cf_eq, ls_mul hh he hm.mero hg.mero, ls_mono hh bare_frame,
    HahnSeries.coeff_single_mul, one_mul, Seed.MC,cf_eq]
  congr 1
  rw [Fin.val_rev]
  omega

lemma output (hz : ‖z‖ ≤ 1)
    (hf : AnalyticAt ℂ (fun w => f (place (P i) (z+w))) 0)
    (hg : s.line.Regular g (place (P i) z)) (n : ℕ) :
    s.MC P i z n (f*g) = PowerSeries.coeff n
      (taylorSeries z (s.word P i g) *
        taylorSeries 0 (fun w => f (place (P i) (z+w)))) := by
  have ha : AnalyticAt ℂ (f ∘ place (P i)) z := by
    have : AnalyticAt ℂ (fun w => f (place (P i) (z+w))) ((fun w => w-z) z) := by simpa
    simpa [Function.comp_def] using this.comp (f := fun w => w-z) (analyticAt_id.sub analyticAt_const)
  have hw : AnalyticAt ℂ (s.word P i g) z :=
    ((H.fr i hz).read _ (H.slot i hz)).mp hg
  have hb : HolAt f (place (P i) z) :=
    (bare_reg.mp (((bare_frame).read _ (H.slot i hz)).mpr (by rw [div_one]; exact ha)))
  rw [H.read_word hz (hg.mul hb),
    show (fun w => f (place (P i) (z+w))) = (fun w => (f ∘ place (P i)) (z+w)) from rfl,
    taylorSeries_comp_const_add, add_zero, ← taylorSeries_fun_mul hw ha]
  congr 2
  ext w
  simp [Seed.word]
  ring

end Sound

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
