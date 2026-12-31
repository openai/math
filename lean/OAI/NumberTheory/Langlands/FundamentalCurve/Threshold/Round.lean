module

public import OAI.NumberTheory.Langlands.Meter.IsTag.Tag
public import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.Polarize
import OAI.NumberTheory.Langlands.Meter.Cell

/-!
# Tagged experiment and recovery of threshold cells
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
open MeasureTheory Set Filter _root_.Topology Meter WireSys
open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C} [T.Independent]
  {X Y : C} {G : Type*} [MeasurableSpace G]
  {f : S.Emb T} {u : T.Label X G}

/-- A cut after extension is a tagged cut. We work with measurable
representatives (it's enough that the rank response is measurable). -/
structure Round (f : S.Emb T) (u : T.Label X G) (Y : C) where
  cut : S.pred (X ⊗ₒ Y)
  pos : 0 < S.mass Y
  x : G → T.pred Y
  meas : Measurable fun g ↦ rk (x g)
  tag : u.IsTag (T.pair X Y) x (f cut)

namespace Round

variable (r : Round f u Y)

def F (g : G) : ℝ := rk (r.x g) / S.mass Y

lemma measurable_F : Measurable r.F := r.meas.div_const _

lemma bounds (g : G) : r.F g ∈ Icc 0 1 :=
  ⟨div_nonneg ((show rk (⊥ : T.pred Y) = 0 from T.len.bot) ▸ rk_mono bot_le) r.pos.le,
    (div_le_one r.pos).mpr (by rw [f.mass_eq]; exact T.rk_le_mass _)⟩

section Pair
variable {r}

private lemma rk_hi (z : T.pred Y) :
    rk (T.ten.cyl Y z ⊔ T.ten.lcyl Y z) = 2 * T.mass Y * rk z - rk z * rk z := by
  rw [eq_sub_of_add_eq (rk_sup_add_rk_inf _ _), rk_cyl, rk_lcyl,
    show rk (_ ⊓ _) = _ from T.rk_rect z z]
  ring

variable (r)

def lo : Round f u (Y ⊗ₒ Y) where
  cut := S.ten.cyl12 Y r.cut ⊓ S.ten.cyl13 Y r.cut
  x g := T.ten.cyl Y (r.x g) ⊓ T.ten.lcyl Y (r.x g)
  pos := by rw [mass_tensor]; exact mul_pos r.pos r.pos
  tag := by
    rw [f.app_inf]
    simp only [TensorPP.cyl13, TensorPP.cyl12, f.app_map, f.app_cyl]
    exact (r.tag.wire_cyl Y).inf (r.tag.wire_lcyl Y)
  meas := by
    simp only [show ∀ g, rk (_ ⊓ _) = _ from fun g => T.rk_rect (r.x g) (r.x g)]
    exact r.meas.mul r.meas

lemma lo_F (g : G) : r.lo.F g = r.F g ^ 2 := by
  dsimp only [F, lo]
  rw [mass_tensor, show rk (_ ⊓ _) = _ from T.rk_rect (r.x g) (r.x g)]
  have := r.pos
  field_simp

def hi : Round f u (Y ⊗ₒ Y) where
  cut := S.ten.cyl12 Y r.cut ⊔ S.ten.cyl13 Y r.cut
  x g := T.ten.cyl Y (r.x g) ⊔ T.ten.lcyl Y (r.x g)
  pos := by rw [mass_tensor]; exact mul_pos r.pos r.pos
  tag := by
    rw [f.app_sup]
    simp only [TensorPP.cyl13, TensorPP.cyl12, f.app_map, f.app_cyl]
    exact (r.tag.wire_cyl Y).sup (r.tag.wire_lcyl Y)
  meas := by
    simp only [rk_hi]
    exact (measurable_const.mul r.meas).sub (r.meas.mul r.meas)

lemma hi_F (g : G) : r.hi.F g = 2 * r.F g - r.F g ^ 2 := by
  dsimp only [F, hi]
  rw [mass_tensor, rk_hi, ← f.mass_eq]
  have := r.pos
  field_simp

end Pair

lemma event (b : ℝ) : MeasurableSet {g | b < r.F g} :=
  measurableSet_lt measurable_const r.measurable_F

lemma plate (Z : C) (b : ℝ) :
    u.IsTag (T.pair X Z) (fun g ↦ if b < r.F g then ⊤ else ⊥)
      (T.ten.cyl Z (u.cell {g | b < r.F g})) := by
  classical
  refine (u.isTag_plate (T.pair X Z) (r.event b)).congr (.of_forall fun g ↦ ?_)
  by_cases h : b < r.F g <;> simp [h]

variable (hc : f.range.AttainClosed)
include hc

lemma recover (b : ℝ) : ∃ a : S.pred X, f a = u.cell {g | b < r.F g} := by
  rcases lt_or_ge b 0 with hb | hb
  · rw [show {g | b < r.F g} = univ from
      eq_univ_of_forall (fun g ↦ hb.trans_le (r.bounds g).1), cell_univ]
    exact ⟨_, f.app_top⟩
  rcases le_or_gt 1 b with hb' | hb'
  · rw [show {g | b < r.F g} = ∅ from
      eq_empty_of_forall_notMem (fun g ↦ not_lt_of_ge ((r.bounds g).2.trans hb')), cell_empty]
    exact ⟨_, f.app_bot⟩
  apply hc
  intro ε hε
  obtain ⟨Z, y, hZ, ⟨s, rfl⟩, hd⟩ := family_polarize T (fun {Z} z ↦ ∃ s : Round f u Z, s.x = z)
    (fun ⟨s, h⟩ ↦ ⟨s.lo, by rw [← h]; rfl⟩) (fun ⟨s, h⟩ ↦ ⟨s.hi, by rw [← h]; rfl⟩)
    u.measure (by rw [← f.mass_eq]; exact r.pos) ⟨r, rfl⟩ r.meas ⟨hb, hb'⟩ hε

  refine ⟨Z, f s.cut, hZ, f.app_mem_range _, ?_⟩
  rw [dist_eq_rdist, (r.plate Z b).rdist_eq s.tag]
  simpa only [dist_eq_rdist, F, f.mass_eq] using hd

/-- Recovered threshold cell. -/
def cell (b : ℝ) := (r.recover hc b).choose

lemma recover_cell (b : ℝ) : f (r.cell hc b) = u.cell {g | b < r.F g} :=
  (r.recover hc b).choose_spec

lemma antitone_cell : Antitone (r.cell hc) := by
  intro a b hab
  rw [← f.app_le_app, r.recover_cell, r.recover_cell]
  exact u.cell_mono (r.event b) (r.event a) (fun _ h ↦ lt_of_le_of_lt hab h)

end Round

end OAI.NumberTheory.Langlands.FundamentalCurve.Threshold
