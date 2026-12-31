module

public import OAI.NumberTheory.Langlands.WireSys.WireBasic
public import OAI.NumberTheory.Langlands.PP.Track.TrackLength
public import OAI.NumberTheory.Langlands.TensorPP.TrackTensor
public import OAI.NumberTheory.Langlands.TensorPP.Spectate
public import OAI.NumberTheory.Langlands.PPLengthBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.RankPP.RankExchange
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Tactic.Linarith

/-!
# Corners of a wire system

Restrict to a positive-width interval after tensoring with an extra wire
(on the left); renormalize by the width. Preserves the axioms of
`WireSys`, not necessarily independence.

* `c : W.Corner A`, `c.lo < c.hi`
* `p : c.sys.pred X`, `c.raw p : W.pred (A ⊗ₒ X)`
* `c.grade` goes the other way, by restriction to the subquotient
* `c.cast` casts a cut of X in W to a cut of X in `c.sys`
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C]

/-- Positive corner. -/
structure Corner (W : WireSys C) (A : C) where
  lo : W.pred A
  hi : W.pred A
  lt : lo < hi

namespace Corner

variable {W : WireSys C} {A : C} (c : W.Corner A) {X Y : C}

def width : ℝ := rk c.hi - rk c.lo

theorem width_pos : 0 < c.width := sub_pos.mpr (rk_strictMono c.lt)

/-- Interval after cylinder. -/
def track : (W.toRankPP.pull (tLeft A)).Track where
  lo := ⟨fun X => W.ten.cyl X c.lo, fun f => W.ten.cyl_nat f c.lo⟩
  hi := ⟨fun X => W.ten.cyl X c.hi, fun f => W.ten.cyl_nat f c.hi⟩
  le X := (W.ten.cylHom X).mono c.lt.le

def ten : TensorPP c.track.pp.toRawPP :=
  (W.ten.spectate A).track c.track
    (fun _ _ => W.ten.cyl_assoc c.lo ..)
    (fun _ _ => W.ten.cyl_assoc c.hi ..)

/-- Length divided by the width. -/
def len : c.track.pp.Length ℝ where
  val p := c.track.rankPP.len p / c.width
  bot := by intro; rw [c.track.rankPP.len.bot, zero_div]
  add f p := by rw [c.track.rankPP.len.add f p, add_div]; rfl

theorem len_top (X : C) : c.len (⊤ : c.track.pp.pred X) = W.mass X := by
  change (rk (W.ten.cyl X c.hi) - rk (W.ten.cyl X c.lo)) / c.width = _
  rw [rk_cyl, rk_cyl, ← sub_mul]
  exact mul_div_cancel_left₀ _ c.width_pos.ne'

theorem len_cyl (p : c.track.pp.pred X) (Y : C) :
    c.len (c.ten.cyl Y p) = c.len p * W.mass Y := by
  have cyl : ∀ q : W.pred (A ⊗ₒ X), rk (W.ten.cyl12 Y q) = rk q * W.mass Y := by
    intro q
    rw [TensorPP.cyl12, W.rk_map_iso, W.rk_cyl]
  let q : W.pred (A ⊗ₒ X) := p.val
  change (rk (W.ten.cyl12 Y q) - rk (W.ten.cyl (X ⊗ₒ Y) c.lo)) / c.width =
    (rk q - rk (W.ten.cyl X c.lo)) / c.width * W.mass Y
  rw [cyl, rk_cyl, mass_tensor, ← mul_assoc, rk_cyl, ← sub_mul, div_mul_eq_mul_div]

/-- Subquotient corner wire system. -/
def sys : WireSys C where
  toPP := c.track.pp
  len := c.len
  strict := fun _ _ _ h => div_lt_div_of_pos_right (c.track.rankPP.strict h) c.width_pos
  ten := c.ten
  len_unit := (c.len_top _).trans W.mass_unit
  len_cyl Y _ p := (c.len_cyl p Y).trans (congrArg _ (c.len_top _).symm)

@[simp] theorem mass_sys (X : C) : c.sys.mass X = W.mass X := c.len_top X

/-- Underlying cut. -/
def raw (p : c.sys.pred X) : W.pred (A ⊗ₒ X) := p.val

/-- Trace in the corner. -/
def grade (p : W.pred (A ⊗ₒ X)) : c.sys.pred X := c.track.grade p

/-- Cylinder then grade. -/
def cast (p : W.pred X) : c.sys.pred X := c.grade (W.ten.lcyl A p)

@[simp] theorem raw_bot : c.raw (⊥ : c.sys.pred X) = W.ten.cyl X c.lo := rfl

@[simp] theorem raw_top : c.raw (⊤ : c.sys.pred X) = W.ten.cyl X c.hi := rfl

@[simp] theorem raw_le_raw {p q : c.sys.pred X} : c.raw p ≤ c.raw q ↔ p ≤ q := Iff.rfl

theorem raw_injective : Function.Injective (c.raw (X := X)) := by
  intro p q h
  exact le_antisymm ((c.raw_le_raw).mp h.le) ((c.raw_le_raw).mp h.ge)

theorem lower (p : c.sys.pred X) : W.ten.cyl X c.lo ≤ c.raw p := p.lower
theorem upper (p : c.sys.pred X) : c.raw p ≤ W.ten.cyl X c.hi := p.upper

@[simp] theorem raw_inf (p q : c.sys.pred X) : c.raw (p ⊓ q) = c.raw p ⊓ c.raw q := rfl

@[simp] theorem raw_sup (p q : c.sys.pred X) : c.raw (p ⊔ q) = c.raw p ⊔ c.raw q := rfl

theorem raw_map (f : Mor X Y) (p : c.sys.pred X) :
    c.raw (c.sys.map f p) = W.map (A ◁ₐ f) (c.raw p) ⊔ W.ten.cyl Y c.lo := rfl

theorem raw_pre (f : Mor X Y) (q : c.sys.pred Y) :
    c.raw (c.sys.pre f q) = W.pre (A ◁ₐ f) (c.raw q) ⊓ W.ten.cyl X c.hi := rfl

@[simp] theorem raw_map_iso (e : IsoA X Y) (p : c.sys.pred X) :
    c.raw (c.sys.map e.hom p) = W.map (A ◁ₐ e.hom) (c.raw p) :=
  c.track.val_map_iso e p

@[simp] theorem raw_cyl (Y : C) (p : c.sys.pred X) :
    c.raw (c.sys.ten.cyl Y p) = W.ten.cyl12 Y (c.raw p) := rfl

@[simp] theorem raw_lcyl (Y : C) (p : c.sys.pred X) :
    c.raw (c.sys.ten.lcyl Y p) = W.ten.cyl13 Y (c.raw p) := by
  rw [TensorPP.lcyl, raw_map_iso, raw_cyl]
  rfl

theorem width_mul_rk (p : c.sys.pred X) :
    c.width * rk p = rk (c.raw p) - rk (W.ten.cyl X c.lo) :=
  mul_div_cancel₀ _ c.width_pos.ne'

theorem width_mul_dist (p q : c.sys.pred X) :
    c.width * dist p q = dist (c.raw p) (c.raw q) := by
  rw [dist_eq_rdist, rdist_eq, mul_sub, width_mul_rk, width_mul_rk, raw_sup, raw_inf,
    sub_sub_sub_cancel_right, dist_eq_rdist, rdist_eq]

theorem raw_grade (p : W.pred (A ⊗ₒ X)) :
    c.raw (c.grade p) = p ⊓ W.ten.cyl X c.hi ⊔ W.ten.cyl X c.lo := rfl

theorem raw_cast (p : W.pred X) :
    c.raw (c.cast p) = W.ten.rect c.hi p ⊔ W.ten.cyl X c.lo := by
  rw [cast, raw_grade, TensorPP.rect, inf_comm]

@[simp] theorem grade_raw (p : c.sys.pred X) : c.grade (c.raw p) = p :=
  c.track.grade_val p

theorem raw_grade_of_le (p : W.pred (A ⊗ₒ X))
    (hl : W.ten.cyl X c.lo ≤ p) (hu : p ≤ W.ten.cyl X c.hi) :
    c.raw (c.grade p) = p := by
  rw [raw_grade, inf_eq_left.mpr hu, sup_eq_left.mpr hl]

theorem range_raw :
    Set.range (c.raw (X := X)) = Set.Icc (W.ten.cyl X c.lo) (W.ten.cyl X c.hi) := by
  refine Set.Subset.antisymm ?_ fun p h => ⟨c.grade p, c.raw_grade_of_le p h.1 h.2⟩
  rintro _ ⟨p, rfl⟩
  exact ⟨c.lower p, c.upper p⟩

theorem width_mul_rk_grade (p : W.pred (A ⊗ₒ X)) :
    c.width * rk (c.grade p) = rk (p ⊓ W.ten.cyl X c.hi) - rk (p ⊓ W.ten.cyl X c.lo) := by
  rw [width_mul_rk, raw_grade]
  have h := rk_sup_add_rk_inf (p ⊓ W.ten.cyl X c.hi) (W.ten.cyl X c.lo)
  rw [inf_assoc, inf_eq_right.mpr (W.ten.cyl_mono X c.lt.le)] at h
  linarith

theorem width_mul_rk_cast (p : W.pred X) :
    c.width * rk (c.cast p) = rk (W.ten.rect c.hi p) - rk (W.ten.rect c.lo p) := by
  rw [cast, width_mul_rk_grade, TensorPP.rect, TensorPP.rect,
    inf_comm _ (W.ten.cyl _ c.hi), inf_comm _ (W.ten.cyl _ c.lo)]

theorem grade_mono : Monotone (c.grade (X := X)) :=
  c.track.grade_mono

@[simp] theorem grade_top : c.grade (⊤ : W.pred (A ⊗ₒ X)) = ⊤ :=
  c.track.grade_top

@[simp] theorem grade_bot : c.grade (⊥ : W.pred (A ⊗ₒ X)) = ⊥ :=
  c.track.grade_bot

theorem grade_inc (f : Mor X Y) {p : W.pred (A ⊗ₒ X)} {q : W.pred (A ⊗ₒ Y)}
    (h : W.map (A ◁ₐ f) p ≤ q) :
    c.sys.map f (c.grade p) ≤ c.grade q :=
  c.track.grade_inc f h

theorem map_grade_le (f : Mor X Y) (p : W.pred (A ⊗ₒ X)) :
    c.sys.map f (c.grade p) ≤ c.grade (W.map (A ◁ₐ f) p) :=
  c.grade_inc f le_rfl

theorem grade_pre_le (f : Mor X Y) (q : W.pred (A ⊗ₒ Y)) :
    c.grade (W.pre (A ◁ₐ f) q) ≤ c.sys.pre f (c.grade q) :=
  c.sys.map_le_iff.mp (c.grade_inc _ (W.map_le_iff.mpr le_rfl))

theorem grade_map_iso (e : IsoA X Y) (p : W.pred (A ⊗ₒ X)) :
    c.grade (W.map (A ◁ₐ e.hom) p) = c.sys.map e.hom (c.grade p) := by
  refine le_antisymm ?_ (c.map_grade_le ..)
  rw [c.sys.map_hom, ← c.sys.map_le_iff]
  exact c.grade_inc _ (W.map_inv_hom ((tLeft A).iso e) p).le

theorem grade_cyl12 (Y : C) (p : W.pred (A ⊗ₒ X)) :
    c.grade (W.ten.cyl12 Y p) = c.sys.ten.cyl Y (c.grade p) :=
  (TensorPP.track_cyl_grade (S := W.toRankPP.toPP.pull (tLeft A)) (W.ten.spectate A) c.track
    (fun _ _ => W.ten.cyl_assoc c.lo ..) (fun _ _ => W.ten.cyl_assoc c.hi ..) Y p).symm

theorem grade_cyl13 (Y : C) (p : W.pred (A ⊗ₒ X)) :
    c.grade (W.ten.cyl13 Y p) = c.sys.ten.lcyl Y (c.grade p) := by
  rw [TensorPP.cyl13, grade_map_iso, grade_cyl12]
  rfl

theorem cast_mono : Monotone (c.cast (X := X)) :=
  c.grade_mono.comp (W.ten.lcyl_mono A)

@[simp] theorem cast_top : c.cast (⊤ : W.pred X) = ⊤ := by
  rw [cast, TensorPP.lcyl_top, grade_top]

@[simp] theorem cast_bot : c.cast (⊥ : W.pred X) = ⊥ := by
  rw [cast, TensorPP.lcyl_bot, grade_bot]

theorem cast_inc (f : Mor X Y) {p : W.pred X} {q : W.pred Y} (h : W.map f p ≤ q) :
    c.sys.map f (c.cast p) ≤ c.cast q :=
  c.grade_inc f ((W.ten.lcyl_map A f p).symm.le.trans (W.ten.lcyl_mono A h))

theorem map_cast_le (f : Mor X Y) (p : W.pred X) :
    c.sys.map f (c.cast p) ≤ c.cast (W.map f p) :=
  c.cast_inc f le_rfl

theorem cast_pre_le (f : Mor X Y) (q : W.pred Y) :
    c.cast (W.pre f q) ≤ c.sys.pre f (c.cast q) :=
  c.sys.map_le_iff.mp (c.cast_inc _ (W.map_le_iff.mpr le_rfl))

theorem cast_map_iso (e : IsoA X Y) (p : W.pred X) :
    c.cast (W.map e.hom p) = c.sys.map e.hom (c.cast p) := by
  rw [cast, cast, TensorPP.lcyl_map, grade_map_iso]

theorem cast_cyl (Y : C) (p : W.pred X) :
    c.cast (W.ten.cyl Y p) = c.sys.ten.cyl Y (c.cast p) := by
  rw [cast, cast, TensorPP.lcyl_cyl_eq, grade_cyl12]

theorem cast_lcyl (Y : C) (p : W.pred X) :
    c.cast (W.ten.lcyl Y p) = c.sys.ten.lcyl Y (c.cast p) := by
  rw [TensorPP.lcyl, TensorPP.lcyl, cast_map_iso, cast_cyl]

theorem grade_map_of_top (h : c.hi = ⊤) (f : Mor X Y) (p : W.pred (A ⊗ₒ X)) :
    c.grade (W.map (A ◁ₐ f) p) = c.sys.map f (c.grade p) := by
  refine le_antisymm ?_ (c.map_grade_le ..)
  rw [← raw_le_raw, raw_grade, raw_map, raw_grade, h, TensorPP.cyl_top,
    TensorPP.cyl_top, inf_top_eq, inf_top_eq]
  exact sup_le_sup (W.map_mono _ le_sup_left) le_rfl

theorem grade_pre_of_bot (h : c.lo = ⊥) (f : Mor X Y) (q : W.pred (A ⊗ₒ Y)) :
    c.grade (W.pre (A ◁ₐ f) q) = c.sys.pre f (c.grade q) := by
  refine le_antisymm (c.grade_pre_le ..) ?_
  rw [← raw_le_raw, raw_grade, raw_pre, raw_grade, h, TensorPP.cyl_bot,
    TensorPP.cyl_bot, sup_bot_eq, sup_bot_eq]
  exact inf_le_inf (W.pre_mono _ inf_le_left) le_rfl

theorem cast_map_of_top (h : c.hi = ⊤) (f : Mor X Y) (p : W.pred X) :
    c.cast (W.map f p) = c.sys.map f (c.cast p) := by
  rw [cast, cast, TensorPP.lcyl_map, grade_map_of_top c h]

theorem cast_pre_of_bot (h : c.lo = ⊥) (f : Mor X Y) (q : W.pred Y) :
    c.cast (W.pre f q) = c.sys.pre f (c.cast q) := by
  rw [cast, cast, TensorPP.lcyl_pre, grade_pre_of_bot c h]

theorem isUniformInducing_raw : IsUniformInducing (c.raw (X := X)) := by
  rw [Metric.isUniformInducing_iff, Metric.uniformContinuous_iff]
  refine ⟨fun ε h => ⟨ε / c.width, div_pos h c.width_pos, ?_⟩,
    fun ε h => ⟨c.width * ε, mul_pos c.width_pos h, ?_⟩⟩
  · intro p q
    rw [← width_mul_dist, lt_div_iff₀' c.width_pos]
    exact id
  · intro p q
    rw [← width_mul_dist, mul_lt_mul_iff_right₀ c.width_pos]
    exact id

instance [W.Complete] : c.sys.Complete where
  completeSpace X := by
    apply (c.isUniformInducing_raw (X := X)).completeSpace
    rw [range_raw]
    let := RankMetric.orderClosedTopology (W.pred (A ⊗ₒ X))
    exact isClosed_Icc.isComplete

end Corner
end OAI.NumberTheory.Langlands.WireSys
