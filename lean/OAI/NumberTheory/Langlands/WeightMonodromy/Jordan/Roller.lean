module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.PanelPermit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Realization
public import OAI.NumberTheory.Langlands.Panel.EvalAPI
public import OAI.NumberTheory.Langlands.EvalBasic

/-!
# Realizing the networks

A roller is a sequence of panels over the alphabet of one pad. The
central objects varying through the sequence become arenas; the
points are square-integrable scored flags on images in the panel,
and the beams are gradings.

We track two rates:
* rate per word (tends to zero); account also for the repetitions;
* a bound m on entropy per word; this also controls the precision
  required on layout defects.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open _root_.Filter Topology

section

variable {C D : Ac.{0}}
  [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D]

/-- Action on scores for a grading. -/
structure Move.Action {X Y : C} (m : Move X Y) (J : AF C D) where
  map : Score2 (Sb (J X)) → Score2 (Sb (J Y))
  ge (x t) : (map x).ge t = Finset.univ.sup fun i =>
    (J.relMap (m.gr.cut i)).push (x.ge t)
  diag (x) : pairing (map x) (map x) = pairing x x
  gain (x y) : pairing x y ≤ pairing (map x) (map y)

end

/-- Background on score spaces that we need. -/
class ScoreReady : Prop where
  cat {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D] (X : D) :
    CAT0Cone (Score2 (Sb X))
  complete {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D] (X : D) :
    CompleteSpace (Score2 (Sb X))
  action {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
      [Abel D] [Measured D] [LengthComplete D] {X Y : C}
      (m : Move X Y) (J : AF C D) :
    J.Exact → Nonempty (m.Action J)

structure Roller (P : Pad) where
  box (j) : Panel.Bundle (P.paper.Ω j)
  sparse (j) : (box j).panel.Sparse
  rate (j) : (box j).panel.rate = P.paper.rate j
  decay : Tendsto P.rate atTop (𝓝 0)
  le_one (j) : P.rate j ≤ 1
  m : ℕ → ℕ
  two (j) : 2 ≤ m j
  grows : Tendsto m atTop atTop
  growth : Growth P m

namespace Roller
variable {P : Pad} (R : Roller P)

abbrev pan (j) := (R.box j).panel
abbrev ℓ (j) := len (R.box j).C

/-- Arena at one roller. -/
structure SceneRoot where
  val (j) : (R.box j).C
  size (j) : R.ℓ j (val j) = 1

abbrev motion (X Y : R.SceneRoot) := ∀ j, Move (X.val j) (Y.val j)

section

variable [ScoreReady]

@[implicit_reducible]
def tube (X : R.SceneRoot) : Tube where
  X j := Score2 (Sb ((R.pan j).J (X.val j)))
  cat _ := ScoreReady.cat _
  complete _ := ScoreReady.complete _

variable {X Y : R.SceneRoot}

@[implicit_reducible]
def step (m : R.motion X Y) (j) : (m j).Action (R.pan j).J :=
  (ScoreReady.action (m j) (R.pan j).J (R.pan j).exactJ).some

@[implicit_reducible]
def beam (m : R.motion X Y) : Beam (R.tube X) (R.tube Y) where
  toFun x := ⟨fun j => (R.step m j).map (x.run j)⟩
  diag x := congrArg sn (funext fun j => (R.step m j).diag (x.run j))
  gain x y := sn_mono (fun j => (R.step m j).gain (x.run j) (y.run j))

def model (j) (x : (R.box j).C) : Model P.paper j where
  X := Score2 (Sb ((R.pan j).J x))
  cat := ScoreReady.cat _
  book := (R.pan j).book x
  sparse := R.sparse j x

end

/-! Estimates. -/

def M (j : ℕ) : ℝ := R.m j

def rising (a : ℝ) (j) := a * R.M j

/-- Layout defect at most the eighth power. -/
def η (j) := ((R.M j)⁻¹)^3

theorem high (j) : 1 < R.M j := by
  unfold M
  exact_mod_cast (show 1 < R.m j from R.two j)

theorem pos (j) : 0 < R.M j := zero_lt_one.trans (R.high j)

theorem η_pos (j) : 0 < R.η j := pow_pos (inv_pos.mpr (R.pos j)) _

theorem η_lt (j) : R.η j < 1 :=
  pow_lt_one₀ (inv_pos.mpr (R.pos j)).le (inv_lt_one_of_one_lt₀ (R.high j)) (by decide)

theorem precision (j) : tol (R.m j) ≤ R.η j ^ 8 := by
  unfold tol η
  rw [← pow_mul, ← inv_pow]
  exact pow_le_pow_of_le_one (inv_pos.mpr (R.pos j)).le
    (inv_lt_one_of_one_lt₀ (R.high j)).le (by decide)

theorem vanishes : Tendsto (fun j => (R.M j)⁻¹) atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp R.grows).inv_tendsto_atTop

theorem vanish (a c : ℝ) :
    Tendsto (fun j => c * R.η j * R.rising a j) atTop (𝓝 0) := by
  have h j : c * R.η j * R.rising a j = (c * a) * ((R.M j)⁻¹)^2 := by
    have := R.pos j
    unfold η rising
    field_simp
  simp only [h]
  simpa using (R.vanishes.pow 2).const_mul (c * a)

theorem vanish₂ (a b c : ℝ) :
    Tendsto (fun j => c * R.η j * R.rising a j * R.rising b j) atTop (𝓝 0) := by
  have h j : c * R.η j * R.rising a j * R.rising b j =
      (c * a * b) * (R.M j)⁻¹ := by
    have := R.pos j
    unfold η rising
    field_simp
  simp only [h]
  simpa using R.vanishes.const_mul (c * a * b)

theorem pan_rate (j) : (R.pan j).rate * P.count j = P.rate j := by
  rw [R.rate]
  exact div_mul_cancel₀ _ (P.count_pos j).ne'

theorem calm {I : Tags} {x : Ink P.paper I} (hx : Budgeted x) :
    ∃ a, ∀ j, (R.pan j).Calm (x j) (R.rising a j) := by
  obtain ⟨b, hb⟩ := hx
  obtain ⟨c, hc⟩ := R.growth
  let a := max (|b| * c) 1
  have ha : 1 ≤ a := le_max_right ..
  refine ⟨a, fun j => ?_⟩
  have h : 1 ≤ R.rising a j := one_le_mul_of_one_le_of_one_le ha (R.high j).le
  refine ⟨zero_le_one.trans h, fun i => Real.sqrt_le_iff.mpr ⟨zero_le_one.trans h, ?_⟩⟩
  have hlog : 0 ≤ Real.log (Nat.card (P.W j)) := Real.log_nonneg (by
    exact_mod_cast (Nat.card_pos (α := P.W j)))
  calc
    _ ≤ (R.pan j).rate * (b * Real.log (Nat.card (P.κ j → P.W j))) :=
        mul_le_mul_of_nonneg_left (hb j i) (R.pan j).rate_nonneg
    _ = b * (P.rate j * Real.log (Nat.card (P.W j))) := by
        rw [Nat.card_fun, Nat.cast_pow, Real.log_pow, ← R.pan_rate]
        unfold Pad.count
        ring
    _ ≤ |b| * (c * R.M j) :=
        mul_le_mul (le_abs_self b)
          ((mul_le_of_le_one_left hlog (R.le_one j)).trans (hc j))
          (mul_nonneg (P.rate_pos j).le hlog) (abs_nonneg _)
    _ ≤ R.rising a j := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left ..) (R.pos j).le
    _ ≤ _ := le_self_pow₀ h (by decide)

def fee (j) := tol (R.m j)

theorem fee_nn (j) : 0 ≤ R.fee j := by unfold fee tol; positivity

theorem fee_le (j) : R.fee j ≤ R.η j ^ 4 := (R.precision j).trans
  (pow_le_pow_of_le_one (R.η_pos j).le (R.η_lt j).le (by decide))

theorem fee_le_η (j) : R.fee j ≤ R.η j := (R.fee_le j).trans
  (pow_le_of_le_one (R.η_pos j).le (R.η_lt j).le (by decide))

/-- An admissible series of layouts. -/
structure Rig (X : R.SceneRoot) (I : Tags) where
  finite (j) : Finite (I j)
  val (j) : Layout (X.val j) (I j)
  cost (j) : (val j).defect (R.ℓ j) ≤ R.fee j

def root (X : R.SceneRoot) : R.Rig X oneTag where
  finite _ := inferInstance
  val j := Layout.triv (X.val j)
  cost _ := le_trans (Layout.defect_triv _).le (R.fee_nn _)

namespace Rig
variable {R} {X Y : R.SceneRoot} {I J : Tags} (L : R.Rig X I)

@[implicit_reducible]
def fintype (L : R.Rig X I) (j) : Fintype (I j) := letI := L.finite j; Fintype.ofFinite _

lemma fine₂ (j) : (L.val j).Fine (R.η j ^ 2) where
  pos := pow_pos (R.η_pos j) _
  one := pow_le_one₀ (R.η_pos j).le (R.η_lt j).le
  size := (X.size j).le.trans (by norm_num)
  defect := by rw [← pow_mul]; exact (L.cost j).trans (R.precision j)

lemma fine (j) : (L.val j).Fine (R.η j) := (L.fine₂ j).of_sq (R.η_pos j)

def Arrow (N : R.Rig X J) (f : Route I J) : Prop :=
  ∀ j, (L.val j).Refines (R.ℓ j) (N.val j) (f j) (R.fee j)

def Tracks (m : R.motion X Y) (N : R.Rig Y I) : Prop :=
  ∀ j, (m j).gr.Copies (R.ℓ j) (L.val j) (N.val j) (R.fee j)

theorem arrow_root : L.Arrow (R.root X) (fun _ _ => ()) :=
  fun j => Layout.refines_triv _ (L.cost j)

section
variable [∀ j, Finite (J j)] (f : Route I J)

def map : R.Rig X J where
  finite _ := inferInstance
  val j := (L.val j).map (f j)
  cost j := L.cost j

theorem arrow_map : L.Arrow (L.map f) f :=
  fun _ => Layout.Aligns.refl (R.fee_nn _)

theorem arrow_comp {K : Tags} {N : R.Rig X K} {g : Route J K}
    (h : (L.map f).Arrow N g) : L.Arrow N (fun j => g j ∘ f j) := by
  intro j
  rw [Layout.Refines, ← Layout.map_map]
  exact h j

end

def ev [ScoreReady] (x : Ink P.paper I) : Pt (R.tube X) :=
  ⟨fun j => (R.pan j).eval (L.val j) (x j)⟩

end Rig
end Roller

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
