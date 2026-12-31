module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Ink
public import OAI.NumberTheory.Langlands.EN.Atlas
public import OAI.NumberTheory.Langlands.AR.Room
import OAI.NumberTheory.Langlands.EN.Solar

/-!
# The loom: ambient thickness geometry

A `Loom n` packages a good world on the thick labels, of weights `n` and
with normalized rates. Its arithmetic system, stationary structure and
desk on the full plan are defined here, assuming `[EmAtlasTheorem]`
and `[AtlasTheorem]`. We give a few convenience lemmas for reading window
and generic subobjects as emitters.

Use `L.world` for the world with weights definitionally `n`; the structure
field `base` is for ease of construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick

open EN Arrows

variable {V : Type}

/-- Ambient thickness geometry. -/
structure Loom (n : V → ℝ) where
  base : World kit V
  wt_eq : base.wt = n
  n_pos (v : V) : 0 < n v
  good_base : GoodWorld base
  rate_base (A) : rate base.gen A = scale.rate A

namespace Loom

variable {n : V → ℝ} (L : Loom n)

@[implicit_reducible]
def world : World kit V := { L.base with wt := n }

lemma world_eq : L.world = L.base := by
  rcases L with ⟨_, rfl, _⟩
  rfl

lemma wt_world : L.world.wt = n := rfl

instance : GoodWorld L.world := L.world_eq.symm ▸ L.good_base

lemma rate_gen (A) : rate L.world.gen A = scale.rate A :=
  L.rate_base A

lemma rate_loc (v) (A) : rate (L.world.loc v) A = scale.rate A :=
  ((L.world.sun v).rate_target A).trans (L.rate_gen A)

lemma ratesOK : RatesOK L.world.gen plan.N :=
  fun _ h => (L.rate_gen _).trans h

lemma rates_loc (v) : RatesOK (L.world.loc v) plan.N :=
  L.ratesOK.solar (L.world.sun v)

variable [EmAtlasTheorem]

@[implicit_reducible]
def atlas : Atlas n plan.rows := L.world.atlas plan L.ratesOK L.n_pos

variable [AtlasTheorem]

@[implicit_reducible]
def ar : AR n := L.atlas.ar

@[implicit_reducible]
def stationary : L.ar.Stationary := L.atlas.stationary

@[implicit_reducible]
def indicators : L.atlas.gen.Indicators := L.atlas.gen.indicators

@[implicit_reducible]
def windows (v) : (L.atlas.loc v).Windows := (L.atlas.loc v).windows

lemma flat : L.ar.Flat := (L.world.flat_atlas ..).ar

@[implicit_reducible]
def desk : Fold.Desk L.ar where
  row := AF.id _

lemma regular : L.desk.Regular :=
  fun X => (L.indicators.len_gen X).trans (L.rate_gen (plan.label X).lab)

/-- A fixed family of room completions. -/
def rooms [Win.RoomAPI] : L.ar.Rooms L.stationary := L.ar.rooms L.stationary

/-- Read a window cut as a local emitter. -/
def read (v : V) (X : plan.rows) (a b : ℝ) (u : Sb (L.ar.win v X a b)) :
    Em (L.world.loc v) (plan.label X) :=
  ((L.windows v).lens a b).read (X := X) u

/-- Read a generic cut as a lamp. -/
def lamp (X : plan.rows) (u : Sb (L.ar.gen X)) : Em L.world.gen (plan.label X) :=
  L.indicators.lens.read u

variable (v : V) (X Y : plan.rows) (a b : ℝ)

lemma range_read :
    Set.range (L.read v X a b) = Set.Icc (Em.c _ _ a) (Em.c _ _ (max a b)) :=
  (L.windows v).range_read a b X

lemma read_le_read (u w) : L.read v X a b u ≤ L.read v X a b w ↔ u ≤ w :=
  ((L.windows v).lens a b).read_le_read (X := X)

lemma read_inf (u w) : L.read v X a b (u ⊓ w) = L.read v X a b u ⊓ L.read v X a b w :=
  ((L.windows v).lens a b).read_inf (X := X) ..

lemma read_sup (u w) : L.read v X a b (u ⊔ w) = L.read v X a b u ⊔ L.read v X a b w :=
  ((L.windows v).lens a b).read_sup (X := X) ..

lemma read_bot : L.read v X a b ⊥ = Em.c _ _ a :=
  ((L.windows v).lens a b).read_bot X

lemma read_top : L.read v X a b ⊤ = Em.c _ _ (max a b) :=
  ((L.windows v).lens a b).read_top X

lemma read_injective : Function.Injective (L.read v X a b) :=
  ((L.windows v).lens a b).read_injective (X := X)

lemma len_sb (u) :
    (len (L.ar.L v)).sb u = rk (L.read v X a b u) - a * rate (L.world.loc v) (plan.label X).lab :=
  ((L.windows v).lens a b).len_sb (X := X) u

lemma rk_lamp (u) : rk (L.lamp X u) = (len L.ar.G).sb u :=
  L.indicators.rk_read u

lemma read_move (u) (s) :
    L.read v X (a + s) (b + s) ((L.stationary.clock v X).move s u) = shift (L.read v X a b u) s :=
  (L.windows v).read_move s (X := X) u

lemma read_push {c d} (h : a ≤ c) (k : b ≤ d) (u) :
    L.read v X c d (((L.ar.win v X).ch a b c d).push u) =
      L.read v X a b u ⊔ Em.c _ _ c :=
  (L.windows v).read_push (X := X) h k u

lemma read_pull {c d} (h : a ≤ c) (k : b ≤ d) (u) :
    L.read v X a b (((L.ar.win v X).ch a b c d).pull u) =
      L.read v X c d u ⊓ Em.c _ _ (max a b) :=
  (L.windows v).read_pull (X := X) h k u

lemma read_sp (u) :
    L.read v X a b (L.ar.sp v u a b) =
      shift ((L.world.sun v).em (dilate (b - a) (L.lamp X u))) a :=
  L.atlas.read_sp L.indicators L.windows v u a b

lemma test (f : ALab.Approx plan.N (plan.label X) (plan.label Y)) (u w) :
    (((L.ar.win v).map (plan.dual X Y f)).seg a b).push w ≤ u ↔
      Emit (plan.label Y) f.toMap (L.read v X a b u).state (L.read v Y a b w).state :=
  (((L.windows v).lens a b).test (plan.dual X Y f) w u).trans
    (emScene.arr_dual _ _ (L.rates_loc v) f _ _)

end Loom
end OAI.NumberTheory.Langlands.WeightMonodromy.Thick
