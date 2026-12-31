module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard

/-!
# Cubes with one kind of horizontal increment

In addition to native increments (from the same orchard), allow
increments imported from another orchard via a road. Each cube
uses just one road, though several roads can be important in the
same application.

Two caps: `cap` in the destination orchard, needed for the shelf
and cost laws; `src` in the source orchard, needed when raising
the increment. These aren't attached to the road; the same cube
criterion (`Mixable`) works for all caps.
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar

namespace Orchard

open Cube

variable {σ τ : Type} (O : Orchard σ) (P : Orchard τ)

/-- A price admitting a shelf, strictly below the cap;
no curvature positivity needed. -/
structure Tick (cap : WithTop ℝ) (x : σ → ℝ) (a : O.Fee) : Prop where
  wide : O.wide x
  valid : O.Valid a
  below : O.Below cap a

/-- Data of an increment. -/
@[ext]
structure Note where
  x : σ → ℝ
  a : O.Fee

/-- Conditions on the horizontal increment in an experiment.
For `up` only the new note is required to meet them. -/
structure Plays (src : WithTop ℝ) (e : O.Note) : Prop where
  live : O.Live e.x e.a
  below : O.Below src e.a

structure Up (src : WithTop ℝ) (e e' : O.Note) : Prop where
  x : e'.x = e.x
  le : e.a ≤ e'.a
  plays : O.Plays src e'

structure Road where
  w : (σ → ℝ) →ₗ[ℝ] (τ → ℝ)
  site : P.S → O.S

/-- Identity road for native increments. -/
def native : O.Road O where
  w := LinearMap.id
  site := id

namespace Road
variable {O P} (R : O.Road P)

def pull : O.Fee →ₗ[ℝ] P.Fee where
  toFun a := fun s => a (R.site s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pull_apply (a : O.Fee) (s) : R.pull a s = a (R.site s) := rfl

lemma monotone : Monotone R.pull := fun _ _ h s => h (R.site s)

lemma pull_shift (a : O.Fee) (r) : R.pull (addC a r) = addC (R.pull a) r := rfl

structure Good : Prop where
  mem {a} : a ∈ O.costs → R.pull a ∈ P.costs
  valid {a} : O.Valid a → P.Valid (R.pull a)
  weak {x a} : O.weak x a → P.weak (R.w x) (R.pull a)
  wide {x y} : O.wide x → P.wide y → P.wide (y + R.w x)

lemma native_good (S : O.Sound) : O.native.Good where
  mem := id
  valid := id
  weak := id
  wide hx hy := S.wide_add hy hx

def yard (cap src : WithTop ℝ) : Yard where
  S := P.S
  Shape := τ → ℝ
  gross := P.gross
  tick := P.Tick cap
  strip y b _ := P.weak y b
  tail y b _ := P.Tail y b
  Note := O.Note
  up := O.Up src
  leap e y y' d := y' = y + R.w e.x ∧ d = R.pull e.a

/-- Full cube, rooted at shape y with price b; common increment e. -/
def full (cap src : WithTop ℝ) (n : ℕ) (W : ℝ)
    (y : τ → ℝ) (b : P.Fee) (e : O.Note) :
    Tile (R.yard cap src) n where
  W := W
  lo := 0
  z v := y + level v • R.w e.x
  a v := b + level v • R.pull e.a
  axis _ := some e

/-- Below-cap test using layers. -/
def Fits (cap : WithTop ℝ) (n : ℕ) (W : ℝ) (b : P.Fee) (e : O.Note) : Prop :=
  ∀ k : ℕ, k ≤ n → P.Below cap (addC (b + k • R.pull e.a) W)

/-- Geometric KS input for full cubes. -/
structure Mixable : Prop extends R.Good where
  pairable {cap src n W y b e} :
    0 < W → O.dim < n → P.Live y b → O.Plays src e → R.Fits cap n W b e →
    (R.full cap src n W y b e).Pairable

variable {R} {cap src : WithTop ℝ} {y : τ → ℝ} {b : P.Fee} {e : O.Note}

variable {x : σ → ℝ} {a : O.Fee}

lemma Good.live (h : R.Good) (S : P.Sound) (hb : P.Live y b) (he : O.Live x a) :
    P.Live (y + R.w x) (b + R.pull a) :=
  ⟨h.wide he.wide hb.wide,
    hb.valid.add (h.valid he.valid),
    S.weak_add hb.weak (h.weak he.weak)⟩

lemma Good.live_nat (h : R.Good) (S : P.Sound)
    (hb : P.Live y b) (he : O.Live x a) (k : ℕ) :
    P.Live (y + k • R.w x) (b + k • R.pull a) := by
  induction k with
  | zero => simpa using hb
  | succ k ih => simpa only [succ_nsmul, ← add_assoc] using h.live S ih he

lemma Good.fits_top (h : R.Good) (S : P.Sound)
    (hb : b ∈ P.costs) (he : e.a ∈ O.costs) {n W} :
    R.Fits ⊤ n W b e :=
  fun _ _ => S.bounded (S.shift_mem (P.costs.add_mem hb
    (P.costs.toAddSubmonoid.nsmul_mem (h.mem he) _)) _)

lemma Mixable.pairable_top (h : R.Mixable) (sO : O.Sound) (sP : P.Sound)
    {W n} (w : 0 < W) (d : O.dim < n)
    (hb : P.Live y b) (he : O.Live e.x e.a) :
    (R.full ⊤ ⊤ n W y b e).Pairable :=
  h.pairable w d hb ⟨he, sO.bounded he.mem⟩ (h.toGood.fits_top sP hb.mem he.mem)

lemma tick {w : ℝ} (p : (R.yard cap src).Paid y b w) :
    P.Tick cap y b := p.tick

lemma paid {w : ℝ} (p : (R.yard cap src).Paid y b w) : P.Live y b :=
  ⟨(tick p).wide, (tick p).valid, p.strip⟩

end Road

variable {O P} {cap : WithTop ℝ} {x : σ → ℝ} {a : O.Fee}

lemma Valid.tick (ha : O.Valid a) (S : O.Sound) (hx : O.wide x) :
    O.Tick ⊤ x a :=
  ⟨hx, ha, S.bounded ha.mem⟩

lemma Live.tick (ha : O.Live x a) (S : O.Sound) : O.Tick ⊤ x a :=
  ha.valid.tick S ha.wide

lemma Tick.mem (t : O.Tick cap x a) : a ∈ O.costs :=
  t.valid.mem

lemma Tick.live (t : O.Tick cap x a) (h : O.weak x a) : O.Live x a :=
  ⟨t.wide, t.valid, h⟩

lemma Plays.up_refl {e} (p : O.Plays cap e) : O.Up cap e e :=
  ⟨rfl, le_rfl, p⟩

/- Helpers also apply to general sites, but scoped here to avoid clashes. -/

lemma addC_zero {S : Type*} (a : S → ℝ) : addC a 0 = a := funext fun _ => add_zero _

lemma addC_add {S : Type*} (a : S → ℝ) (r s : ℝ) :
    addC a (r+s) = addC (addC a r) s :=
  funext fun _ => (add_assoc ..).symm

lemma addC_mono {S : Type*} {a b : S → ℝ} {r s : ℝ} (h : a ≤ b) (i : r ≤ s) :
    addC a r ≤ addC b s :=
  fun _ => add_le_add (h _) i

lemma le_addC {S : Type*} (a : S → ℝ) {r : ℝ} (h : 0 ≤ r) : a ≤ addC a r :=
  fun _ => le_add_of_nonneg_right h

lemma Live.room (ha : O.Live x a) (S : O.Sound) (R : P.Road O) (src)
    {W} (hi : O.Below cap (addC a W)) :
    (R.yard cap src).Room x a W := by
  intro r w hr hw h
  have ha' := ha.shift S hr
  have hb : O.Below cap (addC (addC a r) w) := by
    rw [← addC_add]; exact hi.mono (addC_mono le_rfl h)
  exact ⟨⟨ha.wide, ha'.valid, hb.mono (le_addC _ hw.le)⟩,
    ⟨ha.wide, ha'.valid.shift S hw.le, hb⟩, ha'.weak⟩

end Orchard
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
