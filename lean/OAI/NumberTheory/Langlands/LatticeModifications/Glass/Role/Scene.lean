module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Replay
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Floodlight
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Forecast

/-!
# A scene to march: moving offers across a hall
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

open scoped Classical

variable [Serre.Available.{u}] {X : Role U r} {b : Audio f C P v}
  {z : Dance S} {h : Hall N v z} {D : Program}
  {e : Plays X.A k} {pitch : BandPitch N} {T : X.Line b N}

structure Scene (h : Hall N v z) where
  crowd : h.Room
  t (i) : h.Arch i → ℝ
  g (i) : h.Arch i → ℝ

structure Scene.Lit (w : Scene h) (D : Program) (a : Badge) (q : ℝ) : Prop where
  house : Hall.House w.crowd a
  menu : ∀ᶠ i in U.f, ∀ j ∈ (w.crowd i).localSet,
    w.t i j ∈ D.launches ∧ w.g i j ∈ D.keys.notes ∧ w.t i j + w.g i j = q

def Scene.Playing (w : Scene h) (a : Badge) (ratio : ℝ → ℝ) :=
  ∀ᶠ i in U.f, ∀ j ∈ (w.crowd i).localSet,
    0 < w.g i j ∧ ∀ u,
      ((w.crowd i).teeth j u).card = teeth r a (ratio (w.g i j)) i u

def Scene.grad (w : Scene h) (a : Badge) (tickets : X.Tickets b h.Seat) (i) (s : h.Seat i) :=
  tickets i s (Glass.cheap a (w.t i s.1)) (Glass.cheap a (w.g i s.1))

def Scene.batch (w : Scene h) (a : Badge) (tickets : X.Tickets b h.Seat) : X.Vox b :=
  fun i => (w.crowd i).seats.sup (w.grad a tickets i)

structure Backer (X : Role U r) (b : Audio f C P v) (h : Hall N v z) (a : Badge) : Prop where
  visit : X.Visit N
  pace : Tempo r U N X.A a
  sub : X.A ⊆ h.actors
  mint : X.Mint b N.stand
  revenue : Tendsto (fun i => X.buck b i / (X.aerial b).unit i / stake r a i)
    U.f (𝓝 X.rate)

lemma Backer.star (d : X.Backer b h a) : a ∈ h.actors.atSlot k :=
  Badges.mem_atSlot.mpr ⟨d.sub d.pace.mem, (Badges.mem_atSlot.mp d.pace.fast.1).2⟩

omit [Serre.Available] in
lemma per_unit (X : Role U r) (b : Audio f C P v) (i) :
    0 ≤ X.buck b i / (X.aerial b).unit i :=
  (div_pos (buck_pos ..) (Aerial.unit_pos ..)).le

variable {w : Scene h} {q : ℝ}

def price (X : Role U r) (pad : ℝ) (t : Tint) := pad^X.A.card * X.factor t

omit [Serre.Available] [GenericKit] [VelocityKit] in
lemma price_pos (X : Role U r) {pad : ℝ} (hp : 0 < pad) (t) : 0 < X.price pad t :=
  mul_pos (pow_pos hp _) (factor_pos ..)

omit [Serre.Available] in
lemma face_eq (X : Role U r) (b : Audio f C P v) (pad i t) :
    X.face b pad i t = X.buck b i * X.price pad t := by
  rw [face, cash_scale, price, buck]
  ring

lemma Voted.matinee {T : X.Tickets b h.Seat} {p'}
    (vote : Voted D T p') (d : X.Backer b h a) (lit : w.Lit D a q) :
    Matinee D.H (X.buck b) (fun i => (w.crowd i).seats) (w.grad a T) where
  pos i := buck_pos ..
  count := lit.house.small d.pace d.star (per_unit X b) d.revenue
  rated := by
    let fee t := X.price D.pad (Glass.cheap a t)
    obtain ⟨m, bnd⟩ := (D.launches.finite_toSet.image fee).bddAbove
    refine ⟨max 0 m, le_max_left .., ?_⟩
    filter_upwards [lit.menu, vote] with i hi gi s hs
    refine ⟨(gi s).killed .., le_trans ((gi s).budget _ _
      (face_pos _ _ (one_pos.trans D.pad_gt) _ _).le) ?_⟩
    rw [face_eq]
    apply mul_le_mul_of_nonneg_left _ (buck_pos ..).le
    apply le_max_of_le_right
    exact bnd ⟨_, (hi _ (Trellis.mem_seats.mp hs).1).1, rfl⟩

lemma Recording.erase (rec' : Recording z e a D h.tier pitch T)
    (d : X.Backer b h a) (lit : w.Lit D a q) :
    ((X.aerial b).sound v).sub (w.batch a (air T h)) =
      ((X.aerial b).sound v).sub (w.batch a (replay T h)) := by
  obtain ⟨_, _, _, g⟩ := rec'.listen
  have m : Voted D (air T h) (singlePitch pitch h) := g.mono fun i hi s => (hi s).quotes
  exact (m.matinee d lit).erase D.Hpos.le
    (lit.house.loss d.pace d.star (per_unit X b) d.revenue)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
