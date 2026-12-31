module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Open
public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Active
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Bud

/-!
# Restrict the direction inventories at a station
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

open Supply Solo Plaza ArithmeticIntersections Arith ArithmeticShtukas Choreo
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k} {D : Daylight S}
  {G F : Face}

namespace Rose

variable {q : Nat.Primes} {l : S.Scope q} {a : S.QuakeShape}
  {θ : Tune l a} (R : Rose θ G F) {j : ℚ}

include R in
theorem leftPetal (h : (θ.high j).Sound) : Petal (θ.high j).left G where
  large := (full_left h).large
  sub := R.left
  hub := by
    change (θ.pair.x, θ.left.val.2) ∈ G
    rw [Tune.left_coord h.good]
    exact R.left_hub

include R in
theorem rightPetal (h : (θ.high j).Sound) : Petal (θ.high j).right F where
  large := (full_right h).large
  sub := R.right
  hub := by
    change (θ.pair.y, θ.right.val.2) ∈ F
    rw [Tune.right_coord h.good]
    exact R.right_hub

theorem leaf (h : (θ.high j).Sound) : PairLeaf R.tune.pair θ.pair :=
  wings_leaf h (R.leftPetal h) (R.rightPetal h)

theorem sound (h : (θ.high j).Sound) : (R.tune.high j).Sound :=
  wings_sound h (R.leftPetal h) (R.rightPetal h)

theorem wide (h : (θ.high j).Sound) : ∀ x, (R.tune.high j).Wide x → (θ.high j).Wide x :=
  wings_wide h (R.leftPetal h) (R.rightPetal h)

/-- Contact volume prescription depends on the palette only through
the aggregate polar lengths; it is unchanged on narrower widths. -/
theorem price (t : Terrain l (fun _ => a)) {x : PIT.Qty}
    (hx : R.tune.pair.face.supports x) :
    (R.tune.dial j).price t x = (θ.dial j).price t x := by
  have e : ((R.tune.dial j).patch t x).polar = ((θ.dial j).patch t x).polar := by
    funext i
    let f := fun (a : Col) => (x a : ℝ) * S.clock.len (t.colors a) i
    change ∑ a ∈ R.tune.pair.face, f a = ∑ a ∈ θ.pair.face, f a
    refine Finset.sum_subset R.sub (fun a _ ha => ?_)
    dsimp [f]
    rw [hx a ha, Rat.cast_zero, zero_mul]
  unfold Oasis.Dial.price Link.Patch.volume
  rw [e]

theorem sky {I : Type} {U : UFrame I} {f : Face} {T t}
    (h : θ.Sky D U f T t) : R.tune.Sky D U f T t :=
  { h with
    pair := (R.leaf (h.sound_high zero_lt_one)).small
    sub := R.sub.trans h.sub
    mild := fun i hi => h.mild i (R.sub hi) }

theorem fair {g : Rise l Unit} {v : Vineyard g} {R : Rose v.θ G F}
    {r : Wall.Reservoir} {f : Face} (h : v.Fair D r f)
    (b : Sponge.Rainbow v.t R.tune) : (v.bud R).Fair D r f where
  sky := R.sky h.sky
  harmonious := { h.harmonious with colors := fun i hi => h.harmonious.colors i (R.sub hi) }
  rainbow := b
  sparks := h.sparks

end Rose

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {I : Type} {U : UFrame I}

theorem Rose.site {H : Plaza.Station W U} (R : Rose H.θ G F) {r : Wall.Reservoir}
    (h : H.Site D r) (b : Sponge.Rainbow H.t R.tune) : (H.bud R).Site D r :=
  { h with
    fair := Rose.fair h.fair b
    apt := h.fits R.sub }

end OAI.NumberTheory.Langlands.LatticeModifications.Single
