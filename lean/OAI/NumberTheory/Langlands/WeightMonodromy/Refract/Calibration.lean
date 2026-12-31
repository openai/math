module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Radial
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Graded
public import OAI.NumberTheory.Langlands.AbelLength

/-! Calibration for window readings: dual registers and exact flags. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

open EN
open scoped Ac
set_option autoImplicit false

open MT

/-- Emitter in the temperature interval [0,h]. -/
def InTemp {G : Geo finiteKit} {U : AL} (h : ℝ) (x : Em G U) : Prop :=
  Em.c G U 0 ≤ x ∧ x ≤ Em.c G U h

/-- Dual register theory on [0,h]. -/
structure Audio (G : Geo finiteKit) (h : ℝ) where
  -- Order
  refl {U : AL} (x : Em G U) : x ≤ x
  trans {U : AL} {x y z : Em G U} : x ≤ y → y ≤ z → x ≤ z
  antisymm {U : AL} {x y : Em G U} : x ≤ y → y ≤ x → x = y
  interval (U : AL) : Em.c G U 0 ≤ Em.c G U h
  -- Duals and emitter lens
  cat : Ac.{0}
  [abel : Abel cat]
  ℓ : Length cat ℝ
  faithful : ℓ.Faithful
  dual : AL → cat
  play {U : AL} : Sb (dual U) → Em G U
  range {U : AL} (x : Em G U) : (∃ X, play X = x) ↔ InTemp h x
  le {U : AL} (X Y : Sb (dual U)) : play X ≤ play Y ↔ X ≤ Y
  length {U : AL} (X : Sb (dual U)) : ℓ.sb X = lon (play X).state
  -- Functor and images
  cast {U V : AL} : (U →+ V) →+ Mor (dual V) (dual U)
  id (U : AL) : cast (.id U) = aid _
  comp {U V W : AL} (f : U →+ V) (g : V →+ W) :
    cast (g.comp f) = cast g ≫ₐ cast f
  short {U V W : AL} (f : U →+ V) (g : V →+ W) (finj : Function.Injective f)
    (gsurj : Function.Surjective g) (ex : ∀ v, g v = 0 ↔ ∃ u, f u = v) :
    ShortExactA (cast g) (cast f)
  sees {U V : AL} (f : U →+ V) (X : Sb (dual U)) (Y : Sb (dual V)) :
    Sees (play Y) (play X).state f ↔ (cast f).push Y ≤ X
  pull {U V : AL} (f : U →+ V) (x : Em G U) (Y : Sb (dual V)) :
    Pulls x (play Y) f ↔ x = play ((cast f).push Y)
  relabel {U V : AL} (e : U ≃+ V) (x : Em G U) (y : Em G V)
    (hy : InTemp h y) (p : Pulls x y e) :
    x.state = push (⟨e.symm.toEquiv, trivial⟩ : Lab.Gate V.lab U.lab) y.state
  -- Products
  trivial_reads {U : AL} [Subsingleton U]
    {D : L} (z : State G D) (a : D → U) :
    Sees (Em.c G U 0) z a
  pair {U V : AL} (x : Em G U) (y : Em G V) (hx : InTemp h x) (hy : InTemp h y) :
    ∃ w : Em G (labOf (U × V)), InTemp h w ∧ w.state = x.state ⊗ₑ y.state ∧
      ∀ {D : L} (z : State G D) (a : D → U × V),
        Sees w z a ↔ Sees x z (fun d ↦ (a d).1) ∧ Sees y z (fun d ↦ (a d).2)

variable {B : Bank} {p : ℕ} [Fact p.Prime] {r : Mode}

/-- Grade calibration of a full Witt window. Truncation quotient gives
the shorter stack; grade i gives the ordinary window on radii scaled by p^i.
Stated using the arrow tests. In an `Audio`, these are respectively
preimage by the dual truncation and image by the dual last-place inclusion. -/
structure Grade (O : Optic B p r) (A : Sample p 1) (l : ℕ) (f : Image) (h : ℝ) : Prop where
  fit (k : ℕ) (q : k ≤ l) :
    WFit r A k f ∧ InTemp h (O.stack A k f)
  trunc (k : ℕ) (q : k ≤ l) (y : Probe B (Stack p k A)) (hy : InTemp h y) :
    Sees y (O.stack A l f).state (Stack.trunc q) ↔ y ≤ O.stack A k f
  grade (i : ℕ) (hi : i < l) :
    let g := slide (-(i * Real.log p)) f
    OFit r A g ∧ TopLE g h ∧ InTemp h (O.plain A g) ∧
    ∀ y : Probe B A, InTemp h y →
      (Sees (O.stack A (i+1) f) y.state (Stack.tail p i) ↔ O.plain A g ≤ y)

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract
