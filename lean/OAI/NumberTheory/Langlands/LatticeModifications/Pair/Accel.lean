module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Engine
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Station
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.NumberTheory.Langlands.BUP.Gather

/-!
# Accelerator

Interface for P4 `pair:system` and `pair:faster`. We work with an
ultrafilter step as spectator category. In each component we have
a device (`Device`: engine on given category). The station on the step
maps to the bup of component categories and its coefficients to
the step of coefficients.

`Accel` records:
* these maps;
* a global comparison with the componentwise box observation;
* a global comparison with componentwise realization.

To ignite components with the comparison data we also need
an implementation. Here θ is a comparison span at each component, on
the box wire. `a.Realizes θ` says that for each spectator, on the seed
tensored with that spectator, θ tensored with the spectator can be used
to realize the square of comparisons (we can choose the seed comparison
independently for each spectator).

See `PowerAPI` for the theorem statement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open DG
open scoped Ac

/-- Like `Engine`, fixing the category. -/
structure Device (A : Ac.{0}) [Tensor A] (s : Format) (C : TriCat.{0}) where
  price : Price C
  coeff : Ac.{0}
  [abel : Abel coeff]
  [measured : Measured coeff]
  action : ActionA C.ac A
  coeffAction : ActionA coeff A
  screen : Screen s C coeff
  boxData : action.ModData coeffAction (screen.view s.box)
  seed : C.ac
  one : coeff

attribute [instance] Device.abel Device.measured

abbrev Device.engine {A : Ac.{0}} [Tensor A] {s : Format}
    {C : TriCat.{0}} (d : Device A s C) : Engine A s :=
  ⟨C, d.price, d.coeff, d.action, d.coeffAction, d.screen, d.boxData, d.seed, d.one⟩

variable {I : Type} {U : UFrame I} {A : I → Ac.{0}}
  [∀ i, Tensor (A i)] [∀ i, Abel (A i)] [∀ i, Measured (A i)]
  [∀ i, TensorMeasured (A i)]
variable [Serre.Available.{0}]
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
  {s : Format} {b : Base (U.ranked A).cat}

variable (U)

/-- The step for the component coefficients. -/
abbrev devicePlan (d : ∀ i, Device (A i) s (C i).triCat) :=
  U.ranked (fun i => (d i).coeff)

variable {U}

/-- Comparison at the box for an acceleration. -/
structure Accel (x : Station b s) (K : BUP U C)
    (d : ∀ i, Device (A i) s (C i).triCat) where
  acc : AF b.cat.ac K.cat.triCat.ac
  loc : AF x.coeff (devicePlan U d).cat
  box : K.Gather (devicePlan U d) (fun i => (d i).engine.box)
  square : AI ((x.grid.eval s.box).seq loc) (acc.seq box.get)
  ok (v : (U.ranked A).cat) :
    (devicePlan U d).ok (fun i => (d i).engine.real (v.rep i))
  wire (v : (U.ranked A).cat) :
    IsoA (loc (x.real v)) ((devicePlan U d).obj _ (ok v))

variable {x : Station b s} {d : ∀ i, Device (A i) s (C i).triCat}

namespace Accel

variable (a : Accel x K d)

abbrev realized (v : (U.ranked A).cat) : (devicePlan U d).cat :=
  (devicePlan U d).obj _ (a.ok v)

/-- Price and length exactness, and wire naturality. -/
structure Good : Prop where
  fits : K.MatchesNow (fun i => (d i).price)
  display : x.price.Display (K.nowPrice (fun i => (d i).price) fits.priced) a.acc.untri
  loc : a.loc.Scales 1
  natural (v w : (U.ranked A).cat) (f : ∀ i, Mor (v.rep i) (w.rep i)) :
    a.loc.map (x.real.map ((U.ranked A).map v w f)) ≫ₐ (a.wire w).hom =
      (a.wire v).hom ≫ₐ
        (devicePlan U d).map _ (a.realized w) fun i => (d i).engine.real.map (f i)

/-- Comparison isomorphism on an amplified seed. -/
def identify (v : (U.ranked A).cat) (X : K.pre.Obj)
    (g : IsoA (a.acc (b.w v)) (K.cat.triCat.pack (K.ob X))) :
    IsoA (a.realized (x.box ⊗ₒ v)) (a.box.raw X) :=
  (a.wire _).symm.trans <|
    (a.loc.iso (x.seed.run _ _)).trans <|
    (a.square.app _).trans <|
    (a.box.get.iso g).trans (a.box.app X)


variable (θ : ∀ i, (d i).engine.Theta (x.box.rep i))

variable (K d)

abbrev SeedBulk (v : (U.ranked A).cat) : Prop :=
  K.Bulk (fun i => (C i).triCat.unpack ((d i).engine.w (v.rep i)))

variable {K d}

abbrev seedRep {v} (bv : SeedBulk K d v) : K.pre.Obj := ⟨_, bv⟩

abbrev Admissible (v : (U.ranked A).cat) : Prop :=
  (devicePlan U d).ok (fun i => (d i).coeffAction (θ i).src (v.rep i))

abbrev src {v} (h : Admissible θ v) :=
  (devicePlan U d).obj _ h

def left {v} (h : Admissible θ v) :
    Mor (src θ h) (a.realized (x.box ⊗ₒ v)) :=
  (devicePlan U d).map _ _ fun i => (θ i).inWire (v.rep i)

def right {v} (h : Admissible θ v) (bv : SeedBulk K d v) :
    Mor (src θ h) (a.box.raw (seedRep bv)) :=
  (devicePlan U d).map _ _ fun i => (θ i).inBox (v.rep i)

/-- θ gives the comparison isomorphism on every spectator. -/
def Realizes : Prop :=
  ∀ v, ∃ (h : Admissible θ v) (bv : SeedBulk K d v) (g : _),
    (a.left θ h).Epic ∧
    a.left θ h ≫ₐ (a.identify v (seedRep bv) g).hom = a.right θ h bv

end Accel

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
