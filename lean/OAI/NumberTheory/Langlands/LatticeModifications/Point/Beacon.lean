module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Fleck
public import OAI.NumberTheory.Langlands.LatticeModifications.Income

/-!
# Local outposts at a common tuner

Evaluation may vary with the microscopic index.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open CategoryTheory.Langlands

open scoped Ac
open EN Supply Terrain

variable [GenericKit.{0}]

structure Beacon (B : Backdrop) (I : Type) where
  p : Nat.Primes
  C : I → Ac.{0}
  [abel : ∀ i, Abel (C i)]
  [tau : ∀ i, TauDepth (C i)]
  [meas : ∀ i, Measured (C i)]
  [comp : ∀ i, LengthComplete (C i)]
  [localCore : ∀ i, LocalCore (C i)]
  [sem : ∀ i, SemTensor (C i)]
  [tail : ∀ i, TailTensor (C i)]
  [scalar : ∀ i, Subsingleton (Eval (C i))]
  cast (i) : TFun B.N (FB (C i))
  tuner : Tuner
  geo : I → Geo B.K
  choir (i) : Choir B.rates (geo i) p
  vocal (i) : Vocal (B.rep.seq (cast i).core) (geo i)

namespace Beacon

attribute [instance] abel tau meas comp localCore sem tail scalar

variable {B : Backdrop}

abbrev const (I : Type) (o : Outpost B) : Beacon B I where
  p := o.p
  C _ := o.C
  cast _ := o.cast
  tuner := o.tuner
  geo _ := o.geo
  choir _ := o.choir
  vocal _ := o.vocal

variable {I : Type} (o : Beacon B I)

abbrev out (i : I) : Outpost B where
  p := o.p
  C := o.C i
  cast := o.cast i
  tuner := o.tuner
  geo := o.geo i
  choir := o.choir i
  vocal := o.vocal i

variable [VelocityKit.{0}]

abbrev vox (i) : Vox B.rates o.p (o.C i) := (o.out i).vox

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F}

section
variable {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  (T : I → Terrain l y) (t : Terrain l y)
  (U : UFrame I) (z : I → Badge → ℕ) (A : Badges)

abbrev cap := (land T t z).capsule o.vox B.gears ⊤ A

abbrev Prize (x : ∀ i, (o.out i).Cuts S (A.withZoom (z i))) :=
  (o.cap T t z A).Award U ((land T t z).Allows A) (t.sched.harvest A) x

abbrev Paid :=
  (o.cap T t z A).Paid U ((land T t z).Allows A) (t.sched.harvest A)

abbrev lease {j} (f : Fleck (fun i => (T i).venue) j) :=
  (land T t z).lease A f (o.cap T t z A)

structure Lunch : Prop where
  valid : (o.cap T t z A).Valid U
  efficient : (o.cap T t z A).Efficient U
  paid : A.slots.card = 1 → o.Paid T t U z A
end

def Income (l : S.Scope o.p) : Prop :=
  ∀ {y : ℕ → S.QuakeShape} {U : UFrame I}
    {f : Face} {T : I → Terrain l y} {t : Terrain l y} {A z},
  Terrain.Climate U f T t → Terrain.Fits f t → Terrain.On U f A z →
    A.Nonempty → o.Lunch T t U z A

lemma income_const {o : Outpost B} {l : S.Scope o.p} (h : o.Income l) :
    (const I o).Income l := by
  intro y U f T t A z c fits on ne
  have H := h c fits on ne
  exact ⟨H.valid,H.efficient,H.paid⟩

end Beacon
end OAI.NumberTheory.Langlands.LatticeModifications.Point