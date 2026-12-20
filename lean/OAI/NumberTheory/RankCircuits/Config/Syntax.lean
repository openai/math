module

public import OAI.NumberTheory.RankCircuits.Scene
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField

/-- Open positive band. -/
@[ext]
structure Band where
  a : ℝ
  b : ℝ
  pos : 0 < a
  lt : a < b

theorem Band.pos' (b : Band) : 0 < b.b := b.pos.trans b.lt

/-- Installation slope per sensor. -/
def Band.rate (b : Band) : ℝ := Real.log ((b.a+b.b)^2 / (4*b.a*b.b))

variable {S : Scene} {K α β γ : Type} [Field K]

/-- A reading placed at a site. We retain only its partition. -/
@[ext]
structure Record (S : Scene) (α : Type) where
  site : S.Site
  eqv : Setoid α

/-- An algebraic-integer sensor centered on the core.
Convention: endpoints center ± size, slopes a (right / plus), b (left / minus). -/
@[ext]
structure Sensor (K α : Type) [Field K] where
  band : Band
  read : α → 𝓞 K
  center : ℝ
  size : ℝ

def Sensor.plus (x : Sensor K α) := x.center + x.size
def Sensor.minus (x : Sensor K α) := x.center - x.size

/-- Configuration. -/
@[ext]
structure Config (S : Scene) (K α : Type) [Field K] where
  records : Multiset (Record S α)
  sensors : Multiset (Sensor K α)

namespace Config

instance : Zero (Config S K α) := ⟨⟨0,0⟩⟩
instance : Add (Config S K α) :=
  ⟨fun x y => ⟨x.records+y.records, x.sensors+y.sensors⟩⟩

@[simp] theorem records_zero : (0 : Config S K α).records = 0 := rfl
@[simp] theorem sensors_zero : (0 : Config S K α).sensors = 0 := rfl
@[simp] theorem records_add (x y : Config S K α) :
    (x+y).records = x.records + y.records := rfl
@[simp] theorem sensors_add (x y : Config S K α) :
    (x+y).sensors = x.sensors + y.sensors := rfl

instance : AddCommMonoid (Config S K α) where
  zero_add _ := by ext1 <;> simp
  add_zero _ := by ext1 <;> simp
  add_assoc _ _ _ := by ext1 <;> simp [add_assoc]
  add_comm _ _ := by ext1 <;> simp [add_comm]
  nsmul := nsmulRec

/-- Records alone separate labels. -/
def Sep (x : Config S K α) : Prop :=
  ∀ ⦃a b : α⦄, (∀ r ∈ x.records, r.eqv.r a b) → a = b

def Good (x : Config S K α) : Prop :=
  ∀ z ∈ x.sensors, 0 ≤ z.size

structure Valid (x : Config S K α) : Prop where
  sep : x.Sep
  good : x.Good

/-- Records at the site determine this reading. -/
def Holds (x : Config S K α) (p : S.Site) {B : Type*} (f : α → B) : Prop :=
  ∀ ⦃a b : α⦄, (∀ r ∈ x.records, r.site = p → r.eqv.r a b) → f a = f b

def record (p : S.Site) {B : Type*} (f : α → B) : Config S K α :=
  ⟨{⟨p,Setoid.ker f⟩},0⟩

def sensor (z : Sensor K α) : Config S K α :=
  ⟨0,{z}⟩

/-- Same as sensor. -/
abbrev mask (b : Band) (f : α → 𝓞 K) (c s : ℝ) : Config S K α :=
  sensor ⟨b,f,c,s⟩

/-- Transform records and sensors. -/
def map (r : Record S α → Record S β) (z : Sensor K α → Sensor K β) :
    Config S K α →+ Config S K β where
  toFun x := ⟨x.records.map r, x.sensors.map z⟩
  map_zero' := by simp; rfl
  map_add' _ _ := by ext1 <;> simp

/-- Pullback along label map. -/
def pull (f : α → β) : Config S K β →+ Config S K α :=
  map (fun r => ⟨r.site,r.eqv.comap f⟩)
    (fun z => ⟨z.band,z.read ∘ f,z.center,z.size⟩)

/-- Independent product. -/
def prod (x : Config S K α) (y : Config S K β) : Config S K (α × β) :=
  pull Prod.fst x + pull Prod.snd y

def shift (c : ℝ) : Config S K α →+ Config S K α :=
  map (fun r => {r with site := Scene.shift c r.site})
    (fun z => {z with center := z.center + c})

def scale (t : ℝ) : Config S K α →+ Config S K α :=
  map (fun r => {r with site := t • r.site})
    (fun z => {z with center := t * z.center, size := t * z.size})


/-- Interpolation of configurations. Same payload readings; record
locations nominal apartment interpolation; centers and sizes affine. -/
inductive Mix (t : ℝ) : Config S K α → Config S K α → Config S K α → Prop where
  | refl (x) : Mix t x x x
  | add {x y z x' y' z'} : Mix t x y z → Mix t x' y' z' →
      Mix t (x+x') (y+y') (z+z')
  | record {p q m} {B : Type} (f : α → B) : Scene.Mix t p q m →
      Mix t (Config.record p f) (Config.record q f) (Config.record m f)
  | mask {b f c s c' s'} :
      Mix t (Config.mask b f c s) (Config.mask b f c' s')
        (Config.mask b f ((1-t)*c+t*c') ((1-t)*s+t*s'))

end Config

end OAI.NumberTheory.RankCircuits
