module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Push
public import OAI.NumberTheory.RankCircuits.DeskTheory.Clock

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

/-- Configuration with a charge to be deducted. -/
@[ext]
structure Shot (C : Costs S K) (Ω : Type) where
  cfg : Config S K Ω
  q : ℝ

namespace Shot

variable {x y z : Shot C Ω} {s t : ℝ}

instance : Zero (Shot C Ω) := ⟨⟨0,0⟩⟩
instance : Add (Shot C Ω) := ⟨fun x y => ⟨x.cfg+y.cfg,x.q+y.q⟩⟩

@[simp] lemma cfg_zero : (0 : Shot C Ω).cfg = 0 := rfl
@[simp] lemma q_zero : (0 : Shot C Ω).q = 0 := rfl
@[simp] lemma cfg_add : (x+y).cfg = x.cfg + y.cfg := rfl
@[simp] lemma q_add : (x+y).q = x.q + y.q := rfl

instance : AddCommMonoid (Shot C Ω) where
  add_assoc _ _ _ := by ext1 <;> simp [add_assoc]
  zero_add _ := by ext1 <;> simp
  add_zero _ := by ext1 <;> simp
  add_comm _ _ := by ext1 <;> simp [add_comm]
  nsmul := nsmulRec

def pull (f : Ω' → Ω) : Shot C Ω →+ Shot C Ω' where
  toFun x := ⟨Config.pull f x.cfg,x.q⟩
  map_zero' := rfl
  map_add' _ _ := by ext1 <;> simp

def prod (x : Shot C Ω) (y : Shot C Ω') : Shot C (Ω × Ω') :=
  pull Prod.fst x + pull Prod.snd y

def shift (s : ℝ) : Shot C Ω →+ Shot C Ω where
  toFun x := ⟨Config.shift s x.cfg,x.q⟩
  map_zero' := rfl
  map_add' _ _ := by ext1 <;> simp

def scale (s : ℝ) : Shot C Ω →+ Shot C Ω where
  toFun x := ⟨Config.scale s x.cfg,s*x.q⟩
  map_zero' := by ext1 <;> simp
  map_add' _ _ := by ext1 <;> simp [mul_add]

variable {f : Ω' → Ω}

@[simp] lemma cfg_pull : (pull f x).cfg = Config.pull f x.cfg := rfl
@[simp] lemma q_pull : (pull f x).q = x.q := rfl

@[simp] lemma cfg_shift : (shift s x).cfg = Config.shift s x.cfg := rfl
@[simp] lemma q_shift : (shift s x).q = x.q := rfl

@[simp] lemma cfg_scale : (scale s x).cfg = Config.scale s x.cfg := rfl
@[simp] lemma q_scale : (scale s x).q = s * x.q := rfl

@[simp] lemma cfg_prod {y : Shot C Ω'} : (x.prod y).cfg = x.cfg.prod y.cfg := rfl
@[simp] lemma q_prod {y : Shot C Ω'} : (x.prod y).q = x.q + y.q := rfl

@[simp] lemma pull_id : pull id x = x := by ext1 <;> simp
@[simp] lemma shift_zero : shift 0 x = x := by ext1 <;> simp
@[simp] lemma scale_one : scale 1 x = x := by ext1 <;> simp

lemma pull_pull {g : β → Ω'} : pull g (pull f x) = pull (f ∘ g) x := by
  ext1 <;> simp [Config.pull_pull]

lemma pull_shift : pull f (shift s x) = shift s (pull f x) := by
  ext1 <;> simp [Config.pull_shift]

lemma pull_scale : pull f (scale s x) = scale s (pull f x) := by
  ext1 <;> simp [Config.pull_scale]

lemma scale_shift : scale s (shift t x) = shift (s*t) (scale s x) := by
  ext1 <;> simp [Config.scale_shift]

lemma shift_shift : shift t (shift s x) = shift (s+t) x := by
  ext1 <;> simp [Config.shift_shift]

lemma scale_scale (hs : 0 ≤ s) (ht : 0 ≤ t) : scale s (scale t x) = scale (s*t) x := by
  ext1 <;> simp [Config.scale_scale hs ht, mul_assoc]

lemma scale_prod {y : Shot C Ω'} : scale s (x.prod y) = (scale s x).prod (scale s y) := by
  simp [prod,pull_scale]

lemma shift_prod {y : Shot C Ω'} : shift s (x.prod y) = (shift s x).prod (shift s y) := by
  simp [prod,pull_shift]

/-- Lift push to charged configurations. -/
structure Adv (x y z : Shot C Ω) : Prop where
  push : Push x.cfg y.cfg z.cfg
  q : z.q = x.q + y.q

namespace Adv

lemma add (h : Adv x y z) {a b c : Shot C Ω} (h' : Adv a b c) :
    Adv (x+a) (y+b) (z+c) :=
  ⟨h.push.add h'.push, by simp only [q_add, h.q, h'.q]; abel⟩

lemma along (x : Shot C Ω) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Adv (scale s x) (scale t x) (scale (s+t) x) :=
  ⟨Push.along _ hs ht,add_mul ..⟩

lemma stationary (x : Shot C Ω) : Adv x (scale 0 x) x := by
  simpa using along x zero_le_one le_rfl

lemma zero : Adv (0 : Shot C Ω) 0 0 := ⟨Push.zero, (add_zero _).symm⟩

lemma shift (h : Adv x y z) (s t : ℝ) : Adv (shift s x) (shift t y) (shift (s+t) z) :=
  ⟨h.push.shift s t,h.q⟩

lemma shift_left (h : Adv x y z) (s : ℝ) : Adv (Shot.shift s x) y (Shot.shift s z) :=
  ⟨h.push.shift_left _,h.q⟩

lemma pull (h : Adv x y z) (f : Ω' → Ω) : Adv (pull f x) (pull f y) (pull f z) :=
  ⟨h.push.pull _,h.q⟩

lemma prod (h : Adv x y z) {a b c : Shot C Ω'} (h' : Adv a b c) :
    Adv (x.prod a) (y.prod b) (z.prod c) :=
  (h.pull _).add (h'.pull _)

end Adv

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

def bill (x : Shot C Ω) (v : Flavor K) : ℝ :=
  C.cost v x.cfg - x.q

variable (v : Flavor K)

lemma pull_bill (hx : x.cfg.Valid) (e : Ω' ≃ Ω) :
    (pull e x).bill v = x.bill v := by
  simp [bill, C.pull _ hx]

lemma shift_bill (hx : x.cfg.Valid) (s : ℝ) :
    (shift s x).bill v = x.bill v := by
  simp [bill, C.shift _ hx]

lemma scale_bill (hx : x.cfg.Valid) (hs : 0 ≤ s) :
    (scale s x).bill .cold = s * x.bill .cold := by
  simp [bill, C.scale hx hs, mul_sub]

lemma prod_bill (hx : x.cfg.Valid) {y : Shot C Ω'} (hy : y.cfg.Valid) :
    (x.prod y).bill v = x.bill v + y.bill v := by
  simp [bill, C.prod _ hx hy]
  abel

lemma Adv.bill (h : Adv x y z) (hx : x.cfg.Valid) (hy : y.cfg.Valid) :
    z.bill v ≤ x.bill v + y.bill .cold := by
  rw [Shot.bill, Shot.bill, Shot.bill, h.q, sub_add_sub_comm]
  exact sub_le_sub_right (cost_push C v hx hy h.push) _

lemma upper (hx : x.cfg.Valid) :
    x.bill v ≤ x.bill .cold + C.fees.total x.cfg := by
  rw [bill,bill, sub_add_eq_add_sub]
  exact sub_le_sub_right (cost_upper C v hx) _

lemma lower (hx : x.cfg.Valid) :
    x.bill .cold ≤ x.bill v + Fintype.card (Arch K) * C.fees.total x.cfg := by
  rw [bill,bill, sub_add_eq_add_sub]
  exact sub_le_sub_right (cost_lower C v hx) _

end Shot

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
