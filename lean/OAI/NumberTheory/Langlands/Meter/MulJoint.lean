module

public import OAI.NumberTheory.Langlands.Meter.MulBasic
public import OAI.NumberTheory.Langlands.Meter.Split
public import OAI.NumberTheory.Langlands.Meter.Joint

/-!
# Partial associativity for meters

Elementary triangle identities with gauges.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Meter

open Filter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {S : Type*} [MeasurableSpace S]
  {G : Type*} [Group G] [MeasurableSpace G]
  {x y z : Meter α G} {s : Meter α S}

section Inv
variable [MeasurableInv G]

theorem Commute.inv_left (hx : x.Commute s) : x⁻¹.Commute s :=
  hx.map_left _ measurable_inv

theorem Commute.inv_right (hx : s.Commute x) : s.Commute x⁻¹ :=
  hx.map_right _ measurable_inv

end Inv

variable [MeasurableMul₂ G]

theorem Commute.mul_left (hx : x.Commute s) (hy : y.Commute s) (h : x.Joint y) :
    (x * y).Commute s :=
  (hx.prod_left hy h).map_left _ measurable_mul

theorem Commute.mul_right (hx : s.Commute x) (hy : s.Commute y) (h : x.Joint y) :
    s.Commute (x * y) :=
  (hx.prod_right hy h).map_right _ measurable_mul

theorem Commute.hasMul_left (hx : x.Commute s) (hy : y.Commute s) (h : x.HasMul y z) :
    z.Commute s :=
  h.eq ▸ hx.mul_left hy h.joint

theorem Commute.hasMul_right (hx : s.Commute x) (hy : s.Commute y) (h : x.HasMul y z) :
    s.Commute z :=
  h.eq ▸ hx.mul_right hy h.joint

variable [RankCC α] [StandardBorelSpace G]

theorem Commute.mul (h : x.Commute y) : x.HasMul y (x * y) :=
  h.joint.mul

theorem Commute.assoc (hxy : x.Commute y) (hyz : y.Commute z) (hxz : x.Commute z) :
    x * y * z = x * (y * z) := by
  have h := (hxz.prod_left hyz hxy.joint).joint
  have hx := h.left.left hxy.joint
  have hy := h.left.right hxy.joint
  exact ((hx.mul hy).mul h.right).eq (hx.mul (hy.mul h.right))
    (Eventually.of_forall (fun _ ↦ mul_assoc ..))

namespace HasMul
variable (h : x.HasMul y z) {a b c : Meter α G}
include h

theorem prepend (hx : a.Commute x) (hy : a.Commute y) : (a * x).HasMul y (a * z) :=
  ⟨(hy.mul_left h.joint.commute hx.joint).joint, by rw [hx.assoc h.joint.commute hy, h.eq]⟩

theorem append (hx : x.Commute c) (hy : y.Commute c) : x.HasMul (y * c) (z * c) :=
  ⟨(h.joint.commute.mul_right hx hy.joint).joint, by rw [← h.joint.commute.assoc hy hx, h.eq]⟩

variable [MeasurableInv G]

theorem middle (hx : b.Commute x) (hy : b.Commute y) : (x * b⁻¹).HasMul (b * y) z := by
  have hj := (hx.prod_right hy h.joint).joint
  have hx := hj.right.left h.joint
  have hy := hj.right.right h.joint
  refine (hx.mul hj.left.inv).hasMul (hj.left.mul hy) (h.read hx hy)
    (Eventually.of_forall (fun _ ↦ ?_))
  rw [mul_assoc, inv_mul_cancel_left]

theorem gauge
    (ax : a.Commute x) (ay : a.Commute y) (bx : b.Commute x) (by' : b.Commute y)
    (cx : c.Commute x) (cy : c.Commute y)
    (ab : a.Commute b) (ac : a.Commute c) (bc : b.Commute c) :
    (a * x * b⁻¹).HasMul (b * y * c⁻¹) (a * z * c⁻¹) := by
  have bax := ab.symm.mul_right bx ax.joint
  apply ((h.prepend ax ay).middle bax by').append
  · exact ((ac.mul_left cx.symm ax.joint).mul_left bc.inv_left bax.symm.inv_right.joint).inv_right
  · exact (bc.mul_left cy.symm by'.joint).inv_right

end HasMul

variable [MeasurableInv G]

theorem Commute.span (hxy : x.Commute y) (hyz : y.Commute z) (hxz : x.Commute z) :
    (x * y⁻¹).HasMul (y * z⁻¹) (x * z⁻¹) :=
  hxz.inv_right.mul.middle hxy.symm hyz.inv_right

theorem Commute.mul_inv_cancel_left (h : x.Commute y) : x * (x⁻¹ * y) = y := by
  rw [← x.commute_self.inv_right.assoc h.inv_left h, mul_inv, one_mul]

theorem Commute.inv_mul_cancel_left (h : x.Commute y) : x⁻¹ * (x * y) = y :=
  h.mul.inv_left.eq

theorem Commute.mul_inv_cancel_right (h : x.Commute y) : x * y * y⁻¹ = x :=
  h.mul.inv_right.eq

theorem Commute.inv_mul_cancel_right (h : x.Commute y) : x * y⁻¹ * y = x := by
  rw [h.inv_right.assoc y.commute_self.inv_left h, inv_mul, mul_one]

end OAI.NumberTheory.Langlands.Meter

namespace OAI.NumberTheory.Langlands.Meter

open MeasureTheory Filter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  {H : Type*} [Group H] [MeasurableSpace H] [MeasurableMul₂ H]
  {x y z : Meter α G}

theorem HasMul.map (h : x.HasMul y z) (f : G → H) (hf : Measurable f)
    (hm : ∀ a b, f (a * b) = f a * f b) :
    (x.map f hf).HasMul (y.map f hf) (z.map f hf) :=
  (h.joint.left.map f hf).hasMul (h.joint.right.map f hf)
    ((h.read h.joint.left h.joint.right).map f hf)
    (Eventually.of_forall (fun _ ↦ (hm ..).symm))

theorem Joint.map_mul (h : x.Joint y) (f : G → H) (hf : Measurable f)
    (hm : ∀ a b, f (a * b) = f a * f b) :
    (x * y).map f hf = x.map f hf * y.map f hf :=
  (h.mul.map f hf hm).eq.symm

theorem HasMul.of_push {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
    [RankCC α] [StandardBorelSpace G] {f : RankHom α β}
    (h : (x.push f).HasMul (y.push f) (z.push f)) (hf : 0 < f.scale) :
    x.HasMul y z :=
  let hj := ((commute_push_iff hf).mp h.joint.commute).joint
  ⟨hj, push_injective hf ((hj.push_mul f).trans h.eq)⟩

/-- Right translate a label. -/
@[expose] def shift (x : Meter α G) (g : G) : Meter α G :=
  x.map (· * g) (measurable_id.mul_const _)

@[simp] theorem shift_one (x : Meter α G) : x.shift 1 = x :=
  (x.read_map ..).eq x.read_self (Eventually.of_forall (fun _ ↦ mul_one _))

@[simp] theorem push_shift {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
    (x : Meter α G) (g : G) (f : RankHom α β) :
    (x.shift g).push f = (x.push f).shift g :=
  push_map ..

theorem Read.shift {Ω : Type*} [MeasurableSpace Ω] {p : Meter α Ω} {f}
    (h : p.Read x f) (g : G) : p.Read (x.shift g) (fun a ↦ f a * g) :=
  h.map ..

@[simp] theorem shift_shift (x : Meter α G) (g h : G) :
    (x.shift g).shift h = x.shift (g * h) :=
  ((x.read_self.shift g).shift h).eq (x.read_self.shift _)
    (Eventually.of_forall (fun _ ↦ mul_assoc ..))

theorem shift_eq_mul (x : Meter α G) (g : G) : x.shift g = x * const α g :=
  (mul_const_eq_map x g).symm

theorem hasMul_shift (x : Meter α G) (g : G) : x.HasMul (const α g) (x.shift g) :=
  x.read_self.hasMul (x.read_const g) (x.read_self.shift g) (.of_forall (fun _ ↦ rfl))

theorem shift_injective [Nontrivial α] [MeasurableEq G] (x : Meter α G) :
    Function.Injective x.shift := by
  intro g h he
  exact mul_left_cancel (((x.read_self.shift g).eq_iff (x.read_self.shift h)).mp he).exists.choose_spec

theorem Joint.shift_ratio [MeasurableInv G] (h : x.Joint y) (g : G) :
    x.shift g * (y.shift g)⁻¹ = x * y⁻¹ :=
  ((h.left.shift g).mul (h.right.shift g).inv).eq (h.left.mul h.right.inv)
    (Eventually.of_forall (fun _ ↦ by beta_reduce; rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left]))

end OAI.NumberTheory.Langlands.Meter
