module

public import OAI.NumberTheory.Langlands.Meter.Mul
public import OAI.NumberTheory.Langlands.Meter.Read

/-!
# Basic calculus for group-valued meters

Assume `G` is a group with measurable multiplication and inversion.
Using `Read`, we show that the ternary relation `x.HasMul y z` satisfies
the usual cancellation rules. No completeness assumptions needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Meter

open MeasureTheory Filter

variable {α β : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
                          [Lattice β] [BoundedOrder β] [Ranked β]
         {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
         {p : Meter α Ω} {s : Meter α S}
         {G : Type*} [Group G] [MeasurableSpace G]
         {x y z : Meter α G} {f g h : Ω → G}

lemma read_one (p : Meter α Ω) : p.Read (S := G) 1 (fun _ ↦ 1) := p.read_const 1

@[simp] lemma push_one (F : RankHom α β) : (1 : Meter α G).push F = 1 :=
  push_const ..

section Inv
variable [MeasurableInv G]

lemma Read.inv (hf : p.Read x f) : p.Read x⁻¹ (fun t ↦ (f t)⁻¹) := hf.map ..

instance : InvolutiveInv (Meter α G) where
  inv_inv x := x.read_self.inv.inv.eq x.read_self (Eventually.of_forall (fun _ ↦ inv_inv _))

@[simp] lemma const_inv (a : G) :
    (const α a)⁻¹ = const α a⁻¹ := const_map ..

@[simp] lemma inv_one : (1 : Meter α G)⁻¹ = 1 := (const_inv _).trans (by rw [_root_.inv_one]; rfl)

lemma Joint.inv_left (h : x.Joint s) : x⁻¹.Joint s := h.map_left ..

lemma Joint.inv_right (h : s.Joint x) : s.Joint x⁻¹ := h.map_right ..

@[simp] lemma push_inv (x : Meter α G) (F : RankHom α β) : x⁻¹.push F = (x.push F)⁻¹ :=
  push_map ..

end Inv

variable [MeasurableMul₂ G]

lemma Read.mul (hf : p.Read x f) (hg : p.Read y g) :
    p.Read (x * y) (fun t ↦ f t * g t) := (hf.prod hg).map ..

lemma Read.hasMul (hf : p.Read x f) (hg : p.Read y g) (hh : p.Read z h)
    (he : ∀ᵐ t ∂p.measure, f t * g t = h t) : x.HasMul y z :=
  ⟨hf.joint hg, (hf.mul hg).eq hh he⟩

lemma HasMul.ae [MeasurableEq G] (hm : x.HasMul y z)
    (hf : p.Read x f) (hg : p.Read y g) (hh : p.Read z h) :
    ∀ᵐ t ∂p.measure, f t * g t = h t := ((hf.mul hg).eq_iff hh).mp hm.eq

lemma HasMul.read (hm : x.HasMul y z) (hf : p.Read x f) (hg : p.Read y g) :
    p.Read z (fun t ↦ f t * g t) := hm.eq ▸ hf.mul hg

lemma Joint.push_mul (h : x.Joint y) (F : RankHom α β) :
    (x * y).push F = x.push F * y.push F :=
  ((h.left.mul h.right).push F).eq ((h.left.push F).mul (h.right.push F)) .rfl

lemma HasMul.push (hm : x.HasMul y z) (F : RankHom α β) :
    (x.push F).HasMul (y.push F) (z.push F) :=
  ⟨hm.joint.push F, by rw [← hm.eq, hm.joint.push_mul]⟩

lemma HasMul.unique {w} (h : x.HasMul y z) (h' : x.HasMul y w) : z = w := h.eq.symm.trans h'.eq

lemma HasMul.left (h : x.HasMul y z) : x.Joint z :=
  h.joint.left.joint (h.read h.joint.left h.joint.right)

lemma HasMul.right (h : x.HasMul y z) : y.Joint z :=
  h.joint.right.joint (h.read h.joint.left h.joint.right)

lemma hasMul_one (x : Meter α G) : x.HasMul 1 x :=
  x.read_self.hasMul x.read_one x.read_self (Eventually.of_forall (fun _ ↦ mul_one _))

lemma one_hasMul (x : Meter α G) : (1 : Meter α G).HasMul x x :=
  x.read_one.hasMul x.read_self x.read_self (Eventually.of_forall (fun _ ↦ one_mul _))

instance : MulOneClass (Meter α G) where
  mul_one x := x.hasMul_one.eq
  one_mul x := x.one_hasMul.eq

lemma const_hasMul (a b : G) : (const α a).HasMul (const α b) (const α (a * b)) := by
  let p := const α a
  exact (p.read_const a).hasMul (p.read_const b) (p.read_const (a * b))
    (Eventually.of_forall (fun _ ↦ rfl))

@[simp] lemma const_mul (a b : G) : const α a * const α b = const α (a * b) :=
  (const_hasMul a b).eq

lemma mul_const_eq_map (x : Meter α G) (a : G) :
    x * const α a = x.map (· * a) (measurable_id.mul_const _) :=
  (x.read_self.mul (x.read_const a)).eq (x.read_map ..) .rfl

lemma const_mul_eq_map (a : G) (x : Meter α G) :
    const α a * x = x.map (a * ·) (measurable_id.const_mul _) :=
  ((x.read_const a).mul x.read_self).eq (x.read_map ..) .rfl

variable [MeasurableInv G]

lemma hasMul_inv (x : Meter α G) : x.HasMul x⁻¹ 1 :=
  x.read_self.hasMul x.read_self.inv x.read_one (Eventually.of_forall (fun _ ↦ mul_inv_cancel _))

lemma inv_hasMul (x : Meter α G) : x⁻¹.HasMul x 1 :=
  x.read_self.inv.hasMul x.read_self x.read_one (Eventually.of_forall (fun _ ↦ inv_mul_cancel _))

@[simp] lemma mul_inv (x : Meter α G) : x * x⁻¹ = 1 := x.hasMul_inv.eq

@[simp] lemma inv_mul (x : Meter α G) : x⁻¹ * x = 1 := x.inv_hasMul.eq

namespace HasMul
variable (hm : x.HasMul y z)
include hm

lemma inv_left : x⁻¹.HasMul z y :=
  hm.joint.left.inv.hasMul (hm.read hm.joint.left hm.joint.right) hm.joint.right
    (Eventually.of_forall (fun _ ↦ inv_mul_cancel_left ..))

lemma inv_right : z.HasMul y⁻¹ x :=
  (hm.read hm.joint.left hm.joint.right).hasMul hm.joint.right.inv hm.joint.left
    (Eventually.of_forall (fun _ ↦ mul_inv_cancel_right ..))

lemma inv : y⁻¹.HasMul x⁻¹ z⁻¹ :=
  hm.joint.right.inv.hasMul hm.joint.left.inv (hm.read hm.joint.left hm.joint.right).inv
    (Eventually.of_forall (fun _ ↦ (mul_inv_rev ..).symm))

lemma cancel_left {w} (h : x.HasMul w z) : y = w := hm.inv_left.unique h.inv_left

lemma cancel_right {w} (h : w.HasMul y z) : x = w := hm.inv_right.unique h.inv_right

end HasMul
end OAI.NumberTheory.Langlands.Meter
