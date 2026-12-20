module

public import OAI.NumberTheory.ShaAV.Projectivize.Regular
import Mathlib.Algebra.Field.IsField
import Mathlib.Order.Filter.Germ.Basic

set_option backward.isDefEq.respectTransparency false

/-!
# Function field

The function field and its specialization relation. Constructed using germs.
-/

noncomputable section

namespace SAV.Projectivize.Chart

open Filter Topology MvPolynomial

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] (B : Chart G)

def ratSubring : Subring (Germ B.generic ℂ) where
  carrier := {u | ∃ f : G → ℂ, ↑f = u ∧ ∀ᶠ x in B.generic, B.Reg x f}
  zero_mem' := ⟨0, rfl, .of_forall fun _ => .zero⟩
  one_mem' := ⟨1, rfl, .of_forall fun _ => .one⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f+g, rfl, (hf.and hg).mono fun _ h => h.1.add h.2⟩
  neg_mem' := by
    rintro _ ⟨f, rfl, hf⟩
    exact ⟨-f, rfl, hf.mono fun _ h => h.neg⟩
  mul_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f*g, rfl, (hf.and hg).mono fun _ h => h.1.mul h.2⟩

lemma ratField : IsField B.ratSubring where
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    rintro ⟨_, f, rfl, hf⟩ hn
    obtain ⟨x, hx, hx'⟩ : ∃ x, B.Reg x f ∧ f x ≠ 0 := by
      by_contra! h
      exact hn (Subtype.ext (Germ.coe_eq.mpr (hf.mono h)))
    refine ⟨⟨_, (fun y => (f y)⁻¹), rfl, B.gen (hx.inv hx').eventually⟩, ?_⟩
    exact Subtype.ext (Germ.coe_eq.mpr
      ((B.gen (hx.eventually_ne hx')).mono fun _ h => mul_inv_cancel₀ h))

public section

/-- Function field. -/
def K : Type := B.ratSubring

@[no_expose] instance : Field B.K := B.ratField.toField

@[no_expose] instance : Algebra ℂ B.K :=
  let φ : ℂ →+* B.K :=
    { toFun := fun a => ⟨_, (fun _ => a), rfl, .of_forall fun _ => .const a⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  φ.toAlgebra

/-- Specialization at a point. -/
def Sp (x : G) (u : B.K) (a : ℂ) : Prop :=
  ∃ f : G → ℂ, ↑f = u.1 ∧ B.Reg x f ∧ f x = a

namespace Sp

variable {B} {x : G} {u v : B.K} {a b : ℂ}

lemma const (a : ℂ) : B.Sp x (algebraMap ℂ B.K a) a := ⟨_, rfl, .const a, rfl⟩

lemma zero : B.Sp x 0 0 := const 0

lemma one : B.Sp x 1 1 := const 1

lemma add (hu : B.Sp x u a) (hv : B.Sp x v b) : B.Sp x (u + v) (a + b) := by
  obtain ⟨f, ef, hf, rfl⟩ := hu
  obtain ⟨g, eg, hg, rfl⟩ := hv
  exact ⟨f+g, congrArg₂ (· + ·) ef eg, hf.add hg, rfl⟩

lemma neg (hu : B.Sp x u a) : B.Sp x (-u) (-a) := by
  obtain ⟨f, ef, hf, rfl⟩ := hu
  exact ⟨-f, congrArg Neg.neg ef, hf.neg, rfl⟩

lemma sub (hu : B.Sp x u a) (hv : B.Sp x v b) : B.Sp x (u - v) (a - b) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

lemma mul (hu : B.Sp x u a) (hv : B.Sp x v b) : B.Sp x (u * v) (a * b) := by
  obtain ⟨f, ef, hf, rfl⟩ := hu
  obtain ⟨g, eg, hg, rfl⟩ := hv
  exact ⟨f*g, congrArg₂ (· * ·) ef eg, hf.mul hg, rfl⟩

lemma unique (ha : B.Sp x u a) (hb : B.Sp x u b) : a = b := by
  obtain ⟨f, ef, hf, rfl⟩ := ha
  obtain ⟨g, eg, hg, rfl⟩ := hb
  exact hf.eq hg (Germ.coe_eq.mp (ef.trans eg.symm))

lemma ne (hu : B.Sp x u a) (ha : a ≠ 0) : u ≠ 0 := by
  rintro rfl
  exact ha (hu.unique .zero)

lemma inv (hu : B.Sp x u a) (ha : a ≠ 0) : B.Sp x u⁻¹ a⁻¹ := by
  obtain ⟨f, ef, hf, rfl⟩ := hu
  have hv := hf.inv ha
  let v : B.K := ⟨_, _, rfl, B.gen hv.eventually⟩
  have h : u * v = 1 := by
    apply Subtype.ext
    change u.1 * v.1 = 1
    rw [← ef]
    exact Germ.coe_eq.mpr ((B.gen (hf.eventually_ne ha)).mono fun _ hn => mul_inv_cancel₀ hn)
  rw [inv_eq_of_mul_eq_one_right h]
  exact ⟨_, rfl, hv, rfl⟩

lemma local_reg (hu : B.Sp x u a) :
    ∃ f, B.Reg x f ∧ ∀ᶠ y in 𝓝 x, B.Sp y u (f y) := by
  obtain ⟨f, ef, hf, -⟩ := hu
  exact ⟨f, hf, hf.eventually.mono fun _ h => ⟨f, ef, h, rfl⟩⟩

end Sp

lemma generic_sp (u : B.K) : ∀ᶠ x in B.generic, ∃ a, B.Sp x u a := by
  obtain ⟨f, ef, hf⟩ := u.2
  exact hf.mono fun _ h => ⟨_, f, ef, h, rfl⟩

lemma sp_ext {u v : B.K} (h : ∀ᶠ x in B.generic, ∃ a, B.Sp x u a ∧ B.Sp x v a) : u = v := by
  obtain ⟨f, ef, hf⟩ := u.2
  obtain ⟨g, eg, hg⟩ := v.2
  apply Subtype.ext
  rw [← ef, ← eg]
  apply Germ.coe_eq.mpr
  filter_upwards [hf, hg, h] with x hf hg h
  obtain ⟨a, ha, hb⟩ := h
  exact (ha.unique ⟨f, ef, hf, rfl⟩).symm.trans (hb.unique ⟨g, eg, hg, rfl⟩)

open Classical in
/-- The germ (junk value if not regular anywhere). -/
def germ (f : G → ℂ) : B.K :=
  if h : ∀ᶠ x in B.generic, B.Reg x f then ⟨_, f, rfl, h⟩ else 0

lemma Reg.sp {B : Chart G} {x : G} {f : G → ℂ} (hf : B.Reg x f) :
    B.Sp x (B.germ f) (f x) := by
  rw [germ, dif_pos (B.gen hf.eventually)]
  exact ⟨f, rfl, hf, rfl⟩

lemma exists_translate (a : G) (u : B.K) :
    ∃ v, ∀ x z, B.Sp (x + a) u z → B.Sp x v z := by
  obtain ⟨f, ef, hf⟩ := u.2
  refine ⟨⟨_, fun x => f (x+a), rfl,
    ((B.tendsto_translate a).eventually hf).mono fun _ h => h.translate a⟩, ?_⟩
  rintro x _ ⟨g, eg, hg, rfl⟩
  refine ⟨_, ?_, hg.translate a, rfl⟩
  exact Germ.coe_eq.mpr ((B.tendsto_translate a).eventually
    (Germ.coe_eq.mp (eg.trans ef.symm)))

end

end SAV.Projectivize.Chart
