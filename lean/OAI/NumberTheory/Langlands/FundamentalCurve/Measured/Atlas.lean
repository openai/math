module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Patch
public import Mathlib.Algebra.Category.CommAlgCat.Basic

import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Tactic.Ring

/-!
# Rational functions on the patch

An atlas assigns to each tile a ring operating through point evaluations.
Sections are locally fractions from the base ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured
open CategoryTheory

variable {k : Type} [Field k] {R : CommAlgCat.{0} k}

/-- A patch and its atlas of locally rational sections. Explicit evaluations
and their fields can be useful for price measurement. -/
structure Atlas (R : CommAlgCat.{0} k) (P : Patch R) where
  F : P.Tile → CommAlgCat.{0} k
  inc (s) : R ⟶ F s
  res {s t} : t ≤ s → (F s ⟶ F t)
  id (s) : res (s := s) le_rfl = 𝟙 _
  comp {s t u} (h : t ≤ s) (g : u ≤ t) : res h ≫ res g = res (g.trans h)
  natural {s t} (h : t ≤ s) : inc s ≫ res h = inc t
  K : P.X → Type
  [field : ∀ x, Field (K x)]
  [alg : ∀ x, Algebra k (K x)]
  atPt {s} (x : P.X) : x ∈ s → (F s →ₐ[k] K x)
  at_inc {s} (x) (hx : x ∈ s) (a) : atPt x hx (inc s a) = 0 ↔ x ∉ P.D a
  at_res {s t} (h : t ≤ s) (x) (hx : x ∈ t) (a) :
    atPt x hx (res h a) = atPt x (h hx) a
  ext {s} {a b : F s} : (∀ x hx, atPt x hx a = atPt x hx b) → a = b
  unit {s} (a : F s) : (∀ x hx, atPt x hx a ≠ 0) → IsUnit a
  ratio {s} (a : F s) : ∀ x ∈ s, ∃ (t : P.Tile) (h : t ≤ s), x ∈ t ∧
    ∃ b c : R, t ≤ P.D b ∧ inc t b * res h a = inc t c
  glue {s l r} (d : Split s l r) (a : F l) (b : F r) :
    ∃ c : F s, res d.left c = a ∧ res d.right c = b

attribute [instance] Atlas.field Atlas.alg

namespace Atlas
variable {P : Patch R} (A : Atlas R P) {s t u : P.Tile}

lemma res_inc (h : t ≤ s) (a) : A.res h (A.inc s a) = A.inc t a :=
  ConcreteCategory.congr_hom (A.natural h) a

lemma res_res (h : t ≤ s) (g : u ≤ t) (a) : A.res g (A.res h a) = A.res (g.trans h) a :=
  ConcreteCategory.congr_hom (A.comp h g) a

lemma unit_iff (a : A.F s) : IsUnit a ↔ ∀ x hx, A.atPt x hx a ≠ 0 :=
  ⟨fun h _ _ => (h.map _).ne_zero, A.unit a⟩

lemma inc_unit (a) : IsUnit (A.inc s a) ↔ s ≤ P.D a := by
  simp only [A.unit_iff, ne_eq, at_inc, not_not]
  rfl

lemma inc_zero (a) : A.inc s a = 0 ↔ s ≤ (P.D a)ᶜ := by
  refine ⟨fun h x hx => (A.at_inc x hx a).mp ?_, fun h => A.ext ?_⟩
  · rw [h,map_zero]
  · intro x hx
    rw [map_zero,A.at_inc]
    exact h hx

instance : Subsingleton (A.F ⊥) := ⟨fun _ _ => A.ext (fun _ hx => hx.elim)⟩

lemma res_ext (d : Split s t u) {a b : A.F s} (hl : A.res d.left a = A.res d.left b)
    (hr : A.res d.right a = A.res d.right b) : a = b :=
  A.ext fun x hx => by
    have hm : x ∈ t ⊔ u := by rw [d.sup]; exact hx
    rcases hm with h | h
    · rw [← A.at_res d.left x h, hl, A.at_res]
    · rw [← A.at_res d.right x h, hr, A.at_res]

lemma bijective (d : Split s t u) : Function.Bijective
    ((A.res d.left).hom.prod (A.res d.right).hom) := by
  constructor
  · intro _ _ h
    exact A.res_ext d (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rintro ⟨a,b⟩
    obtain ⟨c,ha,hb⟩ := A.glue d a b
    exact ⟨c,Prod.ext ha hb⟩

lemma smaller_zero {a : A.F s} {x} {hx : x ∈ s} (ha : A.atPt x hx a = 0) :
    ∃ (t : P.Tile) (h : t ≤ s), x ∈ t ∧ A.res h a = 0 := by
  obtain ⟨u,h,xu,b,c,hb,he⟩ := A.ratio a x hx
  let t := u ⊓ (P.D c)ᶜ
  have g : t ≤ u := inf_le_left
  refine ⟨t,g.trans h, ⟨xu,(A.at_inc x xu c).mp ?_⟩, ?_⟩
  · rw [← he,map_mul,at_res,ha,mul_zero]
  · have he' := congrArg (A.res g).hom he
    rw [map_mul] at he'
    change A.res g _ * A.res g _ = A.res g _ at he'
    rw [res_inc,res_inc,res_res,(A.inc_zero c).mpr inf_le_right] at he'
    exact ((A.inc_unit _).mpr (g.trans hb)).mul_right_eq_zero.mp he'

lemma smaller_unit {a : A.F s} {x} {hx : x ∈ s} (ha : A.atPt x hx a ≠ 0) :
    ∃ (t : P.Tile) (h : t ≤ s), x ∈ t ∧ IsUnit (A.res h a) := by
  obtain ⟨u,h,xu,b,c,hb,he⟩ := A.ratio a x hx
  let t := u ⊓ P.D c
  have g : t ≤ u := inf_le_left
  refine ⟨t,g.trans h, ⟨xu,?_⟩, ?_⟩
  · change x ∈ P.D c
    rw [← not_not (a := x ∈ P.D c), ← A.at_inc x xu, ← he,map_mul,at_res]
    exact mul_ne_zero (mt (A.at_inc x xu b).mp (not_not.mpr (hb xu))) ha
  · apply A.unit
    intro y hy h0
    apply (A.at_inc y (g hy) c).mp _ hy.2
    rw [at_res] at h0
    rw [← he, map_mul, at_res, h0, mul_zero]

lemma clear (z : Finset (A.F s)) (x : P.X) (hx : x ∈ s) :
    ∃ (t : P.Tile) (h : t ≤ s), x ∈ t ∧
      ∃ b : R, t ≤ P.D b ∧ ∀ a ∈ z, ∃ c : R, A.inc t b * A.res h a = A.inc t c := by
  classical
  induction z using Finset.induction_on with
  | empty => exact ⟨s,le_rfl,hx,1, by simp⟩
  | insert a z _ ih =>
    obtain ⟨u,h,xu,b,hb,hz⟩ := ih
    obtain ⟨v,g,xv,d,c,hd,ha⟩ := A.ratio a x hx
    have tu : u ⊓ v ≤ u := inf_le_left
    have tv : u ⊓ v ≤ v := inf_le_right
    refine ⟨u ⊓ v,tu.trans h,⟨xu,xv⟩, b*d, ?_, ?_⟩
    · rw [P.D_mul]
      exact inf_le_inf hb hd
    · rw [Finset.forall_mem_insert]
      constructor
      · refine ⟨b*c, ?_⟩
        rw [map_mul,map_mul,mul_assoc,← A.res_res g tv,
          ← A.res_inc tv d, ← map_mul, ha, A.res_inc]
      · intro a az
        obtain ⟨c,he⟩ := hz a az
        refine ⟨d*c, ?_⟩
        rw [mul_comm b, map_mul,map_mul,mul_assoc,← A.res_res h tu,
          ← A.res_inc tu b, ← map_mul, he, A.res_inc]

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
end
end

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

open CategoryTheory

variable {k : Type} [Field k] {R : CommAlgCat.{0} k} {P : Patch R}

structure Fields (R : CommAlgCat.{0} k) (P : Patch R) where
  K : P.X → Type
  [field : ∀ x, Field (K x)]
  [alg : ∀ x, Algebra k (K x)]
  ev (x) : R →ₐ[k] K x
  zero (x a) : ev x a = 0 ↔ x ∉ P.D a

attribute [local instance] Fields.field Fields.alg

namespace Fields
variable (e : Fields R P) {s t u : P.Tile}

abbrev All (s : P.Tile) := ∀ x : s, e.K x

def incAll (s) : R →ₐ[k] e.All s := AlgHom.pi fun _ => e.ev _

def Good (a : e.All s) : Prop :=
  ∀ x ∈ s, ∃ t : P.Tile, x ∈ t ∧ ∃ b c : R,
    ∀ y : s, y.val ∈ t → e.ev y b ≠ 0 ∧ e.ev y b * a y = e.ev y c

lemma good_inc (s a) : e.Good (e.incAll s a) :=
  fun _ hx => ⟨s,hx,1,a, fun y _ => by rw [map_one,one_mul]; exact ⟨one_ne_zero,rfl⟩⟩

def sub (s) : Subalgebra k (e.All s) where
  carrier := {a | e.Good a}
  algebraMap_mem' r := by
    rw [← (e.incAll s).commutes r]; exact e.good_inc _ _
  add_mem' ha ha' := by
    intro x hx
    obtain ⟨t,xt,b,c,h⟩ := ha x hx
    obtain ⟨t',xt',b',c',h'⟩ := ha' x hx
    refine ⟨t ⊓ t',⟨xt,xt'⟩,b*b',b'*c + b*c',fun y hy => ?_⟩
    rw [map_mul]
    refine ⟨mul_ne_zero (h y hy.1).1 (h' y hy.2).1, ?_⟩
    rw [Pi.add_apply,map_add,map_mul,map_mul,← (h y hy.1).2,← (h' y hy.2).2]
    ring
  mul_mem' ha ha' := by
    intro x hx
    obtain ⟨t,xt,b,c,h⟩ := ha x hx
    obtain ⟨t',xt',b',c',h'⟩ := ha' x hx
    refine ⟨t ⊓ t',⟨xt,xt'⟩,b*b',c*c',fun y hy => ?_⟩
    rw [map_mul]
    refine ⟨mul_ne_zero (h y hy.1).1 (h' y hy.2).1, ?_⟩
    rw [Pi.mul_apply,map_mul,← (h y hy.1).2,← (h' y hy.2).2]
    ring

abbrev ring (s) := CommAlgCat.of k (e.sub s)

def inc (s) : R ⟶ e.ring s :=
  CommAlgCat.ofHom ((e.incAll s).codRestrict _ (e.good_inc s))

def atPt (x : P.X) (hx : x ∈ s) : e.ring s →ₐ[k] e.K x :=
  (Pi.evalAlgHom k (fun y : s => e.K y) ⟨x,hx⟩).comp (e.sub s).val

def res (h : t ≤ s) : e.ring s ⟶ e.ring t :=
  CommAlgCat.ofHom ((AlgHom.pi (fun x : t => e.atPt x (h x.2))).codRestrict (e.sub t) <| by
    intro a x hx
    obtain ⟨u,xu,b,c,g⟩ := a.2 x (h hx)
    exact ⟨u,xu,b,c,fun y hy => g ⟨y.1,h y.2⟩ hy⟩)

lemma ext {a b : e.ring s} (h : ∀ x hx, e.atPt x hx a = e.atPt x hx b) : a = b :=
  Subtype.ext (funext fun x => h x x.property)

lemma unit (a : e.ring s) (h : ∀ x hx, e.atPt x hx a ≠ 0) : IsUnit a := by
  let i : e.All s := fun x => (e.atPt x x.property a)⁻¹
  have hi : i ∈ e.sub s := by
    intro x hx
    obtain ⟨t,xt,b,c,e⟩ := a.2 x hx
    refine ⟨t,xt,c,b,fun y hy => ?_⟩
    rw [← (e y hy).2]
    exact ⟨mul_ne_zero (e y hy).1 (h y y.2), mul_inv_cancel_right₀ (h y y.2) _⟩
  exact isUnit_iff_exists_inv.mpr ⟨⟨i,hi⟩, e.ext fun x hx => mul_inv_cancel₀ (h x hx)⟩

lemma glue (d : Split s t u) (a : e.ring t) (b : e.ring u) :
    ∃ c, e.res d.left c = a ∧ e.res d.right c = b := by
  classical
  have h (x) (hx : x ∈ s) : x ∈ t ∨ x ∈ u := show x ∈ t ⊔ u from by rwa [d.sup]
  let v : e.All s := fun x =>
    if xt : x.val ∈ t then e.atPt x xt a else e.atPt x ((h x x.2).resolve_left xt) b
  have l (x : s) (xt : x.val ∈ t) : v x = e.atPt x xt a := dite_eq_left xt
  have r (x : s) (xu : x.val ∈ u) : v x = e.atPt x xu b := by
    have hd := Set.disjoint_left.mp (TopologicalSpace.Clopens.coe_disjoint.mpr d.disjoint.symm)
    exact dite_eq_right (hd xu)
  have hv : v ∈ e.sub s := by
    intro x hx
    rcases h x hx with xt | xu
    · obtain ⟨w,xw,p,q,g⟩ := a.2 x xt
      exact ⟨t ⊓ w, ⟨xt,xw⟩, p,q, fun y hy => (l y hy.1).symm ▸ g ⟨y,hy.1⟩ hy.2⟩
    · obtain ⟨w,xw,p,q,g⟩ := b.2 x xu
      exact ⟨u ⊓ w, ⟨xu,xw⟩, p,q, fun y hy => (r y hy.1).symm ▸ g ⟨y,hy.1⟩ hy.2⟩
  exact ⟨⟨v,hv⟩, e.ext (fun x xt => l ⟨x,d.left xt⟩ xt),
    e.ext (fun x xu => r ⟨x,d.right xu⟩ xu)⟩

def atlas : Atlas R P where
  F := e.ring
  inc := e.inc
  res := e.res
  id _ := rfl
  comp _ _ := rfl
  natural _ := rfl
  K := e.K
  atPt := e.atPt
  at_inc _ _ _ := e.zero ..
  at_res _ _ _ _ := rfl
  ext := e.ext
  unit := e.unit
  ratio {s} a x hx := by
    obtain ⟨t,xt,b,c,g⟩ := a.2 x hx
    refine ⟨s ⊓ t,inf_le_left,⟨hx,xt⟩,b,c,fun y hy => ?_, e.ext fun y hy => ?_⟩
    · exact not_not.mp (mt (e.zero ..).mpr (g ⟨y,hy.1⟩ hy.2).1)
    · exact (g ⟨y,hy.1⟩ hy.2).2
  glue := e.glue

end Fields

public lemma exists_atlas (R : CommAlgCat.{0} k) (P : Patch R) : Nonempty (Atlas R P) :=
  ⟨Fields.atlas {
    K x := (P.ideal x).ResidueField
    ev x := IsScalarTower.toAlgHom k R _
    zero := by simp [Patch.mem_D] }⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
