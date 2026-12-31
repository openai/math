module

public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Sections of the left coset space

Cocycles used to read off blocks in induced representations.
-/

@[expose] public section

namespace OAI.RepresentationTheory.Langlands

variable {G H : Type*} [Group G] [Group H]

lemma coset_eq_iff (f : H →* G) {a b : G} :
    (a : G ⧸ f.range) = b ↔ ∃ h : H, a * f h = b := by
  rw [QuotientGroup.eq, MonoidHom.mem_range]
  exact exists_congr fun _ => eq_inv_mul_iff_mul_eq

@[simp]
lemma coset_mul_apply (f : H →* G) (g : G) (h : H) :
    ((g * f h : G) : G ⧸ f.range) = g :=
  QuotientGroup.mk_mul_of_mem g ⟨h, rfl⟩

/-- Representatives for left cosets of the image of a homomorphism. -/
structure CosetSection (f : H →* G) where
  toFun : G ⧸ f.range → G
  property (x) : (toFun x : G ⧸ f.range) = x

noncomputable section

namespace CosetSection

variable {f : H →* G}

instance : CoeFun (CosetSection f) fun _ => G ⧸ f.range → G := ⟨toFun⟩

@[simp]
lemma mk_apply (s : CosetSection f) (x : G ⧸ f.range) : (s x : G ⧸ f.range) = x :=
  s.property x

instance : Inhabited (CosetSection f) := ⟨⟨Quotient.out, Quotient.out_eq⟩⟩

variable (s : CosetSection f)

lemma exists_tail (g : G) : ∃ h, s (g : G ⧸ f.range) * f h = g :=
  (coset_eq_iff f).mp (s.mk_apply _)

/-- Second coordinate of an element in the chosen trivialization. -/
def tail (g : G) : H := (s.exists_tail g).choose

@[simp]
lemma mul_tail (g : G) : s (g : G ⧸ f.range) * f (s.tail g) = g :=
  (s.exists_tail g).choose_spec

/-- The element attached to the action from coset `x` to coset `g • x`.
A cocycle if `f` is injective. -/
def cocycle (g : G) (x : G ⧸ f.range) : H := s.tail (g * s x)

lemma mk_mul_apply (g : G) (x : G ⧸ f.range) :
    ((g * s x : G) : G ⧸ f.range) = g • x := by
  simpa only [mk_apply, smul_eq_mul] using
    (MulAction.Quotient.smul_mk f.range g (s x)).symm

lemma mul_cocycle (g : G) (x : G ⧸ f.range) :
    s (g • x) * f (s.cocycle g x) = g * s x := by
  simpa only [cocycle, mk_mul_apply] using s.mul_tail (g * s x)

variable (hf : Function.Injective f)
include hf

lemma tail_eq {g : G} {h : H} {x : G ⧸ f.range} (e : s x * f h = g) : s.tail g = h := by
  subst g
  apply hf
  apply mul_left_cancel (a := s x)
  simpa using s.mul_tail (s x * f h)

lemma tail_apply (x : G ⧸ f.range) : s.tail (s x) = 1 :=
  s.tail_eq hf (x := x) (by rw [map_one, mul_one])

lemma tail_mul_apply (g : G) (h : H) : s.tail (g * f h) = s.tail g * h :=
  s.tail_eq hf (x := (g : G ⧸ f.range)) (by rw [map_mul, ← mul_assoc, mul_tail])

lemma cocycle_one (x : G ⧸ f.range) : s.cocycle 1 x = 1 := by
  simpa [cocycle] using s.tail_apply hf x

lemma cocycle_mul (g h : G) (x : G ⧸ f.range) :
    s.cocycle (g * h) x = s.cocycle g (h • x) * s.cocycle h x := by
  apply s.tail_eq hf (x := g • (h • x))
  rw [map_mul, ← mul_assoc, mul_cocycle, mul_assoc, mul_cocycle, mul_assoc]

lemma cocycle_inv_smul (g : G) (x : G ⧸ f.range) :
    s.cocycle g⁻¹ (g • x) = (s.cocycle g x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← cocycle_mul _ hf, inv_mul_cancel, cocycle_one _ hf]

omit hf in
lemma mul_change (t : CosetSection f) (x : G ⧸ f.range) : s x * f (s.tail (t x)) = t x := by
  simpa using s.mul_tail (t x)

/-- Change of frames. -/
lemma cocycle_change (t : CosetSection f) (g : G) (x : G ⧸ f.range) :
    s.cocycle g x * s.tail (t x) = s.tail (t (g • x)) * t.cocycle g x := by
  apply hf
  apply mul_left_cancel (a := s (g • x))
  rw [map_mul, map_mul, ← mul_assoc, mul_cocycle, mul_assoc, mul_change,
    ← mul_assoc (s (g • x)), mul_change, mul_cocycle]

omit hf in
lemma exists_apply_eq (g : G) : ∃ s : CosetSection f, s (g : G ⧸ f.range) = g := by
  classical
  let s : CosetSection f := default
  refine ⟨⟨fun x => if x = (g : G ⧸ f.range) then g else s x, ?_⟩, ?_⟩
  · intro x
    split
    · exact Eq.symm ‹_›
    · exact s.mk_apply x
  · exact ite_eq_left rfl

end CosetSection

end

end OAI.RepresentationTheory.Langlands
