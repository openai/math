module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Alphabet

/-!
# A block layout for *Arithmetic estimates* §H

We allow main labels `X`, external labels `Y` with chosen layout equivalences.
This lets us always use a bipartite register, including for the one-block
case with no extra labels, while still using whatever concrete register layout
works best for an application.

Here: main-part permutations, and shears in either direction (label
convention). In particular we can apply a permutation or shear on any one
block, with no choice of ordering on the blocks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Equiv

/-- `X`: main, `Y`: external; external has the blocks only,
main also the extra cold labels `C`. -/
structure ArithmeticLayout {ι : Type} (Tag : ι → Type) (X Y C : Type)
    [∀ i, AddCommGroup (Tag i)] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C] where
  unpack : Y ≃+ (∀ i, Tag i)
  main : X ≃+ Y × C

namespace ArithmeticLayout

def solo (A : Type) [AddCommGroup A] : ArithmeticLayout (fun _ : Unit => A) A A Unit where
  unpack := (AddEquiv.piUnique (fun _ : Unit => A)).symm
  main := AddEquiv.prodUnique.symm

def canonical {ι : Type} (Tag : ι → Type) (C : Type) [∀ i, AddCommGroup (Tag i)]
    [AddCommGroup C] : ArithmeticLayout Tag ((∀ i, Tag i) × C) (∀ i, Tag i) C where
  unpack := .refl _
  main := .refl _

variable {ι : Type} {Tag : ι → Type} {X Y C : Type}
    [∀ i, AddCommGroup (Tag i)] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C]
    (e : ArithmeticLayout Tag X Y C)

/-- Reading main labels as block tuple + extra cold. -/
def full : X ≃+ (∀ i, Tag i) × C :=
  e.main.trans (e.unpack.prodCongr (.refl C))

theorem full_apply (x : X) :
    e.full x = (e.unpack (e.main x).1, (e.main x).2) := rfl

/-- Extensionality principle for main labels. -/
theorem extX {a b : X} (h : ∀ i, (e.full a).1 i = (e.full b).1 i)
    (hc : (e.full a).2 = (e.full b).2) : a = b :=
  e.full.injective (Prod.ext (funext h) hc)

/-- Extensionality principle for external labels. -/
theorem extY {a b : Y} (h : ∀ i, e.unpack a i = e.unpack b i) : a = b :=
  e.unpack.injective (funext h)

/-- Extensionality principle for joint labels. -/
theorem extXY {a b : X × Y} (h : ∀ i, (e.full a.1).1 i = (e.full b.1).1 i)
    (hc : (e.full a.1).2 = (e.full b.1).2)
    (he : ∀ i, e.unpack a.2 i = e.unpack b.2 i) : a = b :=
  Prod.ext (e.extX h hc) (e.extY he)

abbrev Lists (Tag : ι → Type) (C : Type) := (∀ i, Perm (Tag i)) × Perm C

local notation "SystemPerm" => Lists Tag C

/-- Act by label permutations on main. -/
def perm : SystemPerm →* Perm X where
  toFun p :=
    e.full.toEquiv.trans (((piCongrRight p.1).prodCongr p.2).trans e.full.toEquiv.symm)
  map_one' := by
    apply Equiv.ext
    intro x
    exact e.full.symm_apply_apply x
  map_mul' p q := by
    apply Equiv.ext
    intro x
    rw [Perm.mul_apply]
    simp only [trans_apply, apply_symm_apply]
    rfl

@[simp] theorem full_perm (p : SystemPerm) (x : X) :
    e.full (e.perm p x) =
      (fun i => p.1 i ((e.full x).1 i), p.2 (e.full x).2) :=
  e.full.apply_symm_apply _

def permAt [DecidableEq ι] (i : ι) : Perm (Tag i) →* Perm X :=
  e.perm.comp ((MonoidHom.inl _ _).comp (MonoidHom.mulSingle (fun j => Perm (Tag j)) i))

theorem permAt_eq [DecidableEq ι] (i : ι) (p : Perm (Tag i)) :
    e.permAt i p = e.perm (Pi.mulSingle i p, 1) := rfl

/-- Patch an intertwining relation on one block. -/
theorem perm_permAt [DecidableEq ι] (p : SystemPerm)
    (i : ι) (a b : Perm (Tag i))
    (h : p.1 i * a = b * p.1 i) :
    e.perm p * e.permAt i a = e.permAt i b * e.perm p := by
  rw [permAt_eq, permAt_eq, ← map_mul, ← map_mul]
  apply congrArg
  apply Prod.ext
  · funext j
    simp only [Prod.fst_mul, Pi.mul_apply]
    by_cases hji : j = i
    · subst j
      simpa only [Pi.mulSingle_eq_same] using h
    simp only [Pi.mulSingle_eq_of_ne hji, one_mul, mul_one]
  · simp only [Prod.snd_mul, one_mul, mul_one]

/-- Additivity criterion on main label permutations. -/
theorem perm_add (p : SystemPerm)
    (hp : ∀ i a b, p.1 i (a+b) = p.1 i a + p.1 i b)
    (hc : ∀ a b, p.2 (a+b) = p.2 a + p.2 b) (x y : X) :
    e.perm p (x+y) = e.perm p x + e.perm p y := by
  apply e.extX
  · simp only [full_perm, map_add, Prod.fst_add, Pi.add_apply, hp, implies_true]
  · simp only [full_perm, map_add, Prod.snd_add, hc]

abbrev Cross (Tag : ι → Type) := ∀ i, Tag i → Tag i

/-- Label shear. If `hot = false`, subtracts a function of main labels
from external labels, else the other way around. Cold parts untouched. -/
def shear : Bool → Cross Tag → Perm (X × Y)
  | false, f => PeriodBounds.shear (fun x =>
      e.unpack.symm (fun i => f i ((e.full x).1 i)))
  | true, f =>
      (prodComm X Y).trans <|
        (PeriodBounds.shear (fun y =>
          e.full.symm (fun i => f i (e.unpack y i), 0))).trans (prodComm Y X)

theorem shear_false (f : Cross Tag) (z : X × Y) :
    e.shear false f z =
      (z.1, z.2 - e.unpack.symm (fun i => f i ((e.full z.1).1 i))) := rfl

theorem shear_true (f : Cross Tag) (z : X × Y) :
    e.shear true f z =
      (z.1 - e.full.symm (fun i => f i (e.unpack z.2 i), 0), z.2) := rfl

@[simp] theorem block_shear (hot : Bool) (f : Cross Tag) (z : X × Y) (i : ι) :
    (e.full (e.shear hot f z).1).1 i =
      if hot then (e.full z.1).1 i - f i (e.unpack z.2 i) else (e.full z.1).1 i := by
  cases hot
  · rfl
  simp only [shear_true, map_sub, AddEquiv.apply_symm_apply, Prod.fst_sub, Pi.sub_apply,
    ↓reduceIte]

@[simp] theorem extra_shear (hot : Bool) (f : Cross Tag) (z : X × Y) :
    (e.full (e.shear hot f z).1).2 = (e.full z.1).2 := by
  cases hot
  · rfl
  simp only [shear_true, map_sub, AddEquiv.apply_symm_apply, Prod.snd_sub, sub_zero]

@[simp] theorem unpack_shear (hot : Bool) (f : Cross Tag) (z : X × Y) (i : ι) :
    e.unpack (e.shear hot f z).2 i =
      if hot then e.unpack z.2 i else e.unpack z.2 i - f i ((e.full z.1).1 i) := by
  cases hot
  · simp only [shear_false, map_sub, AddEquiv.apply_symm_apply, Pi.sub_apply, Bool.false_eq_true,
      ↓reduceIte]
  rfl

@[simp] theorem shear_zero (hot : Bool) : e.shear hot 0 = 1 := by
  apply Equiv.ext; intro z
  apply e.extXY <;> simp

theorem shear_add (hot : Bool) (f g : Cross Tag) :
    e.shear hot (f + g) = e.shear hot f * e.shear hot g := by
  apply Equiv.ext; intro z
  rw [Perm.mul_apply]
  cases hot <;> apply e.extXY <;> simp [sub_add_eq_sub_sub_swap]

theorem shear_neg (hot : Bool) (f : Cross Tag) : e.shear hot (-f) = (e.shear hot f)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← shear_add, neg_add_cancel, shear_zero]

theorem shear_add_label (hot : Bool) (f : Cross Tag)
    (hf : ∀ i a b, f i (a+b) = f i a + f i b) (z w : X × Y) :
    e.shear hot f (z+w) = e.shear hot f z + e.shear hot f w := by
  cases hot <;> apply e.extXY <;>
    simp [hf, add_sub_add_comm]

/-- Naturality of a shear step across labelings differing by
arbitrary blockwise permutations `p`, under a compatibility check
on each block separately. -/
theorem perm_shear (p : SystemPerm) (hot : Bool) (f g : Cross Tag)
    (hf : hot = false → ∀ i a, f i a = g i (p.1 i a))
    (ht : hot = true → ∀ i a b, p.1 i (a - f i b) = p.1 i a - g i b) :
    let q : Perm (X × Y) := (e.perm p).prodCongr (Equiv.refl Y)
    q * e.shear hot f = e.shear hot g * q := by
  dsimp only
  apply Equiv.ext; intro z
  cases hot
  · apply e.extXY <;> simp [hf rfl]
  · apply e.extXY <;> simp [ht rfl]

def shearAt [DecidableEq ι] (hot : Bool) (i : ι) (f : Tag i → Tag i) :
    Perm (X × Y) :=
  e.shear hot (Pi.single i f)

theorem shearAt_add [DecidableEq ι] (hot : Bool) (i : ι) (f g : Tag i → Tag i) :
    e.shearAt hot i (f + g) = e.shearAt hot i f * e.shearAt hot i g := by
  unfold shearAt
  rw [Pi.single_add, shear_add]

theorem shearAt_neg [DecidableEq ι] (hot : Bool) (i : ι) (f : Tag i → Tag i) :
    e.shearAt hot i (-f) = (e.shearAt hot i f)⁻¹ := by
  unfold shearAt
  rw [Pi.single_neg, shear_neg]

theorem perm_shearAt [DecidableEq ι] (p : SystemPerm) (hot : Bool)
    (i : ι) (f g : Tag i → Tag i)
    (hf : hot = false → ∀ a, f a = g (p.1 i a))
    (ht : hot = true → ∀ a b, p.1 i (a - f b) = p.1 i a - g b) :
    let q : Perm (X × Y) := (e.perm p).prodCongr (Equiv.refl Y)
    q * e.shearAt hot i f = e.shearAt hot i g * q := by
  unfold shearAt
  apply e.perm_shear
  · intro h j a
    by_cases hji : j = i
    · subst j
      simpa only [Pi.single_eq_same] using hf h a
    simp only [Pi.single_eq_of_ne hji, Pi.zero_apply]
  · intro h j a b
    by_cases hji : j = i
    · subst j
      simpa only [Pi.single_eq_same] using ht h a b
    simp only [Pi.single_eq_of_ne hji, Pi.zero_apply, sub_zero]

variable {A : Type} [AddCommGroup A]

theorem solo_unpack (a : A) (i : Unit) : (solo A).unpack a i = a := rfl

theorem solo_main (a : A) : (solo A).main a = (a, ()) := rfl

theorem solo_full_fst (a : A) (i : Unit) : ((solo A).full a).1 i = a := rfl

@[simp] theorem solo_permAt [DecidableEq Unit] (i : Unit) (p : Perm A) :
    (solo A).permAt i p = p := by
  apply Equiv.ext; intro a
  apply (solo A).extX
  · intro j
    rw [permAt_eq, full_perm, show j=i from rfl]
    simp only [solo_full_fst, Pi.mulSingle_eq_same]
  exact Subsingleton.elim ..

theorem solo_shearAt [DecidableEq Unit] (hot : Bool) (i : Unit) (f : A → A) (z : A × A) :
    (solo A).shearAt hot i f z =
      if hot then (z.1 - f z.2, z.2) else (z.1, z.2 - f z.1) := by
  unfold shearAt
  apply Prod.ext
  · refine (solo_full_fst _ i).symm.trans ?_
    rw [block_shear, Pi.single_eq_same, solo_full_fst, solo_unpack]
    split <;> rfl
  refine (solo_unpack _ i).symm.trans ?_
  rw [unpack_shear, Pi.single_eq_same, solo_full_fst, solo_unpack]
  split <;> rfl

end ArithmeticLayout
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
