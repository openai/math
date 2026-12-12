module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Chart
public import OAI.NumberTheory.Transcendence.Torsion.QZ
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Algebra.Module.CharacterModule

/-!
# Labels and wires

A finite abelian wire paired with its labels, for later families in a scale.
We bundle here since this will let us speak of a family of wire
homomorphisms and its transpose on labels. But not required: the
calculus can be used entirely on the label side.

With Mathlib (including the double-dual idea as in
`CommGroup.monoidHomMonoidHomEquiv`); here for the convenience
of working with *any* perfect pairing, into ℚ/ℤ.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
namespace DigitWindows

open Function
open scoped Alphabet

/-- A wire `W`, with its character group identified with `X`. -/
structure PairedData [Digit] where
  X : Type
  W : Type
  [alphaX : Alphabet X]
  [alphaW : Alphabet W]
  [groupX : AddCommGroup X]
  [groupW : AddCommGroup W]
  char : X ≃+ (W →+ QZ)

attribute [instance] PairedData.alphaX PairedData.alphaW PairedData.groupX PairedData.groupW

/-- Noncanonically isomorphic. -/
theorem finite_chars (W : Type) [AddCommGroup W] [Finite W] :
    Nonempty ((W →+ QZ) ≃+ W) := by
  have (n : ℕ) [NeZero n] : HasEnoughRootsOfUnity (Multiplicative QZ) n := by
    constructor
    · exact ⟨Multiplicative.ofAdd (QZ.mk (1 / n)), IsPrimitiveRoot.iff_orderOf.mpr
        (AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (NeZero.pos n))⟩
    · let f := (toUnits.toMonoidHom.comp (QZ.ofZMod n).toMultiplicative).codRestrict
        (rootsOfUnity n _) fun z => Units.ext (QZ.nsmul_ofZMod n z)
      apply isCyclic_of_surjective f
      intro y
      obtain ⟨x, h⟩ := QZ.exists_ofZMod n (x := y.val.val)
        (congrArg Units.val (show y.val ^ n = 1 from y.property))
      exact ⟨x, Subtype.ext (Units.ext h)⟩
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
    (Multiplicative W) (Multiplicative QZ)
  let a : Multiplicative (W →+ QZ) ≃* (Multiplicative W →* Multiplicative QZ) :=
    { AddMonoidHom.toMultiplicative with map_mul' := fun _ _ => rfl }
  exact ⟨((a.trans toUnits.monoidHomCongrRight).trans e).toAdditive⟩

variable [Digit]

instance (W : Type) [AddCommGroup W] [Alphabet W] : Alphabet (W →+ QZ) :=
  Alphabet.of_equiv (finite_chars W).some.symm.toEquiv

namespace PairedData

abbrev ofW (W : Type) [AddCommGroup W] [Alphabet W] : PairedData where
  W := W
  X := W →+ QZ
  char := AddEquiv.refl _

/-- Make a pairing (when the cardinalities are equal) by proving injectivity. -/
abbrev perfect {X W : Type} [AddCommGroup X] [AddCommGroup W] [Alphabet X] [Alphabet W]
    (f : X →+ W →+ QZ) (hf : Injective f) (hc : Nat.card X = Nat.card W) : PairedData where
  W := W
  X := X
  char := AddEquiv.ofBijective f <| (Nat.bijective_iff_injective_and_card _).mpr
    ⟨hf, hc.trans (Nat.card_congr (finite_chars W).some.symm.toEquiv)⟩

variable (a b c : PairedData)

theorem iso : Nonempty (a.X ≃+ a.W) := ⟨a.char.trans (finite_chars a.W).some⟩

lemma card : Nat.card a.X = Nat.card a.W := Nat.card_congr a.iso.some.toEquiv

lemma width_eq : width a.X = width a.W := width_congr a.iso.some.toEquiv

lemma ext_X {x y : a.X} (h : ∀ w, a.char x w = a.char y w) : x = y :=
  a.char.injective (AddMonoidHom.ext h)

lemma ext_W {w v : a.W} (h : ∀ x, a.char x w = a.char x v) : w = v := by
  refine sub_eq_zero.mp (CharacterModule.eq_zero_of_character_apply fun c => ?_)
  obtain ⟨x, rfl⟩ := a.char.surjective c
  change a.char x (w - v) = 0
  rw [map_sub, h, sub_self]

abbrev flip : PairedData := perfect a.char.toAddMonoidHom.flip
  (fun _ _ h => a.ext_W (DFunLike.congr_fun h)) a.card.symm

lemma char_flip (w : a.W) (x : a.X) : a.flip.char w x = a.char x w := rfl

abbrev ofX (X : Type) [AddCommGroup X] [Alphabet X] : PairedData := (ofW X).flip

/-! ### Transpose -/

def tr (f : a.W →+ b.W) : b.X →+ a.X :=
  a.char.symm.toAddMonoidHom.comp <|
    (AddMonoidHom.compHom.flip f).comp b.char.toAddMonoidHom

lemma tr_char (f : a.W →+ b.W) (x : b.X) (w : a.W) :
    a.char (tr a b f x) w = b.char x (f w) :=
  DFunLike.congr_fun (a.char.apply_symm_apply _) _

lemma tr_eq_iff (f : a.W →+ b.W) (g : b.X →+ a.X) :
    tr a b f = g ↔ ∀ x w, a.char (g x) w = b.char x (f w) :=
  ⟨by rintro rfl; exact tr_char a b f, fun h =>
    AddMonoidHom.ext fun _ => a.ext_X fun _ => by rw [tr_char, h]⟩

lemma tr_id : tr a a (.id _) = .id _ := (tr_eq_iff ..).mpr fun _ _ => rfl

lemma tr_comp (g : b.W →+ c.W) (f : a.W →+ b.W) :
    tr a c (g.comp f) = (tr a b f).comp (tr b c g) :=
  (tr_eq_iff ..).mpr fun _ _ => by rw [AddMonoidHom.comp_apply, tr_char, tr_char]; rfl

lemma tr_add (f g : a.W →+ b.W) : tr a b (f + g) = tr a b f + tr a b g :=
  (tr_eq_iff ..).mpr fun _ _ => by simp [tr_char]

lemma flip_tr_char (g : b.X →+ a.X) (x : b.X) (w : a.W) :
    b.char x (tr b.flip a.flip g w) = a.char (g x) w :=
  tr_char b.flip a.flip g w x

def trEquiv : (a.W →+ b.W) ≃+ (b.X →+ a.X) where
  toFun := tr a b
  invFun := tr b.flip a.flip
  left_inv f := AddMonoidHom.ext fun w =>
    b.ext_W fun x => (flip_tr_char a b ..).trans (tr_char a b f x w)
  right_inv _ := (tr_eq_iff ..).mpr fun _ _ => (flip_tr_char a b ..).symm
  map_add' := tr_add a b

lemma tr_zero : tr a b 0 = 0 := map_zero (trEquiv a b)

lemma tr_neg (f : a.W →+ b.W) : tr a b (-f) = -tr a b f := map_neg (trEquiv a b) f

lemma injective_tr (f : a.W →+ b.W) : Injective (tr a b f) ↔ Surjective f := by
  let d : (b.W →+ QZ) → a.W →+ QZ := fun x => x.comp f
  change Injective (a.char.symm ∘ d ∘ b.char) ↔ _
  rw [EquivLike.comp_injective, EquivLike.injective_comp]
  exact CharacterModule.dual_injective_iff_surjective (f := f.toIntLinearMap)

lemma surjective_tr (f : a.W →+ b.W) : Surjective (tr a b f) ↔ Injective f := by
  let d : (b.W →+ QZ) → a.W →+ QZ := fun x => x.comp f
  change Surjective (a.char.symm ∘ d ∘ b.char) ↔ _
  rw [EquivLike.comp_surjective, EquivLike.surjective_comp]
  exact CharacterModule.dual_surjective_iff_injective (f := f.toIntLinearMap)

def trIso (e : a.W ≃+ b.W) : b.X ≃+ a.X :=
  AddEquiv.ofBijective (tr a b e.toAddMonoidHom)
    ⟨(injective_tr ..).mpr e.surjective, (surjective_tr ..).mpr e.injective⟩

lemma exact_tr {f : a.W →+ b.W} {g : b.W →+ c.W}
    (he : Exact f g) : Exact (tr b c g) (tr a b f) := by
  intro x
  constructor
  · intro hx
    have le : g.rangeRestrict.ker ≤ (b.char x).ker := by
      intro y hy
      obtain ⟨z, rfl⟩ := (he y).mp (congrArg Subtype.val hy)
      change b.char x (f z) = 0
      rw [← tr_char a b, hx, map_zero]
      rfl
    let d := g.rangeRestrict.liftOfSurjective g.rangeRestrict_surjective ⟨b.char x, le⟩
    obtain ⟨t, ht⟩ := CharacterModule.dual_surjective_of_injective
      g.range.subtype.toIntLinearMap Subtype.val_injective d
    obtain ⟨z, rfl⟩ := c.char.surjective t
    refine ⟨z, b.ext_X fun w => ?_⟩
    rw [tr_char]
    change (c.char z).comp g.range.subtype = d at ht
    rw [show g w = g.range.subtype (g.rangeRestrict w) from rfl, ← AddMonoidHom.comp_apply, ht]
    exact AddMonoidHom.liftOfRightInverse_comp_apply ..
  · rintro ⟨z, rfl⟩
    refine a.ext_X fun w => ?_
    rw [tr_char, tr_char, he.apply_apply_eq_zero, map_zero, map_zero]
    rfl

/-! ### Products -/

def coprodChars :
    ((a.W →+ QZ) × (b.W →+ QZ)) ≃+ (a.W × b.W →+ QZ) where
  toFun f := f.1.coprod f.2
  invFun f := ⟨f.comp (.inl ..), f.comp (.inr ..)⟩
  left_inv := by intro; simp
  right_inv := AddMonoidHom.coprod_unique
  map_add' _ _ := AddMonoidHom.ext fun _ => add_add_add_comm ..

abbrev prod : PairedData where
  W := a.W × b.W
  X := a.X × b.X
  char := (a.char.prodCongr b.char).trans (coprodChars a b)

lemma char_prod (x : a.X × b.X) (w : a.W × b.W) :
    (a.prod b).char x w = a.char x.1 w.1 + b.char x.2 w.2 := rfl

lemma tr_fst : tr (prod a b) a (.fst ..) = .inl .. :=
  (tr_eq_iff ..).mpr fun _ _ => by rw [char_prod]; simp

lemma tr_snd : tr (prod a b) b (.snd ..) = .inr .. :=
  (tr_eq_iff ..).mpr fun _ _ => by rw [char_prod]; simp

lemma tr_inl : tr a (prod a b) (.inl ..) = .fst .. :=
  (tr_eq_iff ..).mpr fun _ _ => by rw [char_prod]; simp

lemma tr_inr : tr b (prod a b) (.inr ..) = .snd .. :=
  (tr_eq_iff ..).mpr fun _ _ => by rw [char_prod]; simp

section
variable {J : Type}

open Classical in
abbrev pi [Finite J] (d : J → PairedData) : PairedData where
  W := ∀ j, (d j).W
  X := ∀ j, (d j).X
  char :=
    letI := Fintype.ofFinite J
    (AddEquiv.piCongrRight fun j => (d j).char).trans
      (Pi.addMonoidHomAddEquiv _ _).symm

variable (d : J → PairedData)

lemma char_pi [ft : Fintype J] (x : ∀ j, (d j).X) (w : ∀ j, (d j).W) :
    (pi d).char x w = ∑ j, (d j).char (x j) (w j) := by
  have eq := @Subsingleton.elim (Fintype J) _ ft (Fintype.ofFinite J)
  rw [eq]
  let := Fintype.ofFinite J
  change (∑ j, ((d j).char (x j)).comp (Pi.evalAddMonoidHom (fun j => (d j).W) j)) w = _
  simp

variable [Finite J] [DecidableEq J] (j : J)

lemma tr_eval :
    tr (pi d) (d j) (Pi.evalAddMonoidHom (fun j => (d j).W) j) =
      AddMonoidHom.single (fun j => (d j).X) j := by
  cases nonempty_fintype J
  refine (tr_eq_iff ..).mpr fun _ _ => ?_
  rw [char_pi, Fintype.sum_eq_single j]
  · simp
  intro k hk
  simp [hk]

lemma tr_single :
    tr (d j) (pi d) (AddMonoidHom.single (fun j => (d j).W) j) =
      Pi.evalAddMonoidHom (fun j => (d j).X) j := by
  cases nonempty_fintype J
  refine (tr_eq_iff ..).mpr fun _ _ => ?_
  rw [char_pi, Fintype.sum_eq_single j]
  · simp
  intro k hk
  simp [hk]

end

end PairedData
end DigitWindows
end OAI.NumberTheory.Transcendence.PeriodBounds
