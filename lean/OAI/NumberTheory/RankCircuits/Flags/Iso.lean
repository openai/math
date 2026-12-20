/- Changed for OAI.NumberTheory.EllipticRank: sparse legality (Rich). -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Gates
public import OAI.NumberTheory.RankCircuits.Flags.Hinge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g : Scale} {A : Arena g} {V : A.Obj}

namespace Pt
variable (X Y Z : V.Pt)

/-- Embeddings preserving distances preserve affine segments, by this uniqueness. -/
theorem eq_seg {t : g.R} (p : 0 ≤ t) (q : t ≤ 1)
    (x : X.d Z ≤ t * X.d Y) (y : Y.d Z ≤ (1-t) * X.d Y) : Z = X.seg Y t := by
  have u := pow_le_pow_left₀ (d_nonneg ..) x 2
  have v := pow_le_pow_left₀ (d_nonneg ..) y 2
  symm
  rw [← d_eq_zero]
  cash [d_seg_sq X Y Z p q]

theorem d_sq_join :
    X.d (X ⊔ Y) ^ 2 + Y.d (X ⊔ Y) ^ 2 = X.d Y ^ 2 := by
  flat X Y with x y
  rcases le_total x y with h|h
  · rw [max_eq_right h]; cash
  · rw [max_eq_left h]; cash

theorem d_sq_meet :
    (X ⊓ Y).d X ^ 2 + (X ⊓ Y).d Y ^ 2 = X.d Y ^ 2 := by
  flat X Y with x y
  rcases le_total x y with h|h
  · rw [min_eq_left h]; cash
  · rw [min_eq_right h]; cash

theorem d_sq_chain (h : X ≤ Y) (k : Y ≤ Z) :
    X.d Y ^ 2 + Y.d Z ^ 2 ≤ X.d Z ^ 2 := by
  have d := X.d_sort Y Z Y
  simpa [h,k] using d

end Pt

variable {B C : Arena g} {W : B.Obj} {U : C.Obj}

/-- Isometric order-preserving, carrying constants to constants.
Implies compatibility with all the Arena operations and metrics.
No legality assumed here. -/
structure Embeds (f : V.Pt → W.Pt) : Prop where
  d (X Y) : (f X).d (f Y) = X.d Y
  mono : Monotone f
  const (a) : f (V.const a) = W.const a

namespace Embeds
variable {f : V.Pt → W.Pt} (h : Embeds f) (X Y : V.Pt)
include h

theorem zero : f 0 = 0 := h.const 0

theorem norm : (f X).norm = X.norm := by simpa [h.zero] using h.d X 0

theorem pair : (f X).pair (f Y) = X.pair Y := by
  have z := (f X).d_sq (f Y)
  rw [h.d,h.norm,h.norm] at z
  cash [X.d_sq Y]

theorem tr : (f X).tr = X.tr := by simpa [h.const] using h.pair X (V.const 1)

theorem mass : W.mass = V.mass := by simpa [h.const] using h.tr (V.const 1)

theorem smul (a : g.R) : f (a • X) = a • f X := by
  have z := (f (a • X)).d_sq (a • f X)
  rw [h.norm,Pt.norm_smul,Pt.norm_smul,h.norm,Pt.pair_smul,h.pair,Pt.smul_pair,Pt.pair_self] at z
  rw [← Pt.d_eq_zero]
  cash

theorem add : f (X+Y) = f X + f Y := by
  have z := (f (X+Y)).d_sq (f X + f Y)
  rw [h.norm,Pt.norm_add_sq, Pt.norm_add_sq,h.norm,h.norm,h.pair] at z
  have b := Pt.pair_superadd_right (f (X+Y)) (f X) (f Y)
  rw [h.pair,h.pair] at b
  have a : (X+Y).pair X + (X+Y).pair Y =
      X.norm ^ 2 + Y.norm ^ 2 + 2 * X.pair Y := by flat X Y; cash
  rw [← Pt.d_eq_zero]
  cash

theorem shift (a : g.R) : f (X.shift a) = (f X).shift a := by
  unfold Pt.shift; rw [h.add,h.const]

theorem seg (t : g.R) : f (X.seg Y t) = (f X).seg (f Y) t := by
  unfold Pt.seg; rw [h.add,h.smul,h.smul]

theorem injective : Function.Injective f := by
  intro x y e
  rw [← Pt.d_eq_zero,← h.d,e,Pt.d_self]

theorem sup : f (X ⊔ Y) = f X ⊔ f Y := by
  have b : f X ⊔ f Y ≤ f (X ⊔ Y) := sup_le (h.mono le_sup_left) (h.mono le_sup_right)
  have u := Pt.d_sq_chain (f X) _ _ le_sup_left b
  have v := Pt.d_sq_chain (f Y) _ _ le_sup_right b
  have a := Pt.d_sq_join (f X) (f Y)
  rw [h.d] at u v a
  symm; rw [← Pt.d_eq_zero]
  cash [X.d_sq_join Y]

theorem inf : f (X ⊓ Y) = f X ⊓ f Y := by
  have b : f (X ⊓ Y) ≤ f X ⊓ f Y := le_inf (h.mono inf_le_left) (h.mono inf_le_right)
  have u := Pt.d_sq_chain _ _ (f X) b inf_le_left
  have v := Pt.d_sq_chain _ _ (f Y) b inf_le_right
  have a := Pt.d_sq_meet (f X) (f Y)
  rw [h.d] at u v a
  rw [← Pt.d_eq_zero]
  cash [X.d_sq_meet Y]

theorem le_iff : f X ≤ f Y ↔ X ≤ Y := by
  rw [← sup_eq_right,← h.sup,h.injective.eq_iff,sup_eq_right]

theorem clip (a : g.R) : f (X.clip a) = (f X).clip a := by
  unfold Pt.clip; rw [h.inf,h.sup,h.const,h.const]

theorem box (a : g.R) : (f X).box a ↔ X.box a := by
  unfold Pt.box; rw [← h.const,← h.const,h.le_iff,h.le_iff]

theorem owe (a : g.R) : (f X).owe (f Y) a = X.owe Y a := by
  unfold Pt.owe; rw [← h.shift,← h.sup,h.tr,h.tr]

theorem tail (a : g.R) : (f X).tail (f Y) a = X.tail Y a := by
  unfold Pt.tail; rw [← h.shift,← h.sup,h.d]

theorem d₁ : (f X).d₁ (f Y) = X.d₁ Y := by
  unfold Pt.d₁; rw [h.owe,h.owe]

theorem then_embeds {k : W.Pt → U.Pt} (m : Embeds k) : Embeds (fun x => k (f x)) where
  d _ _ := (m.d ..).trans (h.d ..)
  mono := m.mono.comp h.mono
  const a := by rw [h.const,m.const]

theorem inverse {r : W.Pt → V.Pt} (e : ∀ y, f (r y) = y) : Embeds r where
  d x y := by rw [← h.d, e, e]
  mono := fun x y p => (h.le_iff ..).mp (by rwa [e,e])
  const a := h.injective (by rw [e,h.const])

end Embeds

/-! ## Isomorphisms -/

namespace Obj

/-- Arena isomorphism. -/
structure Iso (V : A.Obj) (W : B.Obj) where
  toFun : V.Pt → W.Pt
  invFun : W.Pt → V.Pt
  left_inv (x) : invFun (toFun x) = x
  right_inv (y) : toFun (invFun y) = y
  embeds : Embeds toFun
  legal_to : Legal toFun
  legal_inv : Legal invFun
  rich_to (J : NSA.Obj.{3}) (x : J → V.Pt) : Richly x → Richly (fun j => toFun (x j))
  rich_inv (J : NSA.Obj.{3}) (y : J → W.Pt) : Richly y → Richly (fun j => invFun (y j))

abbrev Aut (V : A.Obj) := V.Iso V

namespace Iso
instance : CoeFun (V.Iso W) (fun _ => V.Pt → W.Pt) := ⟨toFun⟩

def space (A B : Arena g) : Space :=
  let S := Σ V : A.Obj, Σ W : B.Obj, V.Iso W
  ((A.ptSpace.hom B.ptSpace).prod (B.ptSpace.hom A.ptSpace)).prod
    ((gates (fun p : S => p.1) B.ptClub (fun p x => ⟨_,p.2.2 x⟩)).prod
     (gates (fun p : S => p.2.1) A.ptClub (fun p y => ⟨_,p.2.2.invFun y⟩)))

instance : Law (V.Iso W) (space A B) where
  code i := ((Law.code i.toFun,Law.code i.invFun), ⟨_,_,i⟩, ⟨_,_,i⟩)

instance : AllLegal (V.Iso W) :=
  ⟨fun i I => ⟨⟨i.legal_to I,i.legal_inv I⟩,fun J _ _ => i.rich_to J,fun J _ _ => i.rich_inv J⟩⟩

set_option synthInstance.maxSize 1024

/-- Constructor to prove legality with `legal_intro`, `apply Iso.plot`,
`dsimp only` through the two maps of the Iso, then often `rich`. -/
theorem plot {I : Probe} {v : I → A.Obj} {w : I → B.Obj} {t : ∀ i, (v i).Iso (w i)}
    (l : Plot (fun i => (t i).toFun)) (r : Plot (fun i => (t i).invFun))
    (a : ∀ (J : NSA.Obj.{3}) (u : J ⟶ᵢ I) (x : ∀ j, (v (u j)).Pt),
      Richly x → Richly (fun j => t (u j) (x j)))
    (b : ∀ (J : NSA.Obj.{3}) (u : J ⟶ᵢ I) (y : ∀ j, (w (u j)).Pt),
      Richly y → Richly (fun j => (t (u j)).invFun (y j))) : Plot t :=
  ⟨⟨l,r⟩,by rintro J _ ⟨u,rfl⟩; exact a J u,
         by rintro J _ ⟨u,rfl⟩; exact b J u⟩

section
variable {I : NSA.Obj.{3}} {v : I → A.Obj} {w : I → B.Obj} {t : ∀ i, (v i).Iso (w i)}

@[rich] theorem rich_toFun (hv : Petit v) (hw : Petit w) (ht : Petit t)
    {x : ∀ i, (v i).Pt} (hx : Richly x) : Richly (fun i => t i (x i)) := by
  revert x hx
  small_hoist v w t with P r u
  intro x
  exact (show Plot (fun p => t (r p)) by rich).2.1 I u (by is_internal) x

@[rich] theorem rich_invFun (hv : Petit v) (hw : Petit w) (ht : Petit t)
    {y : ∀ i, (w i).Pt} (hy : Richly y) : Richly (fun i => (t i).invFun (y i)) := by
  revert y hy
  small_hoist v w t with P r u
  intro x
  exact (show Plot (fun p => t (r p)) by rich).2.2 I u (by is_internal) x

end

@[legal] theorem legal_toFun : Legal (@toFun _ A B) := by
  legal_intro I v _hv w _hw i hi
  exact hi.1.1

@[legal] theorem legal_invFun : Legal (@invFun _ A B) := by
  legal_intro I v _hv w _hw i hi
  exact hi.1.2

@[ext] theorem ext {i j : V.Iso W} (h : ∀ x, i x = j x) : i = j := by
  have k : i.invFun = j.invFun := funext fun _ =>
    i.embeds.injective (by rw [i.right_inv,h,j.right_inv])
  cases i; cases j
  cases k
  congr
  exact funext h

def refl (V : A.Obj) : V.Iso V :=
  ⟨fun x => x,fun x => x,fun _ => rfl,fun _ => rfl,
    ⟨fun _ _ => rfl,monotone_id,fun _ => rfl⟩,by legal,by legal,by rich,by rich⟩

def symm (i : V.Iso W) : W.Iso V :=
  ⟨i.invFun,i.toFun,i.right_inv,i.left_inv,i.embeds.inverse i.right_inv,i.legal_inv,i.legal_to,i.rich_inv,i.rich_to⟩

def trans (i : V.Iso W) (j : W.Iso U) : V.Iso U :=
  ⟨fun x => j (i x),fun z => i.invFun (j.invFun z),
    fun x => (congrArg i.invFun (j.left_inv _)).trans (i.left_inv x),
    fun z => (congrArg j.toFun (i.right_inv _)).trans (j.right_inv z),
    i.embeds.then_embeds j.embeds,by legal,by legal,by rich,by rich⟩

@[legal] theorem legal_refl : Legal (@refl _ A) := by
  legal_intro I v hv
  apply plot <;> dsimp only [refl] <;> rich

@[legal] theorem legal_symm : Legal (fun (v : A.Obj) (w : B.Obj) (i : v.Iso w) => i.symm) := by
  legal_intro I v hv w hw i hi
  apply plot <;> dsimp only [symm] <;> rich

@[legal] theorem legal_trans : Legal (fun (v : A.Obj) (w : B.Obj) (u : C.Obj)
    (i : v.Iso w) (j : w.Iso u) => i.trans j) := by
  legal_intro I v hv w hw z hz i hi j hj
  apply plot <;> dsimp only [trans] <;> rich

variable (i : V.Iso W) (X Y : V.Pt)

@[simp] theorem refl_apply : refl V X = X := rfl

@[simp] theorem trans_apply (j : W.Iso U) : i.trans j X = j (i X) := rfl

@[simp] theorem symm_symm : i.symm.symm = i := rfl

@[simp] theorem symm_apply : i.symm (i X) = X := i.left_inv X

@[simp] theorem apply_symm (Z : W.Pt) : i (i.symm Z) = Z := i.right_inv Z

theorem bijective : Function.Bijective i :=
  ⟨i.embeds.injective,fun y => ⟨_,i.right_inv y⟩⟩

@[simp] theorem inj : i X = i Y ↔ X = Y := i.bijective.1.eq_iff

include i in
theorem mass : W.mass = V.mass := i.embeds.mass

theorem map_add : i (X + Y) = i X + i Y := i.embeds.add ..
theorem map_smul (a : g.R) : i (a • X) = a • i X := i.embeds.smul ..
theorem map_shift (a : g.R) : i (X.shift a) = (i X).shift a := i.embeds.shift ..
theorem map_seg (a : g.R) : i (X.seg Y a) = (i X).seg (i Y) a := i.embeds.seg ..
theorem map_sup : i (X ⊔ Y) = i X ⊔ i Y := i.embeds.sup ..
theorem map_inf : i (X ⊓ Y) = i X ⊓ i Y := i.embeds.inf ..
theorem map_clip (a : g.R) : i (X.clip a) = (i X).clip a := i.embeds.clip ..

@[simp] theorem map_zero : i 0 = 0 := i.embeds.zero
@[simp] theorem map_const (a : g.R) : i (V.const a) = W.const a := i.embeds.const _
@[simp] theorem le_iff : i X ≤ i Y ↔ X ≤ Y := i.embeds.le_iff ..
@[simp] theorem box (a : g.R) : (i X).box a ↔ X.box a := i.embeds.box ..
@[simp] theorem tr : (i X).tr = X.tr := i.embeds.tr _
@[simp] theorem norm : (i X).norm = X.norm := i.embeds.norm _
@[simp] theorem pair : (i X).pair (i Y) = X.pair Y := i.embeds.pair ..
@[simp] theorem d : (i X).d (i Y) = X.d Y := i.embeds.d ..
@[simp] theorem d₁ : (i X).d₁ (i Y) = X.d₁ Y := i.embeds.d₁ ..
@[simp] theorem owe (a : g.R) : (i X).owe (i Y) a = X.owe Y a := i.embeds.owe ..
@[simp] theorem tail (a : g.R) : (i X).tail (i Y) a = X.tail Y a := i.embeds.tail ..

instance : Group V.Aut where
  one := refl V
  mul i j := j.trans i
  inv i := i.symm
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl
  inv_mul_cancel i := ext i.symm_apply

instance : MulAction V.Aut V.Pt where
  smul i x := i x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem one_apply : (1 : V.Aut) X = X := rfl
theorem mul_apply (j k : V.Aut) : (j*k) X = j (k X) := rfl
theorem inv_eq (j : V.Aut) : j⁻¹ = j.symm := rfl
@[simp] theorem inv_apply_apply (j : V.Aut) : j⁻¹ (j X) = X := j.symm_apply _
@[simp] theorem apply_inv_apply (j : V.Aut) : j (j⁻¹ X) = X := j.apply_symm _
@[simp] theorem smul_eq (j : V.Aut) : j • X = j X := rfl

@[legal] theorem legal_one : Legal (fun v : A.Obj => (1 : v.Aut)) := legal_refl

@[legal] theorem legal_mul : Legal (fun (v : A.Obj) (j k : v.Aut) => j * k) := by
  change Legal (fun (v : A.Obj) (j k : v.Aut) => k.trans j)
  legal

@[legal] theorem legal_inverse : Legal (fun (v : A.Obj) (j : v.Aut) => j⁻¹) := by
  simp only [inv_eq]; legal

@[legal] theorem legal_smul : Legal (fun (v : A.Obj) (j : v.Aut) (x : v.Pt) => j • x) := by
  simp only [smul_eq]; legal

@[rich] theorem rich_smul {I : NSA.Obj.{3}} {v : I → A.Obj} {j : ∀ i, (v i).Aut}
    {x : ∀ i, (v i).Pt} (hv : Petit v) (hj : Petit j) (hx : Richly x) :
    Richly (fun i => j i • x i) := rich_toFun hv hv hj hx

end Iso
end Obj
end OAI.NumberTheory.RankCircuits.Arena
