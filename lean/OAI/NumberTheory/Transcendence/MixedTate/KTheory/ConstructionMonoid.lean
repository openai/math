module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionSwindle
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Components
import OAI.NumberTheory.Transcendence.Geo.Simplicial.Tensor
import OAI.NumberTheory.Transcendence.Geo.Simplicial.Quillen
import OAI.NumberTheory.Transcendence.Geo.Simplicial.Cofiltered
import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsFields
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Rational homology of commutative monoids

We need just that doubling acts by 2ⁿ in degree n. Quillen A reduces
to groups, then use finitary chains, f.g. abelian structure theorem,
finite groups, ℤ, Künneth.

Then apply this result to the simplicial monoid of components of flags.
-/

noncomputable section

open CategoryTheory Simplicial Opposite
open Function Multiplicative

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction.MonoidH
open Stable SC Cx

/-! ## Infinite cyclic case

Short exact sequence of simplicial chains
tuples → tuples → bar, where the first map is translation minus identity. -/

namespace Cyclic

def cloud (T : Type) : SSet where
  obj z := Fin (z.unop.len+1) → T
  map f := ↾fun x k => x (f.unop k)
  map_id _ := rfl
  map_comp _ _ := rfl

-- same tuples/prism argument as in the swindle
lemma cloud_qiso {T : Type} (t : T) : (aug ℚ (cloud T)).Qiso := by
  let p : Product (cloud (Fin 2)) (cloud T) (cloud T) :=
    ⟨fun v x k => if v k = 1 then t else x k, fun _ _ _ => rfl⟩
  refine aug_qiso ℚ (fun _ => t) ?_
  intro i
  rw [← Hom.id_H, ← chainMap_id]
  exact (p.prism ℚ (fun k => k)).H_eq i

abbrev G := Multiplicative ℤ
abbrev E := cloud G
abbrev B := Tuple.BG G

def project : E ⟶ B where
  app _ := ↾Tuple.simplex
  naturality _ _ _ := rfl

def translate : E ⟶ E where
  app _ := ↾fun x k => x k * ofAdd 1
  naturality _ _ _ := rfl


variable {n : ℕ} {i : ℤ}

def slot (s : B _⦋n⦌) (t : ℤ) : E _⦋n⦌ :=
  fun k => Tuple.base s k * ofAdd t

lemma ps (s : B _⦋n⦌) (t : ℤ) : project.app _ (slot s t) = s :=
  (Tuple.simplex_mul ..).trans (Tuple.simplex_base s)

lemma sp (x : E _⦋n⦌) : slot (project.app _ x) (x 0).toAdd = x :=
  funext fun k => inv_mul_cancel_right (x k) (x 0)

lemma ts (s : B _⦋n⦌) (t : ℤ) :
    translate.app _ (slot s t) = slot s (t+1) :=
  funext fun _ => mul_assoc ..

abbrev X := chain ℚ E
abbrev Y := chain ℚ B

abbrev d : X ⟶ₖ X := chainMap ℚ translate - Hom.id _
abbrev p : X ⟶ₖ Y := chainMap ℚ project

def includeY (i : ℤ) : Y.E i →+ X.E i :=
  SC.singleDesc _ fun h s => SC.single E h (slot s 0)

def steps (h : -(n:ℤ)=i) (s : B _⦋n⦌) (t : ℤ) : ℚ →+ X.E i :=
  t.inductionOn' (motive := fun _ => ℚ →+ X.E i) 0 0
    (fun k _ a => a + SC.single E h (slot s k))
    (fun k _ a => a - SC.single E h (slot s (k-1)))

lemma steps_zero (h : -(n:ℤ)=i) (s : B _⦋n⦌) :
    steps h s 0 = 0 := Int.inductionOn'_self


lemma steps_succ (h : -(n:ℤ)=i) (s : B _⦋n⦌) (t : ℤ) :
    steps h s (t+1) = steps h s t + SC.single E h (slot s t) := by
  by_cases ht : 0 ≤ t
  · unfold steps
    rw [Int.inductionOn'_add_one ht]
  · obtain ⟨u, rfl⟩ : ∃ u, t = u-1 := ⟨t+1, by omega⟩
    rw [sub_add_cancel]
    unfold steps
    rw [Int.inductionOn'_sub_one (by omega), sub_add_cancel]

def splitD (i : ℤ) : X.E i →+ X.E i :=
  SC.singleDesc _ fun h x => steps h (project.app _ x) (x 0).toAdd

lemma left_inv (i : ℤ) : LeftInverse (splitD i) (d.f i) := by
  intro z
  refine SC.chain_induction z (by simp) (fun _ _ hm hn => by rw [map_add, map_add, hm, hn]) ?_
  intro n h x q
  rw [d, Hom.sub_f, Hom.id_f, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
    chainMap_single, map_sub, splitD, SC.singleDesc_single, SC.singleDesc_single]
  rw [show project.app _ (translate.app _ x) = project.app _ x from Tuple.simplex_mul ..,
    show (translate.app _ x 0).toAdd = (x 0).toAdd + 1 from rfl, steps_succ, sp]
  simp


lemma step_d (h : -(n:ℤ)=i) (s : B _⦋n⦌) (t : ℤ) (q : ℚ) :
    d.f i (steps h s t q) =
      SC.single E h (slot s t) q - SC.single E h (slot s 0) q := by
  have ds (k : ℤ) : d.f i (SC.single E h (slot s k) q) =
      SC.single E h (slot s (k+1)) q - SC.single E h (slot s k) q := by
    simp [d, ts]
  induction t using Int.inductionOn' (b := 0) with
  | zero => simp [steps_zero]
  | succ k _ ih =>
    rw [steps_succ, AddMonoidHom.add_apply, map_add, ds, ih]
    abel
  | pred k _ ih =>
    rw [← sub_add_cancel k 1, steps_succ, AddMonoidHom.add_apply, map_add, ds] at ih
    rw [eq_sub_of_add_eq ih]
    abel


lemma total (z : X.E i) :
    d.f i (splitD i z) = z - includeY i (p.f i z) := by
  refine SC.chain_induction z (by simp) ?_ ?_
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, map_add, map_add]
    abel
  · intro n h x q
    rw [p, chainMap_single, splitD, SC.singleDesc_single, step_d, sp, includeY, SC.singleDesc_single]

lemma short : ShortExact d p where
  inj i := (left_inv i).injective
  exact i z := by
    constructor
    · exact fun h => ⟨_, (total z).trans (by rw [h, map_zero, sub_zero])⟩
    · rintro ⟨y, rfl⟩
      refine SC.chain_induction y (by simp) ?_ ?_
      · intro a b ha hb
        rw [map_add, map_add, ha, hb, add_zero]
      · intro n h x q
        simp only [p, d, Hom.sub_f, Hom.id_f, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
          chainMap_single, map_sub]
        rw [show project.app _ (translate.app _ x) = project.app _ x from Tuple.simplex_mul ..,
          sub_self]
  surj i := by
    intro z
    refine ⟨includeY i z, SC.chain_induction z (by simp) ?_ ?_⟩
    · intro a b ha hb
      rw [map_add, map_add, ha, hb]
    · intro n h s q
      rw [p, includeY, SC.singleDesc_single, chainMap_single, ps]


lemma vanish (h0 : i ≠ 0) (h1 : i ≠ -1) : Subsingleton (Y.H i) := by
  have hx (j : ℤ) (h : j ≠ 0) : Subsingleton (X.H j) := by
    have := Cx.single.subsingleton (A := ℚ) h
    exact (cloud_qiso (1 : G) j).injective.subsingleton
  exact zero_of_exact_zero (short.exact_right rfl) (hx _ h0) (hx _ (by omega))

end Cyclic

/-! ## Good property -/

abbrev barM (M : Type) [Monoid M] := bar (SingleObj M)

def sqrF (M : Type) [CommMonoid M] : SingleObj M ⥤ SingleObj M :=
  (powMonoidHom 2).toFunctor

def good (M : Type) [CommMonoid M] : Prop :=
  ∀ (i : ℤ) (x : (barM M).H i),
    (barMap (sqrF M)).H i x = (2:ℚ)^(-i) • x

variable {M N : Type} [CommMonoid M] [CommMonoid N]


lemma of_low (h : ∀ i : ℤ, i ≠ 0 → i ≠ -1 → Subsingleton ((barM M).H i)) : good M := by
  intro i x
  by_cases h0 : i = 0
  · subst i
    rw [neg_zero, zpow_zero, one_smul]
    induction x using point_induction with
    | zero => exact map_zero _
    | add => simp [*]
    | point =>
      rw [map_rat_smul, barMap_point]
      rfl
  by_cases h1 : i = -1
  · subst i
    rw [neg_neg, zpow_one, two_smul]
    induction x using edgeClass_induction_single (SingleObj.star M) with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, hx, hy]
      abel
    | edgeClass a q =>
      rw [map_rat_smul, barMap_edgeClass]
      have : (sqrF M).map a = a ≫ a := pow_two (a : M)
      rw [this]
      change q • edgeClass (a ≫ a) = _
      rw [edgeClass_comp, smul_add]
  exact (h _ h0 h1).allEq ..

lemma cyclic : good (Multiplicative ℤ) := of_low fun _ => Cyclic.vanish

lemma fin (G : Type) [CommGroup G] [Finite G] : good G :=
  of_low fun _ h _ => ⟨fun x y => (chains_vanish G h x).trans (chains_vanish G h y).symm⟩

lemma square (f : M →* N) (i : ℤ) (x : (barM M).H i) :
    (barMap f.toFunctor).H i ((barMap (sqrF M)).H i x) =
      (barMap (sqrF N)).H i ((barMap f.toFunctor).H i x) := by
  have e : sqrF M ⋙ f.toFunctor = f.toFunctor ⋙ sqrF N :=
    Functor.hext (fun _ => rfl) fun _ _ a => heq_of_eq (map_pow f a 2)
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply ((barMap (sqrF N)).H i),
    ← Hom.comp_H, ← Hom.comp_H, ← barMap_comp, ← barMap_comp, e]

lemma of_qiso (f : M →* N) (q : (barMap f.toFunctor).Qiso) (h : good N) : good M := by
  intro i x
  apply (q i).injective
  rw [square, h, map_rat_smul]

lemma of_equiv (e : M ≃* N) (h : good N) : good M := by
  have : e.toMonoidHom.toFunctor.IsEquivalence := by
    constructor
    · exact ⟨fun h => e.injective h⟩
    · exact ⟨e.surjective⟩
    · exact ⟨fun _ => ⟨SingleObj.star _, ⟨.refl _⟩⟩⟩
  exact of_qiso e.toMonoidHom (barMap_qiso _) h

variable (M N)

def pack : SingleObj M × SingleObj N ⥤ SingleObj (M × N) where
  obj _ := SingleObj.star _
  map f := (f.1, f.2)
  map_id _ := rfl
  map_comp _ _ := rfl

lemma cartesian : (nerveProduct (pack M N)).Cartesian :=
  fun _ => bijective_iff_has_inverse.mpr
   ⟨fun x => (x ⋙ (MonoidHom.fst M N).toFunctor, x ⋙ (MonoidHom.snd M N).toFunctor),
    fun _ => rfl, fun _ => rfl⟩


variable {M N}

lemma prod (hm : good M) (hn : good N) : good (M × N) := by
  have h := barPair_maps (pack M N) (pack M N) (sqrF M) (sqrF N) (sqrF (M × N))
    (Functor.hext (fun _ => rfl) fun _ _ _ => .rfl)
  have k : (barPair (pack M N)).Kunneth ℚ := (cartesian M N).kunneth ℚ
  intro i z
  induction z using k.induction_on with
  | zero => simp
  | add => simp [*, smul_add]
  | cup a b e x y =>
    rw [h.H, hm, hn, map_rat_smul, map_rat_smul, AddMonoidHom.smul_apply, smul_smul,
        ← zpow_add₀ (by decide : (2:ℚ) ≠ 0), show -b + -a = -i by omega]


lemma free_fin (n : ℕ) : good (Fin n → Multiplicative ℤ) := by
  induction n with
  | zero => exact fin _
  | succ n ih =>
    exact of_equiv ⟨(Fin.consEquiv (fun _ => Multiplicative ℤ)).symm, fun _ _ => rfl⟩
      (prod cyclic ih)

lemma fg (G : Type) [CommGroup G] [Group.FG G] : good G := by
  obtain ⟨I,J,_,_,p,hp,e,⟨w⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  have : ∀ i, NeZero (p i) := fun i => ⟨(hp i).ne_zero⟩
  exact of_equiv w (prod
    (of_equiv (MulEquiv.arrowCongr (Fintype.equivFin J) (.refl _)) (free_fin _))
    (fin _))

lemma group (G : Type) [CommGroup G] : good G := by
  classical
  let S (s : Finset G) := Subgroup.closure (s : Set G)
  let f (s : Finset G) := (S s).subtype
  have mono : Monotone (fun s => Set.range (f s)) := by
    intro s t h
    have k : S s ≤ S t := Subgroup.closure_mono h
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, k x.property⟩, rfl⟩
  have union (x : G) : ∃ s, x ∈ Set.range (f s) :=
    ⟨{x}, ⟨x, Subgroup.subset_closure (Finset.mem_singleton_self x)⟩, rfl⟩
  intro i x
  obtain ⟨s,y,e⟩ := chains_union_H f (fun _ => Subtype.val_injective) mono.directed_le union x
  change (barMap (f s).toFunctor).H i y = x at e
  have : Group.FG (S s) := (Group.fg_iff_subgroup_fg _).mpr ⟨s, rfl⟩
  rw [← e, ← square, fg, map_rat_smul]

/-! ## General monoid via groupification -/


lemma fractions {G : Type} [CommGroup G] (f : M →* G)
    (frac : ∀ g : G, ∃ a b, g * f b = f a)
    (eqn : ∀ a b, f a = f b → ∃ c, a * c = b * c)
    (z : SingleObj G) : IsCofiltered (CostructuredArrow f.toFunctor z) :=
  let obj (g : G) : CostructuredArrow f.toFunctor z :=
    CostructuredArrow.mk (Y := SingleObj.star M) g
  { nonempty := ⟨obj 1⟩
    cone_objs x y := by
      let a : G := x.hom
      let b : G := y.hom
      obtain ⟨s,t,e⟩ := frac (a⁻¹ * b)
      have h : b * f t = a * f s := by rw [← e, mul_assoc, mul_inv_cancel_left]
      exact ⟨obj (a * f s), CostructuredArrow.homMk s rfl, CostructuredArrow.homMk t h, trivial⟩
    cone_maps {x y} s t := by
      obtain ⟨u,e⟩ := eqn s.left t.left
        (mul_left_cancel (a := (y.hom : G))
          ((CostructuredArrow.w s).trans (CostructuredArrow.w t).symm))
      exact ⟨obj ((x.hom : G) * f u), CostructuredArrow.homMk u rfl,
        Comma.hom_ext _ _ e rfl⟩ }


lemma all : good M := by
  let G := Algebra.GrothendieckGroup M
  let d : (⊤ : Submonoid M).LocalizationMap G := Localization.monoidOf _
  let f := d.toMonoidHom
  refine of_qiso f (quillenA _ _ ?_) (group G)
  intro z
  have : IsCofiltered (CostructuredArrow f.toFunctor z) :=
    fractions f
      (fun g => by obtain ⟨x,e⟩ := d.surj g; exact ⟨x.1, x.2, e⟩)
      (fun a b e => by
        obtain ⟨c,h⟩ := d.exists_of_eq e
        exact ⟨c, by rw [mul_comm, h, mul_comm]⟩) z
  exact aug_qiso_of_cofiltered _ _

public theorem doubling (n : ℕ) (x : (bar (SingleObj M)).H (-(n:ℤ))) :
    (barMap (powMonoidHom (α := M) 2).toFunctor).H _ x = (2:ℚ)^n • x := by
  have h := all _ x
  rw [neg_neg, zpow_natCast] at h
  exact h

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction.MonoidH

@[expose] public section

/-! ## Labels -/

open Limits
open scoped ZeroObject

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
open Cx SC

def Label (C : Type) [SmallCategory C] := IsoClasses C

section
variable {C D : Type} [SmallCategory C] [SmallCategory D]

def label (x : C) : Label C := Quotient.mk _ x

namespace Label

@[elab_as_elim]
lemma induction {p : Label C → Prop} (m : Label C) (label : ∀ x, p (label x)) : p m :=
  Quotient.ind label m

lemma iso {x y : C} (e : x ≅ y) : label x = label y :=
  Quotient.sound ⟨e⟩

lemma exists_iso {x y : C} (h : label x = label y) : Nonempty (x ≅ y) :=
  Quotient.exact h

def map (F : C ⥤ D) : Label C → Label D :=
  Quotient.map F.obj (fun _ _ => Nonempty.map F.mapIso)

lemma map_label (F : C ⥤ D) (x : C) :
    map F (label x) = label (F.obj x) := rfl

instance [HasZeroObject C] : One (Label C) := ⟨label 0⟩

lemma zero [HasZeroObject C] {x : C} (h : IsZero x) : label x = 1 :=
  iso (h.iso (isZero_zero C))

variable [Preadditive C] [HasBinaryBiproducts C]

instance : Mul (Label C) :=
  ⟨Quotient.map₂ (fun x y => x ⊞ y)
    (fun _ _ ex _ _ ey => Nonempty.map2 biprod.mapIso ex ey)⟩

lemma mul {x y z : C} (b : BiprodData x y z) :
    label x * label y = label z :=
  iso ((BiprodData.std ..).iso b)

instance [HasZeroObject C] : CommMonoid (Label C) where
  mul_assoc x y z := by
    induction x, y, z using Quotient.inductionOn₃
    exact iso (biprod.associator ..)
  mul_one x := by
    induction x using induction
    exact mul (.ofIsZero _ (isZero_zero C))
  one_mul x := by
    induction x using induction
    exact mul (BiprodData.ofIsZero _ (isZero_zero C)).swap
  mul_comm x y := by
    induction x using induction
    induction y using induction
    exact iso (biprod.braiding ..)

variable [Preadditive D] [HasBinaryBiproducts D]

lemma map_mul (F : C ⥤ D) [a : F.Additive] (m n : Label C) :
    map F (m * n) = map F m * map F n := by
  induction m using induction
  induction n using induction
  exact (mul ((BiprodData.std ..).push F)).symm

def monoid [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive] :
    Label C →* Label D where
  toFun := map F
  map_one' := zero (F.map_isZero (isZero_zero C))
  map_mul' := map_mul F

end Label

end

open Flags

def labels (C : PCat) : SSet where
  obj z := Label (Flags z.unop C)
  map f := ↾Label.map (res C f.unop).F
  map_id _ := by
    ext x
    induction x using Label.induction
    rfl
  map_comp _ _ := by
    ext x
    induction x using Label.induction
    rfl

instance (C : PCat) [IsExact C] (z : SimplexCategoryᵒᵖ) :
    CommMonoid ((labels C).obj z) :=
  inferInstanceAs (CommMonoid (Label (Flags z.unop C)))

namespace labels

variable {C : PCat} [IsExact C]

instance : Subsingleton ((labels C) _⦋0⦌) := by
  constructor
  intro x y
  induction x using Label.induction
  induction y using Label.induction
  exact Label.iso ((Flags.zero _).iso (Flags.zero _))

lemma map_mul {z w} (f : z ⟶ w) (x y : (labels C).obj z) :
    (labels C).map f (x * y) = (labels C).map f x * (labels C).map f y :=
  Label.map_mul (a := (res C f.unop).exact.add) (C := Flags z.unop C) (D := Flags w.unop C) (res C f.unop).F x y

def double (C : PCat) [IsExact C] : labels C ⟶ labels C where
  app _ := ↾fun x => x * x
  naturality _ _ f := by
    ext x
    exact (map_mul f x x).symm


open Slot
variable {a : SimplexCategory} (sp : SplitExact C)
abbrev N (C : PCat) [IsExact C] := nerve (SingleObj (Label C))

def arrow (s : (N C).obj (op a)) {i j : V a} (h : i ≤ j) : Label C :=
  s.map (homOfLE h)

lemma ext {s t : (N C).obj (op a)}
    (h : ∀ (i j : V a) (ij : i ≤ j), arrow s ij = arrow t ij) : s = t :=
  Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (h _ _ f.le)

def atSlot (x : Label (Flags a C)) (s : Slot a) : Label C :=
  Label.map (Flags.eval s).F x

lemma at_mul (x y : Label (Flags a C)) (s : Slot a) :
    atSlot (x*y) s = atSlot x s * atSlot y s :=
  Label.map_mul (a := (Flags.eval (C := C) s).exact.add) (Flags.eval s).F x y

def asSimplex (sp : SplitExact C) (x : Label (Flags a C)) : (N C).obj (op a) where
  obj _ := SingleObj.star _
  map f := atSlot x (slot f.le)
  map_id i := by
    induction x using Label.induction with | label X =>
    exact Label.zero (X.isFlag.diag_zero i)
  map_comp f g := by
    induction x using Label.induction with | label X =>
    obtain ⟨r, hr⟩ := sp (X.ses f.le g.le)
    obtain ⟨b, -⟩ := (X.ses f.le g.le).split r hr
    exact (Label.mul b.swap).symm

def read (sp : SplitExact C) : labels C ⟶ N C where
  app _ := ↾asSimplex sp
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Label.induction
    exact labels.ext (fun _ _ _ => rfl)

lemma arrow_read (x : (labels C).obj (op a)) {i j : V a} (h : i ≤ j) :
    arrow ((read sp).app _ x) h = atSlot x (slot h) := rfl

lemma arrow_comp (s : (N C).obj (op a)) {i j k : V a} (h : i ≤ j) (g : j ≤ k) :
    arrow s h * arrow s g = arrow s (h.trans g) :=
  (mul_comm ..).trans (s.map_comp (homOfLE h) (homOfLE g)).symm

lemma arrow_diag (s : (N C).obj (op a)) (i) : arrow s (le_refl i) = 1 :=
  s.map_id i

lemma arrow_congr (s : (N C).obj (op a)) {i j i' j' : V a} (ei : i = i') (ej : j = j')
    {h : i ≤ j} {g : i' ≤ j'} : arrow s h = arrow s g := by subst i' j'; rfl

lemma bij_zero : Bijective ((read sp).app (op ⦋0⦌)) := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun s => ⟨1, ?_⟩⟩
  apply ext
  intro i j ij
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) ..
  rw [arrow_diag, arrow_diag]

lemma ext_one {s t : (N C).obj (op ⦋1⦌)}
    (h : arrow s (Fin.zero_le 1) = arrow t (Fin.zero_le 1)) :
    s = t := by
  apply ext
  intro i j ij
  rcases ij.eq_or_lt with (rfl|k)
  · rw [arrow_diag, arrow_diag]
  fin_cases i <;> fin_cases j <;> first | exact h | contradiction

lemma bij_one : Bijective ((read sp).app (op ⦋1⦌)) := by
  let F : Flags ⦋1⦌ C ⥤ C := (Flags.eval (total _)).F
  have : F.IsEquivalence := (equiv_total (isZero_zero C)).equiv
  constructor
  · intro x y h
    induction x using Label.induction with | label X =>
    induction y using Label.induction with | label Y =>
    obtain ⟨e⟩ := Label.exists_iso (x := F.obj X) (y := F.obj Y)
      (congrArg (fun s => arrow s (Fin.zero_le 1)) h)
    exact Label.iso (F.preimageIso e)
  · intro s
    suffices ∀ a : Label C, ∃ x, arrow ((read sp).app (op ⦋1⦌) x) (Fin.zero_le 1) = a by
      exact (this _).imp (fun _ => ext_one)
    intro a
    induction a using Label.induction with | label X =>
    exact ⟨label (F.objPreimage X), Label.iso (F.objObjPreimageIso X)⟩

open Peel
variable {n : ℕ}

include sp in
lemma split_label (x : (labels C) _⦋n+1⦌) :
    (labels C).map (lo n).op x * (labels C).map (hi n).op x = x := by
  induction x using Label.induction with | label X =>
  exact Label.mul (Peel.biprod sp X).some


lemma split_arrow (s : (N C).obj (op a)) {i j : V a} (ij : i ≤ j) (k : V a) :
    arrow s (min_le_min_right k ij) * arrow s (max_le_max_right k ij) = arrow s ij := by
  rcases le_total k i with ki|ik
  · rw [arrow_congr _ (min_eq_right ki) (min_eq_right (ki.trans ij)) (g := le_rfl),
        arrow_diag, one_mul]
    exact arrow_congr _ (max_eq_left ki) (max_eq_left (ki.trans ij))
  rcases le_total j k with jk|kj
  · rw [arrow_congr _ (max_eq_right ik) (max_eq_right jk) (g := le_rfl), arrow_diag, mul_one]
    exact arrow_congr _ (min_eq_left ik) (min_eq_left jk)
  rw [arrow_congr _ (min_eq_left ik) (min_eq_right kj) (g := ik),
      arrow_congr _ (max_eq_right ik) (max_eq_left kj) (g := kj), arrow_comp]

lemma step (hn : n > 0) (ind : Bijective ((read sp).app (op ⦋n⦌))) :
    Bijective ((read sp).app (op ⦋n+1⦌)) := by
  constructor
  · intro x y h
    have deg (u : ⦋n+1⦌ ⟶ ⦋n+1⦌) (hu : ¬ Mono u) :
        (labels C).map u.op x = (labels C).map u.op y := by
      obtain ⟨i,v,rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective u
        (mt SimplexCategory.mono_iff_injective.mpr hu)
      rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      congr 1
      apply ind.1
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]
    rw [← split_label sp x, deg _ (lo_deg _), deg _ (hi_deg _ hn), split_label sp]
  · intro s
    have deg (u : ⦋n+1⦌ ⟶ ⦋n+1⦌) (hu : ¬ Mono u) :
        ∃ x, (read sp).app _ x = (N C).map u.op s := by
      obtain ⟨i,v,rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective u
        (mt SimplexCategory.mono_iff_injective.mpr hu)
      obtain ⟨y,h⟩ := ind.2 ((N C).map v.op s)
      exact ⟨(labels C).map (SimplexCategory.σ i).op y,
        by rw [NatTrans.naturality_apply, h, op_comp, Functor.map_comp_apply]⟩
    obtain ⟨x,hx⟩ := deg _ (lo_deg n)
    obtain ⟨y,hy⟩ := deg _ (hi_deg n hn)
    refine ⟨x*y, ext fun i j ij => ?_⟩
    calc
      _ = arrow ((read sp).app _ x) ij * arrow ((read sp).app _ y) ij :=
        at_mul x y _
      _ = _ := by rw [hx, hy]; exact split_arrow s ij (pen n)

lemma bij_read (n : ℕ) : Bijective ((read sp).app (op ⦋n⦌)) := by
  induction n with
  | zero => exact bij_zero sp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|h
    · exact bij_one sp
    · exact step sp h ih


lemma double_read :
    double C ≫ read sp = read sp ≫ nerveMap (powMonoidHom 2).toFunctor := by
  apply NatTrans.ext
  funext z
  apply ConcreteCategory.hom_ext
  intro x
  exact ext fun _ _ h => (at_mul x x (slot h)).trans (pow_two _).symm

include sp in
theorem d_weight (x : (chain ℚ (labels C)).H (-(n:ℤ))) :
    (chainMap ℚ (double C)).H _ x = (2:ℚ)^n • x := by
  apply (qiso_chainMap ℚ _ (bij_read sp) _).1
  rw [map_rat_smul, ← AddMonoidHom.comp_apply, ← Hom.comp_H, ← chainMap_comp, double_read,
      chainMap_comp, Hom.comp_H, AddMonoidHom.comp_apply]
  exact MonoidH.doubling ..

end labels
end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
