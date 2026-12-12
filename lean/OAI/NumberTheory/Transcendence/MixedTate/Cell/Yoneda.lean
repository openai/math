module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohNat

/-!
# Cells as complexes of free presheaves

* `A.yoneda : Cᵒᵖ ⥤ Cx`: ordinary chain convention, degree n
  terms `x` with components `x.val i` supported on
  indices with `A.deg i + n = 0`. Differential `A.d`.
  `A.gen i n` generator at i (0 in the wrong degree).
* Fully faithful additive `yonedaFunctor`.
* `yonedaDesc`: to map to any presheaf complex it suffices
  to specify images of generators.
* `yonedaEquiv`: maps to P are 0-cocycles in `A.coh P`.
  Conversion sign on a degree n generator = (-1)^(n(n+1)/2).
* `yonedaUnit`: universal H⁰ class.

For reliable rewriting, prefer syntax for degrees
`(A.yoneda.obj X).E n` (not defeq `A.YChain X n`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cell

open CategoryTheory Opposite ZArrow FreeAbelianGroup

universe v u
variable {C : Type u} [Category.{v} C]

structure YChain (A : Cell C) (X : Cᵒᵖ) (n : ℤ) where
  val (i : A.ι) : X.unop ⟶ℤ A.X i
  supp (i : A.ι) : A.deg i + n ≠ 0 → val i = 0

variable {A B D : Cell C} {X Y : Cᵒᵖ} {m n : ℤ}

namespace YChain

lemma val_injective : Function.Injective (val : A.YChain X n → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {x y : A.YChain X n} (h : ∀ i, x.val i = y.val i) : x = y :=
  val_injective (funext h)

instance : Zero (A.YChain X n) := ⟨⟨0, by simp⟩⟩
instance : Neg (A.YChain X n) := ⟨fun x => ⟨-x.val, fun i h => by simp [x.supp i h]⟩⟩
instance : Add (A.YChain X n) := ⟨fun x y => ⟨x.val + y.val,
  fun i h => by simp [x.supp i h, y.supp i h]⟩⟩
instance : Sub (A.YChain X n) := ⟨fun x y => ⟨x.val - y.val,
  fun i h => by simp [x.supp i h, y.supp i h]⟩⟩
instance : SMul ℕ (A.YChain X n) := ⟨fun a x => ⟨a • x.val,
  fun i h => by simp [x.supp i h]⟩⟩
instance : SMul ℤ (A.YChain X n) := ⟨fun a x => ⟨a • x.val,
  fun i h => by simp [x.supp i h]⟩⟩
instance : AddCommGroup (A.YChain X n) :=
  Function.Injective.addCommGroup val val_injective rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma val_zero (i) : (0 : A.YChain X n).val i = 0 := rfl
@[simp] lemma val_add (x y : A.YChain X n) (i) :
    (x + y).val i = x.val i + y.val i := rfl
@[simp] lemma val_neg (x : A.YChain X n) (i) :
    (-x).val i = -x.val i := rfl
@[simp] lemma val_sub (x y : A.YChain X n) (i) :
    (x - y).val i = x.val i - y.val i := rfl
@[simp] lemma val_nsmul (a : ℕ) (x : A.YChain X n) (i) :
    (a • x).val i = a • x.val i := rfl
@[simp] lemma val_zsmul (a : ℤ) (x : A.YChain X n) (i) :
    (a • x).val i = a • x.val i := rfl

def post (g : ∀ i j, A.X i ⟶ℤ B.X j)
    (h : ∀ i j, A.deg i - B.deg j ≠ n - m → g i j = 0) :
    A.YChain X m →+ B.YChain X n where
  toFun x :=
    ⟨fun j => ∑ i, comp (x.val i) (g i j), fun j hj =>
      Finset.sum_eq_zero fun i _ => by
        by_cases hi : A.deg i + m = 0
        · simp [h i j (by omega)]
        · simp [x.supp i hi]⟩
  map_zero' := ext (by simp)
  map_add' _ _ := ext (by simp [Finset.sum_add_distrib])

@[simp] lemma val_post (g : ∀ i j, A.X i ⟶ℤ B.X j)
    (h : ∀ i j, A.deg i - B.deg j ≠ n - m → g i j = 0)
    (x : A.YChain X m) (j) :
    (post g h x).val j = ∑ i, comp (x.val i) (g i j) := rfl

def pre (f : Y.unop ⟶ℤ X.unop) : A.YChain X n →+ A.YChain Y n where
  toFun x := ⟨fun i => comp f (x.val i), fun i h => by simp [x.supp i h]⟩
  map_zero' := ext (by simp)
  map_add' _ _ := ext (by simp)

@[simp] lemma val_pre (f : Y.unop ⟶ℤ X.unop) (x : A.YChain X n) (i) :
    (pre f x).val i = comp f (x.val i) := rfl

lemma post_pre (f : Y.unop ⟶ℤ X.unop) (g : ∀ i j, A.X i ⟶ℤ B.X j)
    (h : ∀ i j, A.deg i - B.deg j ≠ n - m → g i j = 0) (x : A.YChain X m) :
    post g h (pre f x) = pre f (post g h x) :=
  ext (by simp [assoc, comp_sum])

end YChain

@[implicit_reducible] def yoneda (A : Cell C) : Cᵒᵖ ⥤ Cx.{v} where
  obj X :=
    { E n := .of (A.YChain X n)
      d h := YChain.post (A := A) (B := A) A.d (fun _ _ _ => A.d_deg _ _ (by omega))
      d_d _ _ x := YChain.ext fun i => by
        simp_rw [YChain.val_post]
        rw [massoc]
        simp }
  map f :=
    { f _ := YChain.pre (A := A) (of f.unop)
      comm _ _ := YChain.post_pre _ A.d (fun _ _ _ => A.d_deg _ _ (by omega)) _ }
  map_id _ := Cx.Hom.ext (by intros; apply YChain.ext; simp)
  map_comp f g := Cx.Hom.ext (by intros; apply YChain.ext; simp [← assoc])

@[ext] lemma yoneda_ext {x y : (A.yoneda.obj X).E n} (h : ∀ i, x.val i = y.val i) :
    x = y := YChain.ext h

@[simp] lemma yoneda_val_zero (i) : (0 : (A.yoneda.obj X).E n).val i = 0 := rfl
@[simp] lemma yoneda_val_add (x y : (A.yoneda.obj X).E n) (i) :
    (x + y).val i = x.val i + y.val i := rfl
@[simp] lemma yoneda_val_neg (x : (A.yoneda.obj X).E n) (i) :
    (-x).val i = -x.val i := rfl
@[simp] lemma yoneda_val_sub (x y : (A.yoneda.obj X).E n) (i) :
    (x - y).val i = x.val i - y.val i := rfl
@[simp] lemma yoneda_val_nsmul (a : ℕ) (x : (A.yoneda.obj X).E n) (i) :
    (a • x).val i = a • x.val i := rfl
@[simp] lemma yoneda_val_zsmul (a : ℤ) (x : (A.yoneda.obj X).E n) (i) :
    (a • x).val i = a • x.val i := rfl

def yonedaVal (A : Cell C) (X : Cᵒᵖ) (n : ℤ) (i : A.ι) :
    (A.yoneda.obj X).E n →+ (X.unop ⟶ℤ A.X i) where
  toFun x := x.val i
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma yonedaVal_apply (x : (A.yoneda.obj X).E n) (i) :
    A.yonedaVal X n i x = x.val i := rfl

@[simp] lemma yoneda_val_sum {ι : Type*} (s : Finset ι) (x : ι → (A.yoneda.obj X).E n) (i) :
    (∑ a ∈ s, x a).val i = ∑ a ∈ s, (x a).val i := map_sum (A.yonedaVal X n i) x s

lemma yoneda_val_d (h : m+1=n) (x : (A.yoneda.obj X).E m) (j) :
    ((A.yoneda.obj X).d h x).val j = ∑ i, comp (x.val i) (A.d i j) := rfl

@[simp] lemma val_yoneda_map (f : X ⟶ Y) (x : (A.yoneda.obj X).E n) (i) :
    ((A.yoneda.map f).f n x).val i = comp (of f.unop) (x.val i) := rfl

@[simp] lemma yoneda_val_act {S T : C} (f : T ⟶ℤ S)
    (x : (A.yoneda.obj (op S)).E n) (i) :
    ((act A.yoneda f).f n x).val i = comp f (x.val i) := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

def yonedaMap (f : A ⟶ B) : A.yoneda ⟶ B.yoneda where
  app X :=
    { f _ := YChain.post f.f (fun _ _ _ => f.f_deg _ _ (by omega))
      comm _ x := yoneda_ext fun i => by
        change ∑ j, comp (∑ k, comp (x.val k) (f.f k j)) (B.d j i) =
          ∑ j, comp (∑ k, comp (x.val k) (A.d k j)) (f.f j i)
        rw [massoc, massoc]
        simp_rw [f.comm] }
  naturality _ _ _ := Cx.Hom.ext fun _ _ =>
    YChain.post_pre _ f.f (fun _ _ _ => f.f_deg _ _ (by omega)) _

lemma val_yonedaMap (f : A ⟶ B) (x : (A.yoneda.obj X).E n) (j) :
    (((yonedaMap f).app X).f n x).val j = ∑ i, comp (x.val i) (f.f i j) := rfl

@[simp] lemma yonedaMap_id (A : Cell C) : yonedaMap (𝟙 A) = 𝟙 A.yoneda := by
  ext; simp [val_yonedaMap]

@[simp] lemma yonedaMap_comp (f : A ⟶ B) (g : B ⟶ D) :
    yonedaMap (f ≫ g) = yonedaMap f ≫ yonedaMap g := by
  ext
  simp [val_yonedaMap, comp_f, massoc]

@[simp] lemma yonedaMap_add (f g : A ⟶ B) :
    yonedaMap (f + g) = yonedaMap f + yonedaMap g := by
  ext; simp [val_yonedaMap, Finset.sum_add_distrib]

@[implicit_reducible] def yonedaFunctor (C : Type u) [Category.{v} C] :
    Cell C ⥤ (Cᵒᵖ ⥤ Cx.{v}) where
  obj := yoneda
  map := yonedaMap
  map_id := yonedaMap_id
  map_comp := yonedaMap_comp

instance : (yonedaFunctor C).Additive where
  map_add := yonedaMap_add _ _

@[simp] lemma yonedaFunctor_obj : (yonedaFunctor C).obj A = A.yoneda := rfl
@[simp] lemma yonedaFunctor_map (f : A ⟶ B) : (yonedaFunctor C).map f = yonedaMap f := rfl

@[simp] lemma yonedaMap_zero : yonedaMap (0 : A ⟶ B) = 0 := (yonedaFunctor C).map_zero A B

@[simp] lemma yonedaMap_neg (f : A ⟶ B) : yonedaMap (-f) = -yonedaMap f :=
  (yonedaFunctor C).map_neg

instance (f : A ⟶ B) [IsIso f] : IsIso (yonedaMap f) :=
  inferInstanceAs (IsIso ((yonedaFunctor C).map f))

/-! ### Generators -/

def gen (A : Cell C) (i : A.ι) (n : ℤ) : (A.yoneda.obj (op (A.X i))).E n :=
  ⟨fun j => if A.deg i + n = 0 then delta A.X i j else 0, fun j h => by
    by_cases hij : i = j
    · subst j; simp [h]
    · simp [hij]⟩

lemma gen_zero (i : A.ι) (h : A.deg i + n ≠ 0) : A.gen i n = 0 := by
  ext; simp [gen, h]

lemma val_gen (i : A.ι) (h : A.deg i + n = 0) (j) :
    (A.gen i n).val j = delta A.X i j := ite_eq_left h

lemma sum_gen (x : (A.yoneda.obj X).E n) :
    ∑ i, (act A.yoneda (x.val i)).f n (A.gen i n) = x := by
  ext j
  simp only [yoneda_val_sum, yoneda_val_act]
  rw [← comp_delta A.X x.val j]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : A.deg i + n = 0
  · rw [val_gen i hi]
  · simp [x.supp i hi]

lemma val_d_gen (i : A.ι) (hi : A.deg i + m = 0) (h : m+1=n) (j) :
    ((A.yoneda.obj _).d h (A.gen i m)).val j = A.d i j := by
  simp [yoneda_val_d, val_gen i hi, delta_comp]

lemma d_gen (i : A.ι) (h : m+1=n) :
    (A.yoneda.obj _).d h (A.gen i m) = ∑ j, (act A.yoneda (A.d i j)).f n (A.gen j n) := by
  by_cases hi : A.deg i + m = 0
  · refine (sum_gen _).symm.trans ?_
    simp_rw [val_d_gen i hi]
  · rw [gen_zero i hi, map_zero]
    symm; apply Finset.sum_eq_zero
    intro j _
    by_cases hj : A.deg j + n = 0
    · simp [A.d_deg i j (by omega)]
    · simp [gen_zero j hj]

lemma val_yonedaMap_gen (f : A ⟶ B) (i : A.ι) (hi : A.deg i + n = 0) (j) :
    (((yonedaMap f).app _).f n (A.gen i n)).val j = f.f i j := by
  simp [val_yonedaMap, val_gen i hi, delta_comp]

lemma yonedaMap_gen (f : A ⟶ B) (i : A.ι) (n : ℤ) :
    ((yonedaMap f).app _).f n (A.gen i n) =
      ∑ j, (act B.yoneda (f.f i j)).f n (B.gen j n) := by
  by_cases hi : A.deg i + n = 0
  · refine (sum_gen _).symm.trans ?_
    simp_rw [val_yonedaMap_gen f i hi]
  · rw [gen_zero i hi, map_zero]
    symm; apply Finset.sum_eq_zero
    intro j _
    by_cases hj : B.deg j + n = 0
    · simp [f.f_deg i j (by omega)]
    · simp [gen_zero j hj]

variable {P Q : Cᵒᵖ ⥤ Cx.{v}}

lemma act_trans {S T : C} (α : P ⟶ Q) (f : S ⟶ℤ T) (x : (P.obj (op T)).E n) :
    (α.app (op S)).f n ((act P f).f n x) =
      (act Q f).f n ((α.app (op T)).f n x) :=
  (act_nat_apply (Cx.NatX.ofNatTrans α) f x).symm

lemma yoneda_eval (g : A.yoneda ⟶ P) (x : (A.yoneda.obj X).E n) :
    (g.app X).f n x =
      ∑ i, (act P (x.val i)).f n ((g.app _).f n (A.gen i n)) := by
  obtain ⟨X⟩ := X
  conv => lhs; rw [← sum_gen x]
  rw [map_sum]
  simp_rw [act_trans]

lemma yoneda_hom_ext {f g : A.yoneda ⟶ P}
    (h : ∀ i n, A.deg i + n = 0 →
      (f.app _).f n (A.gen i n) = (g.app _).f n (A.gen i n)) :
    f = g := by
  ext X n x
  rw [yoneda_eval, yoneda_eval g]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : A.deg i + n = 0
  · rw [h i n hi]
  · simp [gen_zero i hi]

lemma d_app_gen (g : A.yoneda ⟶ P) (i : A.ι) (h : m+1=n) :
    (P.obj _).d h ((g.app _).f m (A.gen i m)) =
      ∑ j, (act P (A.d i j)).f n ((g.app _).f n (A.gen j n)) := by
  simp [Cx.Hom.comm, d_gen, act_trans]

section
variable (v : ∀ (i : A.ι) (n : ℤ), (P.obj (op (A.X i))).E n)
  (hv : ∀ (i : A.ι) {m n}, A.deg i + m = 0 → (h : m+1=n) →
    (P.obj _).d h (v i m) = ∑ j, (act P (A.d i j)).f n (v j n))

/-- Specify the image of each generator; inputs in wrong degrees are ignored. -/
def yonedaDesc : A.yoneda ⟶ P where
  app X :=
    { f n :=
        { toFun x := ∑ i, (act P (x.val i)).f n (v i n)
          map_zero' := by simp
          map_add' := by simp [Finset.sum_add_distrib] }
      comm {m n} h x := by
        dsimp
        rw [map_sum]
        simp_rw [yoneda_val_d]
        rw [act_mat]
        apply Finset.sum_congr rfl
        intro i _
        rw [Cx.Hom.comm]
        by_cases hi : A.deg i + m = 0
        · rw [hv i hi h]
        · simp [x.supp i hi] }
  naturality X Y f := by ext; simp

lemma yonedaDesc_f (x : (A.yoneda.obj X).E n) :
    ((yonedaDesc v hv).app X).f n x = ∑ i, (act P (x.val i)).f n (v i n) := rfl

lemma yonedaDesc_gen (i : A.ι) (hi : A.deg i + n = 0) :
    ((yonedaDesc v hv).app _).f n (A.gen i n) = v i n := by
  simp [yonedaDesc_f, val_gen i hi]

end

/-! ### Fully faithful -/

def yEntry (g : A.yoneda ⟶ B.yoneda) (i : A.ι) (j : B.ι) :
    A.X i ⟶ℤ B.X j :=
  ((g.app _).f _ (A.gen i (-A.deg i))).val j

lemma yEntry_eq (g : A.yoneda ⟶ B.yoneda) (i : A.ι) (hi : A.deg i + n = 0) (j : B.ι) :
    yEntry g i j = ((g.app _).f n (A.gen i n)).val j := by
  obtain rfl : n = -A.deg i := by omega
  rfl

def yonedaPreimage (g : A.yoneda ⟶ B.yoneda) : A ⟶ B where
  f := yEntry g
  f_deg i j _ := YChain.supp _ _ (show B.deg j + -A.deg i ≠ 0 by omega)
  comm i k := by
    let n := -A.deg i + 1
    have h := congrArg (fun v => v.val k)
      (d_app_gen g i (show -A.deg i + 1 = n from rfl))
    simp only [yoneda_val_d, yoneda_val_sum, yoneda_val_act] at h
    refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
    by_cases hj : A.deg j + n = 0
    · rw [yEntry_eq g j hj]
    · simp [A.d_deg i j (by omega)]

lemma yonedaPreimage_f (g : A.yoneda ⟶ B.yoneda) (i : A.ι)
    (hi : A.deg i + n = 0) (j : B.ι) :
    (yonedaPreimage g).f i j = ((g.app _).f n (A.gen i n)).val j :=
  yEntry_eq g i hi j

@[simp] lemma yonedaPreimage_yonedaMap (f : A ⟶ B) :
    yonedaPreimage (yonedaMap f) = f :=
  Hom.ext fun i j => val_yonedaMap_gen f i (add_neg_cancel _) j

@[simp] lemma yonedaMap_yonedaPreimage (g : A.yoneda ⟶ B.yoneda) :
    yonedaMap (yonedaPreimage g) = g :=
  yoneda_hom_ext fun i _ hi => yoneda_ext fun j => by
    rw [val_yonedaMap_gen _ i hi, yonedaPreimage_f g i hi]

lemma yonedaMap_injective : Function.Injective (yonedaMap (A := A) (B := B)) :=
  Function.LeftInverse.injective yonedaPreimage_yonedaMap

lemma yonedaMap_surjective : Function.Surjective (yonedaMap (A := A) (B := B)) :=
  Function.RightInverse.surjective yonedaMap_yonedaPreimage

instance : (yonedaFunctor C).Full where
  map_surjective := yonedaMap_surjective

instance : (yonedaFunctor C).Faithful where
  map_injective h := yonedaMap_injective h

/-! ### Maps equal cocycles -/

def ySign (n : ℤ) : ℤ := Cx.sign (n*(n+1)/2)

@[simp] lemma ySign_zero : ySign 0 = 1 := Cx.sign_zero

@[simp] lemma ySign_mul_self (n : ℤ) : ySign n * ySign n = 1 :=
  Cx.sign_mul_self _

@[simp] lemma ySign_twice {M : Type*} [AddCommGroup M] (n : ℤ) (x : M) :
    ySign n • ySign n • x = x := by
  rw [← mul_smul, ySign_mul_self, one_smul]

lemma ySign_step {a : ℤ} (ha : a + m = 0) (h : m+1=n) :
    Cx.sign a * ySign m = -ySign n := by
  obtain rfl : a = -m := by omega
  subst n
  have : (m+1)*(m+1+1)/2 = m*(m+1)/2 + (m+1) := by
    have : (m+1)*(m+1+1) = m*(m+1) + 2*(m+1) := by rw [add_mul, one_mul, mul_add]; omega
    omega
  simp [ySign, this, Cx.sign_add, mul_comm (Cx.sign m)]

def yonedaCochain (g : A.yoneda ⟶ P) : (A.coh P).E 0 :=
  ⟨fun i n => ySign n • (g.app _).f n (A.gen i n),
    fun i _ h => by simp [gen_zero i h]⟩

lemma val_yonedaCochain (g : A.yoneda ⟶ P) (i n) :
    (yonedaCochain g).val i n = ySign n • (g.app _).f n (A.gen i n) := rfl

lemma yonedaCycle (g : A.yoneda ⟶ P) : (A.coh P).Cycle (yonedaCochain g) := by
  rw [Cx.cycle_iff (show (0:ℤ)+1 = 1 by rfl)]
  ext i n
  rw [val_zero]
  by_cases hi : A.deg i + n = 1
  · rw [val_d]
    simp only [val_yonedaCochain, map_zsmul, ← Finset.smul_sum, ← mul_smul, d_app_gen]
    rw [ySign_step (by omega) (sub_add_cancel n 1), neg_smul, add_neg_cancel]
  · exact Cochain.supp _ i n hi

def yonedaLift (x : (A.coh P).E 0) (hx : (A.coh P).Cycle x) : A.yoneda ⟶ P :=
  yonedaDesc (fun i n => ySign n • x.val i n) (by
    intro i m n hi h
    rw [map_zsmul]
    simp_rw [map_zsmul]
    rw [← Finset.smul_sum]
    have hh := congrArg (fun y => y.val i n)
      ((Cx.cycle_iff (show (0:ℤ)+1 = 1 by rfl) x).mp hx)
    rw [val_d' _ x i h, val_zero, add_eq_zero_iff_eq_neg] at hh
    rw [hh, smul_neg, ← mul_smul, ← neg_smul, ← neg_mul, ← ySign_step hi h,
      mul_comm _ (ySign m), mul_assoc, Cx.sign_mul_self, mul_one])

lemma yonedaLift_gen (x : (A.coh P).E 0) (hx) (i n) :
    ((yonedaLift x hx).app _).f n (A.gen i n) = ySign n • x.val i n := by
  by_cases hi : A.deg i + n = 0
  · rw [yonedaLift, yonedaDesc_gen _ _ i hi]
  · simp [gen_zero i hi, x.supp i n hi]

@[simp] lemma yonedaCochain_yonedaLift (x : (A.coh P).E 0) (hx) :
    yonedaCochain (yonedaLift x hx) = x :=
  coh_ext fun i n => by rw [val_yonedaCochain, yonedaLift_gen, ySign_twice]

@[simp] lemma yonedaLift_yonedaCochain (g : A.yoneda ⟶ P) (h) :
    yonedaLift (yonedaCochain g) h = g :=
  yoneda_hom_ext fun i _ _ => by rw [yonedaLift_gen, val_yonedaCochain, ySign_twice]

@[simp] lemma yonedaCochain_add (g k : A.yoneda ⟶ P) :
    yonedaCochain (g+k) = yonedaCochain g + yonedaCochain k := by
  ext; simp [val_yonedaCochain, smul_add]

variable (A P) in
def yonedaEquiv : (A.yoneda ⟶ P) ≃+ (A.coh P).cycles 0 where
  toFun g := ⟨yonedaCochain g, yonedaCycle g⟩
  invFun x := yonedaLift x.val x.prop
  left_inv g := yonedaLift_yonedaCochain g _
  right_inv _ := Subtype.ext (yonedaCochain_yonedaLift _ _)
  map_add' _ _ := Subtype.ext (yonedaCochain_add _ _)

@[simp] lemma yonedaEquiv_val (g : A.yoneda ⟶ P) :
    (A.yonedaEquiv P g).val = yonedaCochain g := rfl

lemma yonedaCochain_injective : Function.Injective (yonedaCochain (A := A) (P := P)) :=
  fun _ _ h => (A.yonedaEquiv P).injective (Subtype.ext h)

lemma yonedaCochain_comp (g : A.yoneda ⟶ P) (α : P ⟶ Q) :
    yonedaCochain (g ≫ α) = (A.cohTrans α).f 0 (yonedaCochain g) := by
  ext; simp [val_yonedaCochain, val_cohTrans]

lemma yonedaCochain_pre (f : A ⟶ B) (g : B.yoneda ⟶ P) :
    yonedaCochain (yonedaMap f ≫ g) = (pull P f).f 0 (yonedaCochain g) := by
  ext; simp [val_yonedaCochain, val_pull, yonedaMap_gen, act_trans, Finset.smul_sum]

def yonedaCl : (A.yoneda ⟶ P) →+ (A.coh P).H 0 :=
  ((A.coh P).cyclesCl 0).comp (A.yonedaEquiv P)

lemma yonedaCl_apply (g : A.yoneda ⟶ P) :
    yonedaCl g = (A.coh P).cl (yonedaCochain g) :=
  Cx.cyclesCl_apply (A.yonedaEquiv P g)

@[simp] lemma yonedaCl_yonedaLift (x : (A.coh P).E 0) (hx) :
    yonedaCl (yonedaLift x hx) = (A.coh P).cl x := by simp [yonedaCl_apply]

lemma yonedaCl_surjective : Function.Surjective (yonedaCl (A := A) (P := P)) := by
  intro x
  obtain ⟨y,hy,rfl⟩ := Cx.cl_surj x
  exact ⟨_, yonedaCl_yonedaLift y hy⟩

lemma yonedaCl_comp (g : A.yoneda ⟶ P) (α : P ⟶ Q) :
    yonedaCl (g ≫ α) = (A.cohTrans α).H 0 (yonedaCl g) := by
  rw [yonedaCl_apply, yonedaCl_apply, Cx.Hom.H_cl _ (yonedaCycle g), yonedaCochain_comp]

lemma yonedaCl_pre (f : A ⟶ B) (g : B.yoneda ⟶ P) :
    yonedaCl (yonedaMap f ≫ g) = (pull P f).H 0 (yonedaCl g) := by
  rw [yonedaCl_apply, yonedaCl_apply, Cx.Hom.H_cl _ (yonedaCycle g), yonedaCochain_pre]

def yonedaUnit (A : Cell C) : (A.coh A.yoneda).H 0 :=
  yonedaCl (𝟙 A.yoneda)

lemma cohTrans_yonedaUnit (g : A.yoneda ⟶ P) :
    (A.cohTrans g).H 0 A.yonedaUnit = yonedaCl g := by
  rw [yonedaUnit, ← yonedaCl_comp, Category.id_comp]

lemma pull_yonedaUnit (f : A ⟶ B) :
    (pull B.yoneda f).H 0 B.yonedaUnit = yonedaCl (yonedaMap f) := by
  rw [yonedaUnit, ← yonedaCl_pre, Category.comp_id]

end OAI.NumberTheory.Transcendence.Cell
