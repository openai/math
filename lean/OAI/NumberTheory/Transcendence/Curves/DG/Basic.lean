module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Basic

/-!
# DG calculus for cells

Matrix calculus for cells. `Mat A B`: rectangular matrices; `Mat.Degree`
(homological degree). Composition notation `f ≫ₘ g`. Koszul signs are
expressed using `f.ε n` (multiplies degree `d` part by `(-1)^(d*n)`).
In particular, the differential of an arbitrary matrix is
`f.bd = f≫ₘd - d≫ₘ(f.ε 1)`, and satisfies a Leibniz rule.

A cell homomorphism identifying with degree-zero cycles via `Hom.mat`.
We define `Cell.Homotopic` on such homomorphisms. We also define
DG functors `DGF`, whose input maps take all matrices, not just
homogeneous ones.

These are tools e.g. to construct exact functors of cells, totalizations,
convolve cones, etc.
-/

@[expose] public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Transcendence.Cell

universe v u
variable {C : Type u} [Category.{v} C] {A B D E : Cell C}

/-- A matrix without support or equations. -/
structure Mat (A B : Cell C) where
  f (i : A.ι) (j : B.ι) : A.X i ⟶ℤ B.X j

namespace Mat

@[simp] lemma mk_f (m : Mat A B) : mk m.f = m := rfl
@[ext] lemma ext {m n : Mat A B} (h : ∀ i j, m.f i j = n.f i j) : m = n := by
  exact congrArg mk (funext fun i => funext (h i))

instance : Zero (Mat A B) := ⟨⟨0⟩⟩
instance : Add (Mat A B) := ⟨fun m n => ⟨m.f + n.f⟩⟩
instance : Neg (Mat A B) := ⟨fun m => ⟨-m.f⟩⟩
instance : Sub (Mat A B) := ⟨fun m n => ⟨m.f - n.f⟩⟩
instance : SMul ℕ (Mat A B) := ⟨fun n m => ⟨n • m.f⟩⟩
instance : SMul ℤ (Mat A B) := ⟨fun n m => ⟨n • m.f⟩⟩

instance : AddCommGroup (Mat A B) :=
  Function.Injective.addCommGroup f (fun _ _ h => congrArg mk h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_f (i j) : (0 : Mat A B).f i j = 0 := rfl
@[simp] lemma add_f (a b : Mat A B) (i j) : (a+b).f i j = a.f i j + b.f i j := rfl
@[simp] lemma neg_f (a : Mat A B) (i j) : (-a).f i j = -a.f i j := rfl
@[simp] lemma sub_f (a b : Mat A B) (i j) : (a-b).f i j = a.f i j - b.f i j := rfl
@[simp] lemma zsmul_f (a : Mat A B) (n : ℤ) (i j) : (n • a).f i j = n • a.f i j := rfl
@[simp] lemma nsmul_f (a : Mat A B) (n : ℕ) (i j) : (n • a).f i j = n • a.f i j := rfl

@[simp] lemma sum_f {ι : Type*} (s : Finset ι) (m : ι → Mat A B) (i j) :
    (∑ k ∈ s, m k).f i j = ∑ k ∈ s, (m k).f i j :=
  map_sum (show Mat A B →+ (A.X i ⟶ℤ B.X j) from
    ⟨⟨fun a => a.f i j, rfl⟩, fun _ _ => rfl⟩) m s

def comp (f : Mat A B) (g : Mat B D) : Mat A D :=
  ⟨fun i k => ∑ j, ZArrow.comp (f.f i j) (g.f j k)⟩

end Mat

@[inherit_doc Mat.comp] scoped infixr:80 " ≫ₘ " => Mat.comp

namespace Mat

lemma comp_f (f : Mat A B) (g : Mat B D) (i k) :
    (f ≫ₘ g).f i k = ∑ j, ZArrow.comp (f.f i j) (g.f j k) := rfl

@[simp] lemma assoc (f : Mat A B) (g : Mat B D) (h : Mat D E) :
    (f ≫ₘ g) ≫ₘ h = f ≫ₘ g ≫ₘ h :=
  ext fun _ _ => ZArrow.massoc ..

def compAdd : Mat A B →+ Mat B D →+ Mat A D :=
  Cx.biAdd comp (by intros; ext; simp [comp_f, Finset.sum_add_distrib])
    (by intros; ext; simp [comp_f, Finset.sum_add_distrib])

@[simp] lemma zero_comp (h : Mat B D) :
    (0 : Mat A B) ≫ₘ h = 0 :=
  map_zero (compAdd.flip h)

@[simp] lemma add_comp (h : Mat B D) (f g : Mat A B) :
    (f + g) ≫ₘ h = f ≫ₘ h + g ≫ₘ h :=
  map_add (compAdd.flip h) f g

@[simp] lemma neg_comp (h : Mat B D) (f : Mat A B) :
    (-f) ≫ₘ h = -(f ≫ₘ h) :=
  map_neg (compAdd.flip h) f

@[simp] lemma sub_comp (h : Mat B D) (f g : Mat A B) :
    (f - g) ≫ₘ h = f ≫ₘ h - g ≫ₘ h :=
  map_sub (compAdd.flip h) f g

@[simp] lemma zsmul_comp (h : Mat B D) (z : ℤ) (f : Mat A B) :
    (z • f) ≫ₘ h = z • (f ≫ₘ h) :=
  map_zsmul (compAdd.flip h) z f

@[simp] lemma nsmul_comp (h : Mat B D) (z : ℕ) (f : Mat A B) :
    (z • f) ≫ₘ h = z • (f ≫ₘ h) :=
  map_nsmul (compAdd.flip h) z f

lemma sum_comp (h : Mat B D) {ι : Type*} (s : Finset ι) (g : ι → (Mat A B)) :
    (∑ j ∈ s, g j) ≫ₘ h = ∑ j ∈ s, (g j) ≫ₘ h :=
  map_sum (compAdd.flip h) g s

@[simp] lemma comp_zero (h : Mat A B) :
    h ≫ₘ (0 : Mat B D) = 0 :=
  map_zero (compAdd h)

@[simp] lemma comp_add (h : Mat A B) (f g : Mat B D) :
    h ≫ₘ (f + g) = h ≫ₘ f + h ≫ₘ g :=
  map_add (compAdd h) f g

@[simp] lemma comp_neg (h : Mat A B) (f : Mat B D) :
    h ≫ₘ (-f) = -(h ≫ₘ f) :=
  map_neg (compAdd h) f

@[simp] lemma comp_sub (h : Mat A B) (f g : Mat B D) :
    h ≫ₘ (f - g) = h ≫ₘ f - h ≫ₘ g :=
  map_sub (compAdd h) f g

@[simp] lemma comp_zsmul (h : Mat A B) (z : ℤ) (f : Mat B D) :
    h ≫ₘ (z • f) = z • (h ≫ₘ f) :=
  map_zsmul (compAdd h) z f

@[simp] lemma comp_nsmul (h : Mat A B) (z : ℕ) (f : Mat B D) :
    h ≫ₘ (z • f) = z • (h ≫ₘ f) :=
  map_nsmul (compAdd h) z f

lemma comp_sum (h : Mat A B) {ι : Type*} (s : Finset ι) (g : ι → (Mat B D)) :
    h ≫ₘ (∑ j ∈ s, g j) = ∑ j ∈ s, h ≫ₘ (g j) :=
  map_sum (compAdd h) g s

def ident (A : Cell C) : Mat A A := ⟨ZArrow.delta _⟩

@[simp] lemma ident_f (A : Cell C) (i j) : (ident A).f i j = ZArrow.delta A.X i j := rfl

@[simp] lemma ident_comp (m : Mat A B) : ident A ≫ₘ m = m :=
  ext fun _ _ => ZArrow.delta_comp ..

@[simp] lemma comp_ident (m : Mat A B) : m ≫ₘ ident B = m :=
  ext fun _ _ => ZArrow.comp_delta ..

variable {m n l : ℤ} {f g : Mat A B}

def Degree (f : Mat A B) (n : ℤ) : Prop :=
  ∀ i j, B.deg j - A.deg i ≠ n → f.f i j = 0

lemma Degree.of_eq (h : f.Degree n) (e : n = l) : f.Degree l := e ▸ h

@[simp] lemma degree_zero : (0 : Mat A B).Degree n := fun _ _ _ => rfl

lemma Degree.add (h : f.Degree n) (k : g.Degree n) : (f+g).Degree n :=
  fun i j u => by simp [h i j u, k i j u]

lemma Degree.neg (h : f.Degree n) : (-f).Degree n :=
  fun i j u => by simp [h i j u]

lemma Degree.sub (h : f.Degree n) (k : g.Degree n) : (f-g).Degree n :=
  fun i j u => by simp [h i j u, k i j u]

lemma Degree.zsmul (h : f.Degree n) (z : ℤ) : (z • f).Degree n :=
  fun i j u => by simp [h i j u]

lemma degree_sum {ι : Type*} {s : Finset ι} {m : ι → Mat A B}
    (h : ∀ i ∈ s, (m i).Degree n) : (∑ i ∈ s, m i).Degree n := by
  intro i j u; rw [sum_f]
  exact Finset.sum_eq_zero fun k hk => h k hk i j u

@[simp] lemma degree_ident : (ident A).Degree 0 := by
  intro i j u
  exact ZArrow.delta_of_ne _ (by rintro rfl; exact u (sub_self _))

lemma Degree.comp {g : Mat B D} (h : f.Degree m) (k : g.Degree n) :
    (f ≫ₘ g).Degree (m+n) := by
  intro i t u
  apply Finset.sum_eq_zero
  intro j _
  by_cases v : B.deg j - A.deg i = m
  · simp [k j t (by omega)]
  · simp [h i j v]

lemma Degree.comp₀ {g : Mat B D} (h : f.Degree 0) (k : g.Degree 0) :
    (f ≫ₘ g).Degree 0 := h.comp k

def ε (f : Mat A B) (n : ℤ) : Mat A B :=
  ⟨fun i j => Cx.sign ((B.deg j - A.deg i)*n) • f.f i j⟩

@[simp] lemma ε_f (f : Mat A B) (n : ℤ) (i j) :
    (f.ε n).f i j = Cx.sign ((B.deg j - A.deg i)*n) • f.f i j := rfl

def εAdd (n : ℤ) : Mat A B →+ Mat A B where
  toFun f := f.ε n
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [smul_add]

@[simp] lemma zero_ε (n : ℤ) :
    (0 : Mat A B).ε n = 0 :=
  map_zero (εAdd n)

@[simp] lemma add_ε (n : ℤ) (f g : Mat A B) :
    (f + g).ε n = f.ε n + g.ε n :=
  map_add (εAdd n) f g

@[simp] lemma neg_ε (n : ℤ) (f : Mat A B) :
    (-f).ε n = -(f.ε n) :=
  map_neg (εAdd n) f

@[simp] lemma sub_ε (n : ℤ) (f g : Mat A B) :
    (f - g).ε n = f.ε n - g.ε n :=
  map_sub (εAdd n) f g

@[simp] lemma zsmul_ε (n : ℤ) (z : ℤ) (f : Mat A B) :
    (z • f).ε n = z • (f.ε n) :=
  map_zsmul (εAdd n) z f

@[simp] lemma nsmul_ε (n : ℤ) (z : ℕ) (f : Mat A B) :
    (z • f).ε n = z • (f.ε n) :=
  map_nsmul (εAdd n) z f

lemma sum_ε (n : ℤ) {ι : Type*} (s : Finset ι) (g : ι → (Mat A B)) :
    (∑ j ∈ s, g j).ε n = ∑ j ∈ s, (g j).ε n :=
  map_sum (εAdd n) g s

@[simp] lemma ε_zero (f : Mat A B) : f.ε 0 = f := by ext; simp

lemma ε_add (f : Mat A B) (n l : ℤ) : f.ε (n+l) = (f.ε n).ε l := by
  rw [add_comm]; ext; simp [mul_add, Cx.sign_add, ← mul_smul]

@[simp] lemma ε_neg (f : Mat A B) (n : ℤ) : f.ε (-n) = f.ε n := by ext; simp

@[simp] lemma ε_self (f : Mat A B) (n : ℤ) : (f.ε n).ε n = f := by ext; simp

lemma ε_comm (f : Mat A B) (n l : ℤ) : (f.ε n).ε l = (f.ε l).ε n := by
  rw [← ε_add, ← ε_add, add_comm]

@[simp] lemma comp_ε (f : Mat A B) (g : Mat B D) (n : ℤ) :
    (f ≫ₘ g).ε n = f.ε n ≫ₘ g.ε n := by
  ext i k
  simp only [ε_f, comp_f, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [ZArrow.zsmul_comp, ZArrow.comp_zsmul, ← mul_smul, ← Cx.sign_add, ← add_mul,
    show B.deg j - A.deg i + (D.deg k - B.deg j) = D.deg k - A.deg i by omega]

lemma Degree.ε (h : f.Degree m) (n : ℤ) : (f.ε n).Degree m :=
  fun i j u => by simp [h i j u]

lemma Degree.ε_eq (h : f.Degree m) (n : ℤ) : f.ε n = Cx.sign (m*n) • f := by
  ext i j
  by_cases v : B.deg j - A.deg i = m
  · simp [v]
  · simp [h i j v]

lemma Degree.ε_eq_self (h : f.Degree 0) (n : ℤ) : f.ε n = f := by simp [h.ε_eq]

@[simp] lemma ident_ε (A : Cell C) (n : ℤ) : (ident A).ε n = ident A :=
  degree_ident.ε_eq_self n

end Mat
def differential (A : Cell C) : Mat A A := ⟨A.d⟩

@[simp] lemma differential_f (i j) : A.differential.f i j = A.d i j := rfl

lemma degree_differential (A : Cell C) : A.differential.Degree (-1) :=
  fun i j _ => A.d_deg i j (by omega)

@[simp] lemma differential_ε (A : Cell C) (n : ℤ) : A.differential.ε n =
    Cx.sign n • A.differential := by simp [(degree_differential A).ε_eq]

@[simp] lemma differential_comp (A : Cell C) : A.differential ≫ₘ A.differential = 0 :=
  Mat.ext (A.dd)

namespace Mat

def bd (f : Mat A B) : Mat A B := f ≫ₘ B.differential - A.differential ≫ₘ f.ε 1

def bdAdd : Mat A B →+ Mat A B where
  toFun := bd
  map_zero' := by simp [bd]
  map_add' := by intros; simp [bd, add_sub_add_comm]

@[simp] lemma zero_bd :
    (0 : Mat A B).bd = 0 :=
  map_zero bdAdd

@[simp] lemma add_bd (f g : Mat A B) :
    (f + g).bd = f.bd + g.bd :=
  map_add bdAdd f g

@[simp] lemma neg_bd (f : Mat A B) :
    (-f).bd = -(f.bd) :=
  map_neg bdAdd f

@[simp] lemma sub_bd (f g : Mat A B) :
    (f - g).bd = f.bd - g.bd :=
  map_sub bdAdd f g

@[simp] lemma zsmul_bd (z : ℤ) (f : Mat A B) :
    (z • f).bd = z • (f.bd) :=
  map_zsmul bdAdd z f

@[simp] lemma nsmul_bd (z : ℕ) (f : Mat A B) :
    (z • f).bd = z • (f.bd) :=
  map_nsmul bdAdd z f

lemma sum_bd {ι : Type*} (s : Finset ι) (g : ι → (Mat A B)) :
    (∑ j ∈ s, g j).bd = ∑ j ∈ s, (g j).bd :=
  map_sum bdAdd g s


@[simp] lemma bd_ident (A : Cell C) : (ident A).bd = 0 := by simp [bd]

@[simp] lemma bd_bd (f : Mat A B) : f.bd.bd = 0 := by
  simp [bd]
  rw [← assoc A.differential A.differential, differential_comp]
  simp

lemma comp_bd (f : Mat A B) (g : Mat B D) :
    (f ≫ₘ g).bd = f ≫ₘ g.bd + f.bd ≫ₘ g.ε 1 := by
  simp only [bd, comp_ε, assoc, comp_sub, sub_comp]
  rw [sub_add_sub_cancel]

lemma comp_bd' (f : Mat A B) (g : Mat B D) :
    f ≫ₘ g.bd = (f ≫ₘ g).bd - f.bd ≫ₘ g.ε 1 := by rw [comp_bd, add_sub_cancel_right]

lemma ε_bd (f : Mat A B) (n : ℤ) : (f.ε n).bd = Cx.sign n • f.bd.ε n := by
  simp [bd, ε_comm f n 1, smul_sub]

variable {f : Mat A B} {n : ℤ}

lemma Degree.bd (h : f.Degree n) : f.bd.Degree (n-1) :=
  (h.comp (degree_differential B)).sub <|
    ((degree_differential A).comp (h.ε 1)).of_eq (by omega)

end Mat

namespace Hom

def mat (f : A ⟶ B) : Mat A B := ⟨f.f⟩

@[simp] lemma mat_f (f : A ⟶ B) (i j) : f.mat.f i j = f.f i j := rfl

lemma mat_injective : Function.Injective (mat : (A ⟶ B) → Mat A B) :=
  fun _ _ h => Hom.f_injective (congrArg Mat.f h)

@[simp] lemma mat_inj {f g : A ⟶ B} : f.mat = g.mat ↔ f = g := mat_injective.eq_iff

def matAdd : (A ⟶ B) →+ Mat A B := ⟨⟨mat, rfl⟩, fun _ _ => rfl⟩

@[simp] lemma zero_mat :
    (0 : A ⟶ B).mat = 0 :=
  map_zero matAdd

@[simp] lemma add_mat (f g : A ⟶ B) :
    (f + g).mat = f.mat + g.mat :=
  map_add matAdd f g

@[simp] lemma neg_mat (f : A ⟶ B) :
    (-f).mat = -(f.mat) :=
  map_neg matAdd f

@[simp] lemma sub_mat (f g : A ⟶ B) :
    (f - g).mat = f.mat - g.mat :=
  map_sub matAdd f g

@[simp] lemma zsmul_mat (z : ℤ) (f : A ⟶ B) :
    (z • f).mat = z • (f.mat) :=
  map_zsmul matAdd z f

@[simp] lemma nsmul_mat (z : ℕ) (f : A ⟶ B) :
    (z • f).mat = z • (f.mat) :=
  map_nsmul matAdd z f

lemma sum_mat {ι : Type*} (s : Finset ι) (g : ι → (A ⟶ B)) :
    (∑ j ∈ s, g j).mat = ∑ j ∈ s, (g j).mat :=
  map_sum matAdd g s


@[simp] lemma id_mat (A : Cell C) : (𝟙 A : A ⟶ A).mat = Mat.ident A := rfl
@[simp] lemma comp_mat (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).mat = f.mat ≫ₘ g.mat := rfl

@[simp] lemma degree_mat (f : A ⟶ B) : f.mat.Degree 0 :=
  fun i j _ => f.f_deg i j (by omega)

@[simp] lemma mat_ε (f : A ⟶ B) (n : ℤ) : f.mat.ε n = f.mat :=
  f.degree_mat.ε_eq_self n

@[simp] lemma mat_bd (f : A ⟶ B) : f.mat.bd = 0 := by
  rw [Mat.bd, mat_ε, sub_eq_zero]
  exact Mat.ext f.comm

end Hom

def Mat.hom (m : Mat A B) (deg : m.Degree 0) (h : m.bd = 0) : A ⟶ B where
  f := m.f
  f_deg i j _ := deg i j (by omega)
  comm i k := by
    rw [Mat.bd, deg.ε_eq_self, sub_eq_zero] at h
    exact congrArg (fun x => x.f i k) h

@[simp] lemma Mat.hom_mat (m : Mat A B) (deg : m.Degree 0) (h : m.bd = 0) :
    (m.hom deg h).mat = m := rfl

def Homotopic (f g : A ⟶ B) : Prop :=
  ∃ m : Mat A B, m.Degree 1 ∧ m.bd = f.mat - g.mat

namespace Homotopic

variable {f f' f'' : A ⟶ B}

@[refl, simp] lemma refl (f : A ⟶ B) : Homotopic f f :=
  ⟨0, by simp⟩

@[symm] lemma symm : Homotopic f f' → Homotopic f' f
  | ⟨m,d,h⟩ => ⟨-m, d.neg, by simp [h]⟩

@[trans] lemma trans : Homotopic f f' → Homotopic f' f'' → Homotopic f f''
  | ⟨m,d,h⟩, ⟨n,e,k⟩ => ⟨m+n, d.add e, by simp [h, k]⟩

lemma comp_right (g : B ⟶ D) : Homotopic f f' → Homotopic (f ≫ g) (f' ≫ g)
  | ⟨m,d,h⟩ => ⟨m ≫ₘ g.mat, d.comp g.degree_mat, by simp [Mat.comp_bd, h]⟩

lemma comp_left (g : D ⟶ A) : Homotopic f f' → Homotopic (g ≫ f) (g ≫ f')
  | ⟨m,d,h⟩ => ⟨g.mat ≫ₘ m, g.degree_mat.comp d, by simp [Mat.comp_bd, h]⟩

lemma comp {g g' : B ⟶ D} (h : Homotopic f f') (k : Homotopic g g') :
    Homotopic (f ≫ g) (f' ≫ g') :=
  (h.comp_right g).trans (k.comp_left f')

lemma add {g g' : A ⟶ B} : Homotopic f f' → Homotopic g g' → Homotopic (f+g) (f'+g')
  | ⟨m,d,h⟩, ⟨n,e,k⟩ => ⟨m+n, d.add e, by simp [h, k, add_sub_add_comm]⟩

lemma sub_zero_iff : Homotopic (f-f') 0 ↔ Homotopic f f' := by
  simp [Homotopic]

end Homotopic

section DGF

variable {C' C'' : Type*} [Category* C'] [Category* C'']

/-- A DG functor. Since cell Hom matrices are finite sums of homogeneous
parts, we require laws on all matrices directly. -/
structure DGF (C : Type*) (C' : Type*) [Category* C] [Category* C'] where
  obj : Cell C → Cell C'
  map {A B : Cell C} : Mat A B → Mat (obj A) (obj B)
  degree {A B : Cell C} {n : ℤ} {f : Mat A B} : f.Degree n → (map f).Degree n
  map_ident (A : Cell C) : map (Mat.ident A) = Mat.ident (obj A)
  map_comp {A B D : Cell C} (f : Mat A B) (g : Mat B D) : map (f ≫ₘ g) = map f ≫ₘ map g
  map_add {A B : Cell C} (f g : Mat A B) : map (f + g) = map f + map g
  map_bd {A B : Cell C} (f : Mat A B) : map f.bd = (map f).bd

namespace DGF

attribute [simp] map_ident map_comp map_add map_bd
variable (F G : DGF C C')

@[simp] lemma map_zero : F.map (0 : Mat A B) = 0 := by
  simpa using (F.map_add (0 : Mat A B) 0).symm

def mapAdd : Mat A B →+ Mat (F.obj A) (F.obj B) :=
  ⟨⟨F.map, F.map_zero⟩, F.map_add⟩

@[simp] lemma map_neg (f : Mat A B) : F.map (-f) = -F.map f :=
  _root_.map_neg F.mapAdd f

@[simp] lemma map_sub (f g : Mat A B) : F.map (f-g) = F.map f - F.map g :=
  _root_.map_sub F.mapAdd f g

@[simp] lemma map_zsmul (z : ℤ) (f : Mat A B) : F.map (z • f) = z • F.map f :=
  _root_.map_zsmul F.mapAdd z f

@[simp] lemma map_nsmul (z : ℕ) (f : Mat A B) : F.map (z • f) = z • F.map f :=
  _root_.map_nsmul F.mapAdd z f

lemma map_sum {ι : Type*} (s : Finset ι) (f : ι → Mat A B) :
    F.map (∑ i ∈ s, f i) = ∑ i ∈ s, F.map (f i) :=
  _root_.map_sum F.mapAdd f s

end DGF

@[elab_as_elim] lemma Mat.by_degree {P : Mat A B → Prop}
    (add : ∀ x y, P x → P y → P (x+y)) (homog : ∀ x n, Degree x n → P x) (m : Mat A B) : P m := by
  let h (p : A.ι × B.ι) := B.deg p.2 - A.deg p.1
  let s := Finset.univ.image h
  let x (n : ℤ) : Mat A B := ⟨fun i j => if h (i,j) = n then m.f i j else 0⟩
  have e : m = ∑ n ∈ s, x n := by
    ext i j
    have : h (i,j) ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp [x, this]
  rw [e]
  apply Finset.sum_induction _ P add (homog 0 0 (by simp))
  intro n _; exact homog _ n (fun i j h => ite_eq_right h)

namespace DGF

variable (F : DGF C C')

@[simp] lemma map_ε (f : Mat A B) (n : ℤ) :
    F.map (f.ε n) = (F.map f).ε n := by
  induction f using Mat.by_degree with
  | add x y h k => simp [h,k]
  | homog x i d => simp [d.ε_eq, (F.degree d).ε_eq]

def mapHom (f : A ⟶ B) : F.obj A ⟶ F.obj B :=
  (F.map f.mat).hom (F.degree f.degree_mat) (by rw [← F.map_bd]; simp)

@[simp] lemma mapHom_mat (f : A ⟶ B) : (F.mapHom f).mat = F.map f.mat := rfl

@[simp] lemma mapHom_id (A : Cell C) : F.mapHom (𝟙 A) = 𝟙 _ :=
  Hom.mat_injective (by simp)

@[simp] lemma mapHom_comp (f : A ⟶ B) (g : B ⟶ D) :
    F.mapHom (f ≫ g) = F.mapHom f ≫ F.mapHom g :=
  Hom.mat_injective (by simp)

@[simp] lemma mapHom_add (f g : A ⟶ B) :
    F.mapHom (f+g) = F.mapHom f + F.mapHom g :=
  Hom.mat_injective (by simp)

@[simp] lemma mapHom_zero : F.mapHom (0 : A ⟶ B) = 0 :=
  Hom.mat_injective (by simp)

@[implicit_reducible] def functor : Cell C ⥤ Cell C' where
  obj := F.obj
  map := F.mapHom
  map_id := F.mapHom_id
  map_comp := F.mapHom_comp

@[simp] lemma functor_obj (A : Cell C) : F.functor.obj A = F.obj A := rfl
@[simp] lemma functor_map (f : A ⟶ B) : F.functor.map f = F.mapHom f := rfl

lemma homotopic {f g : A ⟶ B} : Homotopic f g → Homotopic (F.mapHom f) (F.mapHom g)
  | ⟨m,d,h⟩ => ⟨F.map m, F.degree d, by rw [← F.map_bd, h]; simp⟩

@[implicit_reducible] def id (C : Type*) [Category* C] : DGF C C where
  obj A := A
  map m := m
  degree h := h
  map_ident _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_bd _ := rfl

@[simp] lemma id_obj (A : Cell C) : (id C).obj A = A := rfl
@[simp] lemma id_map (m : Mat A B) : (id C).map m = m := rfl
@[simp] lemma id_mapHom (f : A ⟶ B) : (id C).mapHom f = f := rfl

variable (G : DGF C' C'')

@[implicit_reducible] def comp : DGF C C'' where
  obj A := G.obj (F.obj A)
  map m := G.map (F.map m)
  degree h := G.degree (F.degree h)
  map_ident _ := by simp
  map_comp _ _ := by simp
  map_add _ _ := by simp
  map_bd _ := by simp

@[simp] lemma comp_obj (A : Cell C) : (F.comp G).obj A = G.obj (F.obj A) := rfl
@[simp] lemma comp_map (m : Mat A B) : (F.comp G).map m = G.map (F.map m) := rfl
@[simp] lemma comp_mapHom (f : A ⟶ B) :
    (F.comp G).mapHom f = G.mapHom (F.mapHom f) := rfl

/-- A family is DG-natural. -/
def Natural (F G : DGF C C') (α : ∀ X, F.obj X ⟶ G.obj X) : Prop :=
  ∀ {X Y} (f : Mat X Y), F.map f ≫ₘ (α Y).mat = (α X).mat ≫ₘ G.map f

namespace Natural
variable {F G H : DGF C C'} {α β : ∀ X, F.obj X ⟶ G.obj X}

lemma comm (h : Natural F G α) (f : A ⟶ B) :
    F.mapHom f ≫ α B = α A ≫ G.mapHom f :=
  Hom.mat_injective (h _)

lemma id : Natural F F (fun _ => 𝟙 _) := by intro _ _ _; simp

lemma add (h : Natural F G α) (k : Natural F G β) :
    Natural F G (fun X => α X + β X) := by intro _ _ m; simp [h m, k m]

lemma neg (h : Natural F G α) : Natural F G (fun X => -α X) := by intro _ _ m; simp [h m]

lemma sub (h : Natural F G α) (k : Natural F G β) :
    Natural F G (fun X => α X - β X) := by intro _ _ m; simp [h m, k m]

lemma zsmul (h : Natural F G α) (n : ℤ) :
    Natural F G (fun X => n • α X) := by intro _ _ m; simp [h m]

lemma comp {γ : ∀ X, G.obj X ⟶ H.obj X}
    (h : Natural F G α) (k : Natural G H γ) :
    Natural F H (fun X => α X ≫ γ X) := by
  intro _ _ m
  simp only [Hom.comp_mat]
  rw [← Mat.assoc, h m, Mat.assoc, k m, Mat.assoc]

lemma whiskerLeft (h : Natural F G α) (P : DGF C'' C) :
    Natural (P.comp F) (P.comp G) (fun X => α (P.obj X)) :=
  fun _ => h _

lemma whiskerRight (h : Natural F G α) (P : DGF C' C'') :
    Natural (F.comp P) (G.comp P) (fun X => P.mapHom (α X)) := by
  intro _ _ m
  simpa using congrArg P.map (h m)

end Natural
end DGF

end DGF

end OAI.NumberTheory.Transcendence.Cell
