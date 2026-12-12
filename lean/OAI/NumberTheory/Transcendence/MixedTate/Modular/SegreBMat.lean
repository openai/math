module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Site
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableBlocks
public import Mathlib.CategoryTheory.SingleObj

/-!
# Base category for the Segre proof

Bundles of rank `ι` (with trivialization) on smooth SFT.
* `BMat` and functors `forget`, `single`
* `Rho`: natural transformations on GL groups; `Rho.push`: corresponding functor on BMat
* `Rho.diag`: GL₁ to GLι with a chosen set of coordinates
* Stabilization: dyadic transitions on GL; coordinate subsets for composites after diag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open AlgebraicGeometry CategoryTheory Matrix

structure BMat (k : Type) [Field k] (ι : Type) where
  base : SmFT k

namespace BMat

variable {k : Type} [Field k]

abbrev Func (X : SmFT k) := Γ(X.X, ⊤)

abbrev RingMap {X Y : SmFT k} (f : X ⟶ Y) : Func Y →+* Func X :=
  f.base.hom.appTop.hom

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev GLMap {X Y : SmFT k} (f : X ⟶ Y) : GL ι (Func Y) →* GL ι (Func X) :=
  GeneralLinearGroup.map (RingMap f)

@[simp] lemma GLMap_id {X : SmFT k} (M : GL ι (Func X)) :
    GLMap (𝟙 X) M = M := rfl

lemma GLMap_comp {X Y Z : SmFT k} (f : X ⟶ Y) (g : Y ⟶ Z) (M : GL ι (Func Z)) :
    GLMap (f ≫ g) M = GLMap f (GLMap g M) := rfl

structure Hom (X Y : BMat k ι) where
  base : X.base ⟶ Y.base
  mat : GL ι (Func X.base)

variable {X Y Z : BMat k ι}

lemma Hom.raw_ext {f g : Hom X Y} (hb : f.base = g.base) (hm : f.mat = g.mat) :
    f = g := by
  cases f; cases g; congr

instance : Category (BMat k ι) where
  Hom := Hom
  id _ := ⟨𝟙 _, 1⟩
  comp f g := ⟨f.base ≫ g.base, GLMap f.base g.mat * f.mat⟩
  id_comp f := Hom.raw_ext (Category.id_comp _) (mul_one _)
  comp_id f := Hom.raw_ext (Category.comp_id _) (by simp)
  assoc f g h := Hom.raw_ext (Category.assoc ..) (by simp [GLMap_comp, mul_assoc])

@[ext] lemma Hom.ext {f g : X ⟶ Y} (hb : f.base = g.base) (hm : f.mat = g.mat) :
    f = g := Hom.raw_ext hb hm

@[simp] lemma id_base : (𝟙 X : X ⟶ X).base = 𝟙 _ := rfl
@[simp] lemma id_mat : (𝟙 X : X ⟶ X).mat = 1 := rfl
@[simp] lemma comp_base (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).base = f.base ≫ g.base := rfl
@[simp] lemma comp_mat (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).mat = GLMap f.base g.mat * f.mat := rfl

@[implicit_reducible]
def forget (k : Type) [Field k] (ι : Type) [Fintype ι] [DecidableEq ι] :
    BMat k ι ⥤ SmFT k where
  obj X := X.base
  map f := f.base
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma forget_obj : (forget k ι).obj X = X.base := rfl

@[simp] lemma forget_map (f : X ⟶ Y) : (forget k ι).map f = f.base := rfl

variable (ι) in
@[implicit_reducible]
def single (S : SmFT k) : SingleObj (GL ι (Func S)) ⥤ BMat k ι where
  obj _ := ⟨S⟩
  map g := ⟨𝟙 S, g⟩
  map_id _ := rfl
  map_comp _ _ := Hom.ext (Category.id_comp _).symm rfl

section

variable {S : SmFT k} {x y : SingleObj (GL ι (Func S))}

@[simp] lemma single_obj_base : ((single ι S).obj x).base = S := rfl

@[simp] lemma single_map_base (f : x ⟶ y) :
    ((single ι S).map f).base = 𝟙 S := rfl

@[simp] lemma single_map_mat (f : x ⟶ y) :
    ((single ι S).map f).mat = f := rfl

end

structure Rho (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] where
  app : ∀ (R : Type) [CommRing R], GL ι R →* GL κ R
  naturality : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : GL ι R),
    GeneralLinearGroup.map f (app R M) = app S (GeneralLinearGroup.map f M)

namespace Rho

variable {κ γ : Type} [Fintype κ] [DecidableEq κ] [Fintype γ] [DecidableEq γ]

@[ext]
lemma ext {ρ τ : Rho ι κ} (h : ∀ (R : Type) [CommRing R] (M), ρ.app R M = τ.app R M) :
    ρ = τ := by
  have : ρ.app = τ.app := by
    funext R _
    exact MonoidHom.ext (h R)
  cases ρ; cases τ
  congr

variable (ι) in
def id : Rho ι ι where
  app _ := .id _
  naturality _ _ := rfl

def comp (ρ : Rho κ γ) (τ : Rho ι κ) : Rho ι γ where
  app R := (ρ.app R).comp (τ.app R)
  naturality f M := by simp [naturality]

@[simp] lemma comp_app (ρ : Rho κ γ) (τ : Rho ι κ) (R : Type) [CommRing R] :
    (ρ.comp τ).app R = (ρ.app R).comp (τ.app R) := rfl

@[simp] lemma id_app (R : Type) [CommRing R] :
    (id ι).app R = .id _ := rfl

@[implicit_reducible] def push (ρ : Rho ι κ) : BMat k ι ⥤ BMat k κ where
  obj X := ⟨X.base⟩
  map f := ⟨f.base, ρ.app _ f.mat⟩
  map_id X := Hom.ext rfl (map_one _)
  map_comp f g := Hom.ext rfl (by
    change ρ.app _ (GLMap f.base g.mat * f.mat) =
      GLMap f.base (ρ.app _ g.mat) * ρ.app _ f.mat
    rw [map_mul, ← ρ.naturality])

@[simp] lemma push_obj_base (ρ : Rho ι κ) :
    (ρ.push.obj X).base = X.base := rfl

@[simp] lemma push_map_base (ρ : Rho ι κ) (f : X ⟶ Y) :
    (ρ.push.map f).base = f.base := rfl

@[simp] lemma push_map_mat (ρ : Rho ι κ) (f : X ⟶ Y) :
    (ρ.push.map f).mat = ρ.app _ f.mat := rfl

section
variable (k)

lemma push_id : (id ι).push (k := k) = 𝟭 _ := rfl
lemma push_comp (ρ : Rho κ γ) (τ : Rho ι κ) :
    (ρ.comp τ).push (k := k) = τ.push ⋙ ρ.push := rfl

lemma push_forget (ρ : Rho ι κ) :
    ρ.push ⋙ forget k κ = forget k ι := rfl

end

open KTheory.Stable

def torDiag (s : Finset ι) (R : Type) [CommRing R] :
    GL (Fin 1) R →* Tor ι R where
  toFun m i := if i ∈ s then GeneralLinearGroup.det m else 1
  map_one' := by funext i; simp
  map_mul' m n := by funext i; by_cases h : i ∈ s <;> simp [h]

omit [Fintype ι] in
lemma torDiag_apply (s : Finset ι) {R : Type} [CommRing R] (m : GL (Fin 1) R) (i : ι) :
    torDiag s R m i = if i ∈ s then GeneralLinearGroup.det m else 1 := rfl

def diag (s : Finset ι) : Rho (Fin 1) ι where
  app R := (Tor.diagonal R ι).comp (torDiag s R)
  naturality f m := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Tor.map_diagonal]
    congr 1
    funext i
    by_cases h : i ∈ s <;>
      simp [Tor.map_apply, torDiag_apply, h, GeneralLinearGroup.map_det]

variable {R : Type} [CommRing R]

lemma diag_app (s : Finset ι) (m : GL (Fin 1) R) :
    (diag s).app R m = Tor.diagonal R ι (torDiag s R m) := rfl

lemma diag_val (s : Finset ι) (m : GL (Fin 1) R) :
    ((diag s).app R m).val = Matrix.diagonal (fun i => if i ∈ s then m 0 0 else 1) := by
  rw [diag_app, Tor.diagonal_val]
  congr 1
  funext i
  by_cases h : i ∈ s <;>
    simp [torDiag_apply, h]

lemma diag_univ_one : diag (Finset.univ : Finset (Fin 1)) = id _ := by
  apply ext
  intro R _ m
  apply Units.ext
  rw [diag_val]
  apply Matrix.ext
  intro i j
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  simp

def stab (r : ℕ) : Rho (Rows r) (Rows (r+1)) where
  app R := (generalLinear R).stab r
  naturality f m := by
    change GeneralLinearGroup.map f (blockGL _ _ (m, 1)) =
      blockGL _ _ (GeneralLinearGroup.map f m, 1)
    rw [map_blockGL, map_one]

def dbl (r : ℕ) : Rho (Rows r) (Rows (r+1)) where
  app R := (generalLinear R).dbl r
  naturality f m := map_blockGL f m m

lemma stab_app (r : ℕ) (R : Type) [CommRing R] :
    (stab r).app R = (generalLinear R).stab r := rfl

lemma dbl_app (r : ℕ) (R : Type) [CommRing R] :
    (dbl r).app R = (generalLinear R).dbl r := rfl

variable {r : ℕ}

def stabSet (s : Finset (Rows r)) : Finset (Rows (r+1)) :=
  s.image left

def dblSet (s : Finset (Rows r)) : Finset (Rows (r+1)) :=
  s.image left ∪ s.image right

lemma card_stabSet (s : Finset (Rows r)) : (stabSet s).card = s.card :=
  Finset.card_image_of_injective _ (fun _ _ => left_inj.mp)

lemma card_dblSet (s : Finset (Rows r)) : (dblSet s).card = 2 * s.card := by
  rw [dblSet, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun _ _ => left_inj.mp),
      Finset.card_image_of_injective _ (fun _ _ => right_inj.mp), two_mul]
  · simp [Finset.disjoint_left]

lemma stab_diag (s : Finset (Rows r)) :
    (stab r).comp (diag s) = diag (stabSet s) := by
  apply ext
  intro R _ m
  change blockGL R r ((diag s).app R m, 1) = _
  rw [diag_app, ← map_one (Tor.diagonal R (Rows r)), ← Tor.diagonal_block, diag_app]
  congr 1
  funext i
  induction i using halves_cases <;>
    simp [Tor.block_left, Tor.block_right, torDiag_apply, stabSet]

lemma dbl_diag (s : Finset (Rows r)) :
    (dbl r).comp (diag s) = diag (dblSet s) := by
  apply ext
  intro R _ m
  change blockGL R r ((diag s).app R m, (diag s).app R m) = _
  rw [diag_app, ← Tor.diagonal_block, diag_app]
  congr 1
  funext i
  induction i using halves_cases <;>
    simp [Tor.block_left, Tor.block_right, torDiag_apply, dblSet]

def zero (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    Rho ι κ where
  app _ := 1
  naturality _ _ := map_one _

lemma zero_diag (s : Finset ι) :
    (zero ι κ).comp (diag s) = diag ∅ := by
  apply ext
  intro R _ m
  change 1 = _
  rw [diag_app, ← map_one (Tor.diagonal R κ)]
  congr 1

def perm (σ : Equiv.Perm ι) : Rho ι ι where
  app R := permGL R σ
  naturality f m := map_permGL f σ m

lemma perm_diag (σ : Equiv.Perm ι) (s : Finset ι) :
    (perm σ).comp (diag s) = diag (s.map σ.toEmbedding) := by
  apply ext
  intro R _ m
  change permGL _ σ ((diag s).app R m) = _
  rw [diag_app, diag_app, ← Tor.diagonal_perm]
  congr 1
  funext i
  simp only [Tor.perm_apply, torDiag_apply, Finset.mem_map_equiv, Equiv.Perm.coe_inv]

end Rho
end BMat
end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre
