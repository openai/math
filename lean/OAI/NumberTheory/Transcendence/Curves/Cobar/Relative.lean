module

public import OAI.NumberTheory.Transcendence.Curves.Cobar.Raw
public import OAI.NumberTheory.Transcendence.Curves.DG.Tensor
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Monoidal
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Raw relative cobar

The column cofaces on cells over U, naturality, the reset identities.
Two specializations: over a constant point and on U itself.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence.Cell

/-- A spot with a single geometric coefficient. Small helper to chain
many identity-labelled spots. -/
def Hom.Mark {C : Type*} [Category* C] {A B : Cell C} (f : A ⟶ B) (i j)
    (a : A.X i ⟶ B.X j) : Prop := f.Spot i j (of a)

namespace Hom.Mark

variable {C : Type*} [Category* C] {A B D : Cell C}

lemma id (i : A.ι) : Mark (𝟙 A) i i (𝟙 _) := Spot.id i

lemma comp {f : A ⟶ B} {g : B ⟶ D} {i j k a b} (h : Mark f i j a) (h' : Mark g j k b) :
    Mark (f ≫ g) i k (a ≫ b) :=
  (Spot.comp h h').congr (by simp)


lemma cong {f : A ⟶ B} {i j a b} (h : Mark f i j a) (e : a = b) :
    Mark f i j b := e ▸ h

lemma cmp {f g : A ⟶ B} {i j a b} (h : Mark f i j a) (h' : Mark g i j b)
    (e : a = b) (k) : f.f i k = g.f i k :=
  (Spot.toRow (h.cong e)).unique (Spot.toRow h') k

lemma left [MonoidalCategory C] {f : A ⟶ B} {i j a} (h : Mark f i j a) (D : Cell C) (k) :
    Mark (D ◁ f) (k,i) (k,j) (D.X k ◁ a) :=
  (Spot.whiskerLeft h D k).congr (by simp)

lemma right [MonoidalCategory C] {f : A ⟶ B} {i j a} (h : Mark f i j a) (D : Cell C) (k) :
    Mark (f ▷ D) (i,k) (j,k) (a ▷ D.X k) :=
  (Spot.whiskerRight h D k).congr (by simp)

lemma single [MonoidalCategory C] {X Y : C} (a : X ⟶ Y) :
    Mark (singleMap a) () () a := singleMap_spot a

end Hom.Mark

lemma DGF.Natural.alt {C D : Type*} [Category* C] [Category* D]
    {F G : DGF C D} {n : ℕ} (f : Fin n → ∀ X, F.obj X ⟶ G.obj X)
    (h : ∀ i, Natural F G (f i)) :
    Natural F G (fun X => Betti.altSum (fun i => f i X)) := by
  intro X Y m
  simp [Betti.altSum, Hom.sum_mat, Mat.comp_sum, Mat.sum_comp, h _ m]

end OAI.NumberTheory.Transcendence.Cell

namespace OAI.NumberTheory.Transcendence.Curves.Cobar
open Cell

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
variable {U : C}

lemma whisker_alt {A B : Cell C} {n : ℕ} (L : Cell C) (f : Fin n → (A ⟶ B)) :
    L ◁ Betti.altSum f = Betti.altSum (fun a => L ◁ f a) :=
  Betti.map_altSum (tensorLeft L).mapAddHom f

abbrev forget (X : Cell (Over U)) : Cell C := X.map (Over.forget U)
abbrev forgetMap {X Y : Cell (Over U)} (f : X ⟶ Y) : forget X ⟶ forget Y :=
  mapMap (Over.forget U) f

local notation "T" => MonoidalCategory.tensor C

/-- Column DG functor with suffix L. -/
@[implicit_reducible] def postDG (U : C) (L : Cell C) : DGF (Over U) C :=
  (mapDG (Over.forget U)).comp (tensorRightDG T L)

lemma postDG_obj (L : Cell C) (X : Cell (Over U)) :
    (postDG U L).obj X = forget X ⊗ L := rfl

lemma postDG_mapHom (L : Cell C) {X Y : Cell (Over U)} (f : X ⟶ Y) :
    (postDG U L).mapHom f = forgetMap f ▷ L := rfl

lemma postDG_natural {L L' : Cell C} (f : L ⟶ L') :
    DGF.Natural (postDG U L) (postDG U L') (fun X => forget X ◁ f) :=
  DGF.Natural.whiskerLeft (natural_tensorRight T f) (mapDG (Over.forget U))

namespace Rel

/-- k-th column. -/
abbrev term (X : Cell (Over U)) (k : ℕ) := forget X ⊗ single (pw U k)

abbrev termDG (U : C) (k : ℕ) := postDG U (single (pw U k))

attribute [local implicit_reducible] Prod.sectL

variable (x : 𝟙_ C ⟶ U) (X : Cell (Over U)) {k : ℕ}

abbrev tuple (U : C) (k : ℕ) : Over U ⥤ C :=
  Over.forget U ⋙ Prod.sectL C (pw U k) ⋙ T

def tupleδ (a : Fin (k+2)) : tuple U k ⟶ tuple U (k+1) where
  app Y := rface x Y.hom a
  naturality Y Z f := by
    change (f.left ⊗ₘ 𝟙 _) ≫ _ = _ ≫ (f.left ⊗ₘ 𝟙 _)
    simpa using! rface_natural x Y.hom _ (Over.w f) a

/-- Column as entrywise tuple functor. -/
def asTuple (k : ℕ) : term X k ≅ X.map (tuple U k) :=
  tensorSingleRight T (forget X) (pw U k) ≪≫
  (X.mapCompIso _ _).symm

set_option maxHeartbeats 800000 in
lemma asTuple_hom_mark (k : ℕ) (i : X.ι) :
    (asTuple X k).hom.Mark (i,()) i (𝟙 _) := by
  have first := tensorSingleRight_hom_spot T (forget X) (pw U k) i
  have second := X.mapCompIso_inv_spot (Over.forget U) (Prod.sectL C (pw U k) ⋙ T) i
  exact (first.comp second).congr (by erw [ZArrow.id_comp]; rfl)

lemma asTuple_inv_mark (k : ℕ) (i : X.ι) :
    (asTuple X k).inv.Mark i (i,()) (𝟙 _) :=
  Hom.Spot.inverse (asTuple_hom_mark X k i) _
    (by erw [ZArrow.comp_id]) (by erw [ZArrow.id_comp]; rfl)

lemma asTuple_natural (U : C) (k : ℕ) :
    DGF.Natural (termDG U k) (mapDG (tuple U k)) (fun X => (asTuple X k).hom) :=
  DGF.Natural.comp
    (DGF.Natural.whiskerLeft
      (natural_tensorSingleRight T (pw U k)) (mapDG (Over.forget U)))
    (DGF.Natural.inv _ (mapCompIso_natural _ _))

/-- Relative coface. -/
def δ (a : Fin (k+2)) : term X k ⟶ term X (k+1) :=
  (asTuple X k).hom ≫ X.mapTrans (tupleδ x a) ≫ (asTuple X (k+1)).inv

lemma natural_δ (a : Fin (k+2)) :
    DGF.Natural (termDG U k) (termDG U (k+1)) (fun X => δ x X a) :=
  DGF.Natural.comp (asTuple_natural U k) (DGF.Natural.comp (mapTrans_natural (tupleδ x a))
    (DGF.Natural.inv _ (asTuple_natural U (k+1))))

lemma δ_mark (a : Fin (k+2)) (i : X.ι) :
    (δ x X a).Mark (i,()) (i,()) (rface x (X.X i).hom a) := by
  have h : (X.mapTrans (tupleδ x a)).Mark i i (rface x (X.X i).hom a) :=
    X.mapTrans_spot _ _
  exact ((asTuple_hom_mark X k i).comp (h.comp (asTuple_inv_mark X (k+1) i))).cong
    (by erw [Category.id_comp, Category.comp_id])

lemma δ_δ {a b : Fin (k+2)} (h : a ≤ b) :
    δ x X b ≫ δ x X a.castSucc = δ x X a ≫ δ x X b.succ := by
  ext ⟨i, _⟩ j
  exact ((δ_mark x X b i).comp (δ_mark x X a.castSucc i)).cmp
    ((δ_mark x X a i).comp (δ_mark x X b.succ i)) (rface_rface _ _ h) j

def d (k : ℕ) : term X k ⟶ term X (k+1) := Betti.altSum (δ x X)

lemma natural_d (k : ℕ) :
    DGF.Natural (termDG U k) (termDG U (k+1)) (fun X => d x X k) :=
  DGF.Natural.alt _ (natural_δ x)

lemma dd (k : ℕ) : d x X k ≫ d x X (k+1) = 0 :=
  alt_sq _ _ (fun _ _ h => δ_δ x X h)

@[implicit_reducible] def columns : ColumnsDG (Over U) C where
  F := termDG U
  d k X := d x X k
  natural := natural_d x
  dd _ _ := dd x _ _

abbrev obj (n : ℕ) (X : Cell (Over U)) := ((columns x).total n).obj X
abbrev frame (n : ℕ) (X : Cell (Over U)) := (columns x).frame n X

/-! ## Reset identities -/

def R (i : Fin k) : term X k ⟶ term X k :=
  forget X ◁ singleMap (reset x i)

lemma R_mark (i : Fin k) (t : X.ι) :
    (R x X i).Mark (t,()) (t,()) ((X.X t).left ◁ reset x i) :=
  (Hom.Mark.single (reset x i)).left (forget X) t

lemma δ_R_out (i : Fin k) (a : Fin (k+2)) :
    ∃ j, R x X i ≫ δ x X a ≫ R x X j = R x X i ≫ δ x X a := by
  obtain ⟨j, e⟩ := exists_reset_out i a
  refine ⟨j, ?_⟩
  ext ⟨t, _⟩ s
  exact ((R_mark x X i t).comp ((δ_mark x X a t).comp (R_mark x X j t))).cmp
    ((R_mark x X i t).comp (δ_mark x X a t)) (reset_out _ _ e) s

lemma δ_R_in (j : Fin (k+1)) (a : Fin (k+2))
    (ha : a ≠ j.castSucc) (ha' : a ≠ j.succ) :
    ∃ i, R x X i ≫ δ x X a ≫ R x X j = δ x X a ≫ R x X j := by
  obtain ⟨i, e⟩ := exists_reset_in j a ha ha'
  refine ⟨i, ?_⟩
  ext ⟨t, _⟩ s
  have h := (δ_mark x X a t).comp (R_mark x X j t)
  exact ((R_mark x X i t).comp h).cmp h (reset_in _ _ e) s

lemma δ_R_cancel (j : Fin (k+1)) :
    δ x X j.castSucc ≫ R x X j = δ x X j.succ ≫ R x X j := by
  ext ⟨t, _⟩ s
  exact ((δ_mark x X j.castSucc t).comp (R_mark x X j t)).cmp
    ((δ_mark x X j.succ t).comp (R_mark x X j t)) (reset_cancel ..) s

private lemma alt_cancel {M : Type*} [AddCommGroup M] (j : Fin k) (f : Fin (k+1) → M)
    (h : ∀ a, a ≠ j.castSucc → a ≠ j.succ → f a = 0)
    (e : f j.castSucc = f j.succ) :
    Betti.altSum f = 0 := by
  have hj : j.succ ≠ j.castSucc := Fin.castSucc_lt_succ.ne'
  rw [Betti.altSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc),
    Finset.sum_eq_single_of_mem j.succ (by simp [hj])]
  · rw [e]; simp [pow_succ]
  · intros a ha h'
    rw [h a (Finset.mem_erase.mp ha).1 h', smul_zero]

lemma d_kill_left {A : Cell C} (f : A ⟶ term X k) (h : ∀ i, f ≫ R x X i = 0)
    (j : Fin (k+1)) : (f ≫ d x X k) ≫ R x X j = 0 := by
  rw [Category.assoc, d, alt_comp, comp_alt]
  apply alt_cancel j
  · intro a ha ha'
    obtain ⟨i, e⟩ := δ_R_in x X j a ha ha'
    rw [← e, ← Category.assoc, h, Limits.zero_comp]
  · rw [δ_R_cancel]

lemma d_kill_right {A : Cell C} (f : term X (k+1) ⟶ A) (h : ∀ j, R x X j ≫ f = 0)
    (i : Fin k) : R x X i ≫ d x X k ≫ f = 0 := by
  rw [← Category.assoc, d, comp_alt, alt_comp]
  refine Eq.trans (congrArg Betti.altSum (funext fun a => ?_)) Betti.altSum_zero
  obtain ⟨j, e⟩ := δ_R_out x X i a
  rw [← e, Category.assoc, Category.assoc, h]; simp

end Rel

/-! ## Constant point -/

@[implicit_reducible] def atPt (x : 𝟙_ C ⟶ U) : C ⥤ Over U where
  obj A := Over.mk (toUnit A ≫ x)
  map f := Over.homMk f (comp_toUnit_assoc f _)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (x y : 𝟙_ C ⟶ U)

/-- Forgetting `atPt`. -/
def atPtIso (A : Cell C) : forget (A.map (atPt x)) ≅ A :=
  (A.mapCompIso _ _).symm ≪≫ A.mapIdIso

lemma atPtIso_natural :
    DGF.Natural ((mapDG (atPt x)).comp (mapDG (Over.forget U))) (DGF.id C)
      (fun A => (atPtIso x A).hom) :=
  DGF.Natural.comp
    (DGF.Natural.inv _ (mapCompIso_natural (atPt x) (Over.forget U)))
    mapIdIso_natural

abbrev point (y : 𝟙_ C ⟶ U) := single (Over.mk y)

def pointIso : forget (point y) ≅ 𝟙_ (Cell C) :=
  mapSingleIso (Over.forget U) (Over.mk y)

def pointL (L : Cell C) : forget (point y) ⊗ L ≅ L :=
  whiskerRightIso (pointIso y) L ≪≫ λ_ _

@[reassoc] lemma pointL_natural {L M : Cell C} (f : L ⟶ M) :
    forget (point y) ◁ f ≫ (pointL y M).hom = (pointL y L).hom ≫ f := by
  simp [pointL, whisker_exchange_assoc]

namespace Rel

variable {k : ℕ}

section
variable (X : Cell (Over U))
variable (h : ∀ i, (X.X i).hom = toUnit _ ≫ y)
include h

lemma δ_const (a : Fin (k+2)) :
    δ x X a = forget X ◁ singleMap (face x y a) := by
  ext ⟨i, _⟩
  refine (δ_mark x X a i).cmp ((Hom.Mark.single (face x y a)).left (forget X) i) ?_ _
  rw [h]
  exact rface_const ..

lemma d_const (k : ℕ) :
    d x X k = forget X ◁ Raw.d x y k := by
  rw [d, Raw.d, whisker_alt]
  exact congrArg _ (funext (δ_const x y X h))

end

lemma d_atPt_zero (A : Cell C) : d x (A.map (atPt x)) 0 = 0 := by
  rw [d_const x x _ (fun _ => rfl)]
  have h : Raw.d x x 0 = 0 := by simp [Raw.d, Betti.altSum, Fin.sum_univ_two, first_self]
  rw [h]; simp

lemma d_point (k : ℕ) :
    d x (point y) k = forget (point y) ◁ Raw.d x y k := by
  apply d_const
  intro i
  change y = toUnit (𝟙_ C) ≫ y
  rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]

end Rel

/-! ## Universal path contraction on columns -/

abbrev total (U : C) := single (Over.mk (𝟙 U))

def totalIso (U : C) : forget (total U) ≅ single U :=
  mapSingleIso (Over.forget U) (Over.mk (𝟙 U))

/-- Return via x. -/
def returnBase : forget (total U) ⟶ forget (total U) :=
  (totalIso U).hom ≫ singleMap (toUnit U ≫ x) ≫ (totalIso U).inv

namespace Rel

variable {k : ℕ}

/-- Cell column of the universal path. -/
def full (U : C) (k : ℕ) : term (total U) k ≅ single (U ⊗ pw U k) :=
  whiskerRightIso (totalIso U) (single (pw U k)) ≪≫
    tensorSingleIso T U (pw U k)

def s (U : C) (k : ℕ) : term (total U) (k+1) ⟶ term (total U) k :=
  (full U (k+1)).hom ≫ singleMap (extra U k) ≫ (full U k).inv

omit [CartesianMonoidalCategory C] in
lemma total_mark (U : C) : (totalIso U).hom.Mark () () (𝟙 U) :=
  ⟨⟨mapSingleIso_hom_f .., fun _ h => (h rfl).elim⟩, fun _ h => (h rfl).elim⟩

omit [CartesianMonoidalCategory C] in
lemma total_inv_mark (U : C) : (totalIso U).inv.Mark () () (𝟙 U) :=
  ⟨⟨mapSingleIso_inv_f .., fun _ h => (h rfl).elim⟩, fun _ h => (h rfl).elim⟩

lemma returnBase_mark : (returnBase x).Mark () () (toUnit U ≫ x) :=
  ((total_mark U).comp ((Hom.Mark.single _).comp (total_inv_mark U))).cong
    (by erw [Category.comp_id, Category.id_comp])

lemma full_mark (U : C) (k : ℕ) :
    (full U k).hom.Mark ((), ()) () (𝟙 (U ⊗ pw U k)) := by
  have h : (tensorSingleIso T U (pw U k)).hom.Mark ((), ()) () (𝟙 (U ⊗ pw U k)) :=
    tensorSingleIso_hom_spot ..
  exact (((total_mark U).right (single (pw U k)) ()).comp h).cong
    (by erw [Category.comp_id, id_whiskerRight]; rfl)

lemma full_inv_mark (U : C) (k : ℕ) :
    (full U k).inv.Mark () ((), ()) (𝟙 (U ⊗ pw U k)) :=
  Hom.Spot.inverse (full_mark U k) _ (by erw [ZArrow.id_comp]; rfl) (by erw [ZArrow.id_comp]; rfl)

lemma s_mark (U : C) (k : ℕ) :
    (s U k).Mark ((), ()) ((), ()) (extra U k) :=
  ((full_mark _ _).comp ((Hom.Mark.single _).comp (full_inv_mark _ _))).cong
    (by erw [Category.comp_id, Category.id_comp])

lemma δ_zero_s :
    δ x (total U) 0 ≫ s U k = 𝟙 _ := by
  ext ⟨_, _⟩ j
  exact ((δ_mark x (total U) 0 ()).comp (s_mark U k)).cmp (Hom.Mark.id _) (zero_extra x) j

lemma δ_succ_s (a : Fin (k+2)) :
    δ x (total U) a.succ ≫ s U (k+1) = s U k ≫ δ x (total U) a := by
  ext ⟨_, _⟩ j
  exact ((δ_mark x (total U) a.succ ()).comp (s_mark U (k+1))).cmp
    ((s_mark U k).comp (δ_mark x (total U) a ())) (succ_extra x a) j

lemma δ_one_s :
    δ x (total U) 1 ≫ s U 0 = returnBase x ▷ single (pw U 0) := by
  ext ⟨_, _⟩ j
  exact ((δ_mark x (total U) 1 ()).comp (s_mark U 0)).cmp
    ((returnBase_mark x).right (single (pw U 0)) ()) (one_extra x) j

lemma d_zero_s :
    d x (total U) 0 ≫ s U 0 = 𝟙 _ - returnBase x ▷ single (pw U 0) := by
  rw [d, alt_comp, Betti.altSum, Fin.sum_univ_two, δ_zero_s, δ_one_s]
  simp [sub_eq_add_neg]

lemma d_succ_s :
    d x (total U) (k+1) ≫ s U (k+1) = 𝟙 _ - s U k ≫ d x (total U) k := by
  rw [d, d, alt_comp, comp_alt, Betti.altSum_succ]
  simp only [δ_zero_s, δ_succ_s]

end Rel

end OAI.NumberTheory.Transcendence.Curves.Cobar
