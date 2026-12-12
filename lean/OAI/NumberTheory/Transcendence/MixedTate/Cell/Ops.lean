module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Basic

/-!
# Operations on cells

Basic constructions `empty`, `single`, `shift`, `cone`.
Also permuting the indices: `Cell.diag` constructs a morphism,
`Cell.diagIso` constructs an isomorphism.

Constructions of *cells* (not necessarily their morphisms) usually have
`@[implicit_reducible]` + `simp` projection rules for `ι`, `deg`, `X`.
This is useful e.g. for rewriting sums indexed by the cells of a cone.

Tips:
* Try `ext (i|i) (k|k) <;> simp [Cell.comp_f, Fintype.sum_sum_type]`
  for morphism identities between cones.
* When `rw [h]` for e.g. a sum lemma seems to miss an obvious match, try
  `rw (transparency := .instances) [h]`, or apply as term.
* When creating new `simp` lemmas on entries of a morphism from/to
  `Cell.cone` (cases inl/inr), it's helpful to replace `Sum.inl` in
  the LHS by `@Sum.inl (no_index _) (no_index _)`; similarly `inr`.
  This is only to help simp when later using these in the presence of
  nested cones and similar operations, since the types will have
  simplified. Or use `rw`.
* Avoid clash with other namespaces called `Hom`,
  `Functor`, `cone`, etc. In particular
  `comp` in this file refers to `OAI.NumberTheory.Transcendence.ZArrow.comp`.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence.Cell
open ZArrow

universe v u w
variable {C : Type u} [Category.{v} C] {A B D : Cell C}

section diag

/-- The row of `f` at `i` has only one possibly nonzero entry `a`, at column `j`. -/
structure Hom.Row (f : A ⟶ B) (i : A.ι) (j : B.ι) (a : A.X i ⟶ℤ B.X j) : Prop where
  eq : f.f i j = a
  off (k : B.ι) : k ≠ j → f.f i k = 0

namespace Hom.Row

variable {f : A ⟶ B} {i : A.ι} {j : B.ι} {a : A.X i ⟶ℤ B.X j}

lemma entry (h : f.Row i j a) (k : B.ι) :
    f.f i k = comp a (delta B.X j k) := by
  obtain rfl | ne := eq_or_ne j k
  · simp [h.eq]
  · simp [ne, h.off _ (Ne.symm ne)]

lemma unique {g : A ⟶ B} (h : f.Row i j a) (h' : g.Row i j a) (k : B.ι) :
    f.f i k = g.f i k := by rw [h.entry, h'.entry]

lemma comp_entry (h : f.Row i j a) (g : B ⟶ D) (k : D.ι) :
    (f ≫ g).f i k = comp a (g.f j k) := by
  rw [comp_f, Fintype.sum_eq_single j (fun l hl => by simp [h.off _ hl]), h.eq]

lemma id (i : A.ι) : Hom.Row (𝟙 A) i i (of (𝟙 _)) := by
  exact ⟨by simp, fun _ h => by simp [Ne.symm h]⟩

lemma comp {g : B ⟶ D} {k : D.ι} {b : B.X j ⟶ℤ D.X k}
    (h : f.Row i j a) (h' : g.Row j k b) :
    (f ≫ g).Row i k (comp a b) where
  eq := by rw [h.comp_entry, h'.eq]
  off _ hk := by rw [h.comp_entry, h'.off _ hk, comp_zero]

lemma val_pull (h : f.Row i j a) {P : Cᵒᵖ ⥤ Cx.{w}} {n : ℤ} (x : (B.coh P).E n) (q : ℤ) :
    ((pull P f).f n x).val i q = (act P a).f q (x.val j q) := by
  rw [Cell.val_pull, Fintype.sum_eq_single j (fun l hl => by simp [h.off _ hl]), h.eq]

end Hom.Row

/-- Diagonal morphism along an index equivalence. -/
def diag (e : A.ι ≃ B.ι) (a : ∀ i, A.X i ⟶ℤ B.X (e i))
    (deg : ∀ i, A.deg i = B.deg (e i))
    (comm : ∀ i j, comp (a i) (B.d (e i) (e j)) = comp (A.d i j) (a j)) :
    A ⟶ B where
  f i k := comp (a i) (delta B.X (e i) k)
  f_deg i k h := by
    rw [deg] at h
    simp [ne_of_apply_ne _ h]
  comm i k := by
    obtain ⟨j, rfl⟩ := e.surjective k
    rw [Fintype.sum_eq_single (e i) (fun k hk => by simp [Ne.symm hk]),
      Fintype.sum_eq_single j (fun l hl => by simp [e.injective.ne hl])]
    simpa using comm i j

lemma diag_f (e : A.ι ≃ B.ι) (a : ∀ i, A.X i ⟶ℤ B.X (e i)) (deg comm) (i j) :
    (diag e a deg comm).f i j = comp (a i) (delta B.X (e i) j) := rfl

lemma diag_row (e : A.ι ≃ B.ι) (a : ∀ i, A.X i ⟶ℤ B.X (e i)) (deg comm) (i) :
    (diag e a deg comm).Row i (e i) (a i) :=
  ⟨by simp [diag_f], fun _ h => by simp [diag_f, Ne.symm h]⟩

variable (e : A.ι ≃ B.ι) (a : ∀ i, A.X i ⟶ℤ B.X (e i)) (b : ∀ i, B.X (e i) ⟶ℤ A.X i)
  (deg : ∀ i, A.deg i = B.deg (e i))
  (comm : ∀ i j, comp (a i) (B.d (e i) (e j)) = comp (A.d i j) (a j))
  (ab : ∀ i, comp (a i) (b i) = of (𝟙 _)) (ba : ∀ i, comp (b i) (a i) = of (𝟙 _))

/-- Diagonal morphism along the inverse equivalence. -/
def diagBack (comm' : ∀ i j, comp (b i) (A.d i j) = comp (B.d (e i) (e j)) (b j)) :
    B ⟶ A where
  f k j := comp (delta B.X k (e j)) (b j)
  f_deg k j h := by
    rw [deg] at h
    simp [ne_of_apply_ne _ h]
  comm k j := by
    obtain ⟨i, rfl⟩ := e.surjective k
    rw [Fintype.sum_eq_single i (fun l hl => by simp [e.injective.ne (Ne.symm hl)]),
      Fintype.sum_eq_single (e j) (fun _ h => by simp [h])]
    simpa using comm' i j

lemma diagBack_row (hc) (i) :
    (diagBack e b deg hc).Row (e i) i (b i) :=
  ⟨by simp [diagBack], fun _ h => by simp [diagBack, e.injective.ne (Ne.symm h)]⟩

/-- Diagonal isomorphism along an index equivalence. -/
def diagIso : A ≅ B where
  hom := diag e a deg comm
  inv := diagBack e b deg (fun i j => by
    rw [← comp_id (A.d i j), ← ab j, ← assoc (A.d i j), ← comm,
      ← assoc, ← assoc, ba, id_comp])
  hom_inv_id := Hom.ext fun i _ =>
    ((diag_row e a deg comm i).comp (diagBack_row ..)).unique
      (by rw [ab]; exact Hom.Row.id _) _
  inv_hom_id := by
    ext k l
    obtain ⟨i, rfl⟩ := e.surjective k
    exact ((diagBack_row ..).comp (diag_row e a deg comm i)).unique
      (by rw [ba]; exact Hom.Row.id _) _

lemma diagIso_hom_row (i) :
    (diagIso e a b deg comm ab ba).hom.Row i (e i) (a i) := by
  simp only [diagIso]
  exact diag_row ..

lemma diagIso_inv_row (i) :
    (diagIso e a b deg comm ab ba).inv.Row (e i) i (b i) := by
  simp only [diagIso]
  exact diagBack_row ..

end diag

/-- Empty cell. -/
@[implicit_reducible] def empty (C : Type u) [Category.{v} C] : Cell C where
  ι := Empty
  deg i := Empty.elim i
  X i := Empty.elim i
  d i := Empty.elim i
  d_deg i := Empty.elim i
  dd i := Empty.elim i

@[simp] lemma empty_ι : (empty C).ι = Empty := rfl

instance : Subsingleton (empty C ⟶ A) := ⟨fun _ _ => by ext i; cases i⟩
instance : Subsingleton (A ⟶ empty C) := ⟨fun _ _ => by ext i j; cases j⟩

instance (P : Cᵒᵖ ⥤ Cx) (n : ℤ) :
    Subsingleton (((empty C).coh P).E n) := ⟨fun _ _ => by ext i; cases i⟩

/-- Single cell (degree zero). -/
@[implicit_reducible] def single (X : C) : Cell C where
  ι := Unit
  deg _ := 0
  X _ := X
  d _ _ := 0
  d_deg _ _ _ := rfl
  dd := by simp

@[simp] lemma single_ι (X : C) : (single X).ι = Unit := rfl
@[simp] lemma single_deg (X : C) (i : Unit) : (single X).deg i = 0 := rfl
@[simp] lemma single_X (X : C) (i : Unit) : (single X).X i = X := rfl
@[simp] lemma single_d (X : C) (i j : Unit) : (single X).d i j = 0 := rfl

section single
variable {X Y Z : C}

/-- Single-cell arrow from a formal sum. -/
def singleZ (f : X ⟶ℤ Y) : single X ⟶ single Y where
  f _ _ := f
  f_deg _ _ h := (h rfl).elim
  comm := by simp

@[simp] lemma singleZ_f (f : X ⟶ℤ Y) (i j : Unit) : (singleZ f).f i j = f := rfl

@[simp] lemma singleZ_comp (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    singleZ (comp f g) = singleZ f ≫ singleZ g := by ext; simp [comp_f]

def singleEquiv : (X ⟶ℤ Y) ≃+ (single X ⟶ single Y) where
  toFun := singleZ
  map_add' _ _ := rfl
  invFun f := f.f () ()
  left_inv _ := rfl
  right_inv _ := by ext; rfl

@[simp] lemma singleEquiv_apply (f : X ⟶ℤ Y) : singleEquiv f = singleZ f := rfl

def singleMap (f : X ⟶ Y) : single X ⟶ single Y := singleZ (of f)

@[simp] lemma singleMap_f (f : X ⟶ Y) (i j : Unit) : (singleMap f).f i j = of f := rfl

@[simp] lemma singleMap_id (X : C) : singleMap (𝟙 X) = 𝟙 _ := by
  ext ⟨⟩ ⟨⟩
  simp

@[simp] lemma singleZ_of (f : X ⟶ Y) : singleZ (of f) = singleMap f := rfl

@[simp] lemma singleMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    singleMap (f ≫ g) = singleMap f ≫ singleMap g := by
  simpa using singleZ_comp (of f) (of g)

@[simp] lemma singleZ_zero : singleZ (0 : X ⟶ℤ Y) = 0 := rfl
@[simp] lemma singleZ_add (f g : X ⟶ℤ Y) : singleZ (f + g) = singleZ f + singleZ g := rfl
@[simp] lemma singleZ_sub (f g : X ⟶ℤ Y) : singleZ (f - g) = singleZ f - singleZ g := rfl
@[simp] lemma singleZ_neg (f : X ⟶ℤ Y) : singleZ (-f) = -singleZ f := rfl
@[simp] lemma singleZ_nsmul (f : X ⟶ℤ Y) (n : ℕ) : singleZ (n • f) = n • singleZ f := rfl
@[simp] lemma singleZ_zsmul (f : X ⟶ℤ Y) (n : ℤ) : singleZ (n • f) = n • singleZ f := rfl
lemma singleZ_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ℤ Y)) :
    singleZ (∑ i ∈ s, f i) = ∑ i ∈ s, singleZ (f i) :=
  map_sum singleEquiv f s

@[implicit_reducible]
def singleFunctor (C : Type u) [Category.{v} C] : C ⥤ Cell C where
  obj := single
  map := singleMap
  map_id := singleMap_id
  map_comp := singleMap_comp

@[simp] lemma singleFunctor_obj (X : C) : (singleFunctor C).obj X = single X := rfl
@[simp] lemma singleFunctor_map (f : X ⟶ Y) : (singleFunctor C).map f = singleMap f := rfl

instance (f : X ⟶ Y) [IsIso f] : IsIso (singleMap f) :=
  inferInstanceAs (IsIso ((singleFunctor C).map f))

def singleIso (e : X ≅ Y) : single X ≅ single Y := (singleFunctor C).mapIso e

@[simp] lemma singleIso_hom (e : X ≅ Y) : (singleIso e).hom = singleMap e.hom := rfl
@[simp] lemma singleIso_inv (e : X ≅ Y) : (singleIso e).inv = singleMap e.inv := rfl

end single

/-! ## Shifts -/

/-- Positive shift increases cell degrees. -/
@[implicit_reducible]
def shift (A : Cell C) (n : ℤ) : Cell C where
  ι := A.ι
  deg i := A.deg i + n
  X := A.X
  d i j := Cx.sign n • A.d i j
  d_deg i j h := by simp [A.d_deg i j (by omega)]
  dd := by simp

section shift
variable (A) (n : ℤ)
@[simp] lemma shift_ι : (A.shift n).ι = A.ι := rfl
@[simp] lemma shift_deg (i : A.ι) : (A.shift n).deg i = A.deg i + n := rfl
@[simp] lemma shift_X : (A.shift n).X = A.X := rfl
@[simp] lemma shift_d (i j : A.ι) : (A.shift n).d i j = Cx.sign n • A.d i j := rfl

variable {A}

def shiftMap (f : A ⟶ B) (n : ℤ) : A.shift n ⟶ B.shift n where
  f := f.f
  f_deg i j h := f.f_deg i j (by simpa using h)
  comm := by simp [← Finset.smul_sum, f.comm]

@[simp] lemma shiftMap_f (f : A ⟶ B) : (shiftMap f n).f = f.f := rfl
@[simp] lemma shiftMap_id (A : Cell C) : shiftMap (𝟙 A) n = 𝟙 _ := rfl
@[simp] lemma shiftMap_comp (f : A ⟶ B) (g : B ⟶ D) :
    shiftMap (f ≫ g) n = shiftMap f n ≫ shiftMap g n := rfl
@[simp] lemma shiftMap_zero : shiftMap (0 : A ⟶ B) n = 0 := rfl
@[simp] lemma shiftMap_add (f g : A ⟶ B) : shiftMap (f + g) n = shiftMap f n + shiftMap g n := rfl
@[simp] lemma shiftMap_neg (f : A ⟶ B) : shiftMap (-f) n = -shiftMap f n := rfl
@[simp] lemma shiftMap_sub (f g : A ⟶ B) : shiftMap (f - g) n = shiftMap f n - shiftMap g n := rfl
@[simp] lemma shiftMap_nsmul (f : A ⟶ B) (m : ℕ) : shiftMap (m • f) n = m • shiftMap f n := rfl
@[simp] lemma shiftMap_zsmul (f : A ⟶ B) (m : ℤ) : shiftMap (m • f) n = m • shiftMap f n := rfl

@[implicit_reducible] def shifting (C : Type u) [Category.{v} C] (n : ℤ) : Cell C ⥤ Cell C where
  obj A := A.shift n
  map f := shiftMap f n
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma shifting_obj : (shifting C n).obj A = A.shift n := rfl
@[simp] lemma shifting_map (f : A ⟶ B) : (shifting C n).map f = shiftMap f n := rfl

def shiftIso (e : A ≅ B) (n : ℤ) : A.shift n ≅ B.shift n := (shifting C n).mapIso e

@[simp] lemma shiftIso_hom (e : A ≅ B) : (shiftIso e n).hom = shiftMap e.hom n := rfl
@[simp] lemma shiftIso_inv (e : A ≅ B) : (shiftIso e n).inv = shiftMap e.inv n := rfl

instance (f : A ⟶ B) [IsIso f] : IsIso (shiftMap f n) :=
  inferInstanceAs (IsIso ((shifting C n).map f))

/-- Identity matrix is an isomorphism when degrees and differentials
agree. This helper is useful when cells definitionally share the same
indices and underlying objects, and it avoids transport. -/
def sameIso (A : Cell C) {deg : A.ι → ℤ}
    {d : ∀ i j, A.X i ⟶ℤ A.X j} {dg dd}
    (h : ∀ i, A.deg i = deg i) (g : ∀ i j, A.d i j = d i j) :
    A ≅ Cell.mk A.ι deg A.X d dg dd where
  hom := {
    f := delta A.X
    f_deg := by simp [h]; exact fun _ _ hij => delta_of_ne _ (ne_of_apply_ne _ hij)
    comm := by intro i k; simp [g]
  }
  inv := {
    f := delta A.X
    f_deg := by simp [h]; exact fun _ _ hij => delta_of_ne _ (ne_of_apply_ne _ hij)
    comm := by intro i k; simp [g]
  }
  hom_inv_id := Hom.ext fun _ _ => delta_comp ..
  inv_hom_id := Hom.ext fun _ _ => delta_comp ..

def shiftZeroIso (A : Cell C) : A.shift 0 ≅ A :=
  sameIso _ (by simp) (by simp)

def shiftAddIso (A : Cell C) (m n : ℤ) :
    A.shift (m + n) ≅ (A.shift m).shift n :=
  sameIso _ (by simp [add_assoc]) (by simp [Cx.sign_add, ← mul_smul, mul_comm])

@[simp] lemma shiftZeroIso_hom_f : A.shiftZeroIso.hom.f = delta A.X := rfl
@[simp] lemma shiftZeroIso_inv_f : A.shiftZeroIso.inv.f = delta A.X := rfl
@[simp] lemma shiftAddIso_hom_f (m n : ℤ) : (A.shiftAddIso m n).hom.f = delta A.X := rfl
@[simp] lemma shiftAddIso_inv_f (m n : ℤ) : (A.shiftAddIso m n).inv.f = delta A.X := rfl

/-- Moving a shift across Hom. Both directions are identity matrices
on entries. -/
def slide (m n : ℤ) (h : m + n = 0) :
    (A.shift m ⟶ B) ≃+ (A ⟶ B.shift n) where
  toFun f :=
    { f := f.f
      f_deg := fun i j hij => f.f_deg _ _ (by simp at hij ⊢; omega)
      comm := by
        intro i k
        simp only [shift_d, comp_zsmul, ← Finset.smul_sum]
        erw [f.comm i k]
        simp [show m = -n by omega, ← Finset.smul_sum] }
  invFun f :=
    { f := f.f
      f_deg := fun i j hij => f.f_deg _ _ (by simp at hij ⊢; omega)
      comm := by
        intro i k
        simp only [shift_d, zsmul_comp, ← Finset.smul_sum]
        erw [← f.comm i k]
        simp [show m = -n by omega, ← Finset.smul_sum] }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] lemma slide_f (m n) (h) (f : A.shift m ⟶ B) : (slide m n h f).f = f.f := rfl
@[simp] lemma slide_symm_f (m n) (h) (f : A ⟶ B.shift n) :
    ((slide m n h).symm f).f = f.f := rfl

end shift

/-! ## Mapping cone -/
open Sum (inl inr)

-- Hide the type arguments from discrimination tree indexing; they
-- change when simplifying e.g. `(cone f).ι` to a sum type.
local notation "inl₀" => @Sum.inl (no_index _) (no_index _)
local notation "inr₀" => @Sum.inr (no_index _) (no_index _)

/-- Mapping cone; domain cells indexed by inl. Differential blocks
(redirection notation): LL `-d`, LR `f`, RL `0`, RR `d`. -/
@[implicit_reducible]
def cone (f : A ⟶ B) : Cell C where
  ι := A.ι ⊕ B.ι
  deg := Sum.rec (fun i => A.deg i + 1) B.deg
  X := Sum.rec A.X B.X
  d := Sum.rec
    (fun i => Sum.rec (fun j => -A.d i j) (f.f i))
    (fun i => Sum.rec (fun _ => 0) (B.d i))
  d_deg := by
    rintro (i|i) (j|j) h
    · simp at h
      simp [A.d_deg i j h]
    · simp at h
      exact f.f_deg i j h
    · rfl
    · exact B.d_deg i j h
  dd := by
    rintro (i|i) (j|j) <;> simp [Fintype.sum_sum_type, f.comm]

section cone
variable (f : A ⟶ B)
@[simp] lemma cone_ι : (cone f).ι = (A.ι ⊕ B.ι) := rfl
@[simp] lemma cone_deg_inl (i) : (cone f).deg (inl₀ i) = A.deg i + 1 := rfl
@[simp] lemma cone_deg_inr (i) : (cone f).deg (inr₀ i) = B.deg i := rfl
@[simp] lemma cone_X_inl (i) : (cone f).X (inl₀ i) = A.X i := rfl
@[simp] lemma cone_X_inr (i) : (cone f).X (inr₀ i) = B.X i := rfl
@[simp] lemma cone_d_inl_inl (i j) : (cone f).d (inl₀ i) (inl₀ j) = -A.d i j := rfl
@[simp] lemma cone_d_inl_inr (i j) : (cone f).d (inl₀ i) (inr₀ j) = f.f i j := rfl
@[simp] lemma cone_d_inr_inl (i j) : (cone f).d (inr₀ i) (inl₀ j) = 0 := rfl
@[simp] lemma cone_d_inr_inr (i j) : (cone f).d (inr₀ i) (inr₀ j) = B.d i j := rfl


@[simp] lemma cone_delta_inl (i j) :
    delta (ι := no_index (_)) (cone f).X (inl i) (inl j) = delta A.X i j := by
  obtain rfl | ne := eq_or_ne i j <;> simp_all
@[simp] lemma cone_delta_inr (i j) :
    delta (ι := no_index (_)) (cone f).X (inr i) (inr j) = delta B.X i j := by
  obtain rfl | ne := eq_or_ne i j <;> simp_all

/-- Inclusion into mapping cone. -/
def inCone : B ⟶ cone f where
  f i := Sum.rec (fun _ => 0) (delta B.X i)
  f_deg := by
    rintro i (j|j) h
    · rfl
    · simp at h
      simp [ne_of_apply_ne _ h]
  comm := by
    rintro i (k|k) <;> simp [Fintype.sum_sum_type]

/-- Projection from mapping cone, positive sign. -/
def πCone : cone f ⟶ A.shift 1 where
  f := Sum.rec (delta A.X) (fun _ _ => 0)
  f_deg := by
    rintro (i|i) j h
    · simp at h
      simp [ne_of_apply_ne _ h]
    · rfl
  comm := by
    rintro (i|i) k <;> simp [Fintype.sum_sum_type]

@[simp] lemma inCone_f_inl (i j) : (inCone f).f i (inl₀ j) = 0 := rfl
@[simp] lemma inCone_f_inr (i j) : (inCone f).f i (inr₀ j) = delta B.X i j := rfl
@[simp] lemma πCone_f_inl (i j) : (πCone f).f (inl₀ i) j = delta A.X i j := rfl
@[simp] lemma πCone_f_inr (i j) : (πCone f).f (inr₀ i) j = 0 := rfl

@[reassoc (attr := simp)] lemma inCone_πCone : inCone f ≫ πCone f = 0 := by
  ext; simp [comp_f, Fintype.sum_sum_type]

lemma inCone_comp_f (g : cone f ⟶ D) (i j) :
    (inCone f ≫ g).f i j = g.f (inr i) j := by
  simp [comp_f, Fintype.sum_sum_type]

lemma comp_πCone_f (g : D ⟶ cone f) (i j) :
    (g ≫ πCone f).f i j = g.f i (inl j) := by
  simp [comp_f, Fintype.sum_sum_type]
  exact comp_delta A.X (fun x => g.f i (inl x)) j

/-- Canonical descent through a cone when the composite is zero. -/
def coneDesc (g : B ⟶ D) (h : f ≫ g = 0) : cone f ⟶ D where
  f := Sum.rec (fun _ _ => 0) g.f
  f_deg := by
    rintro (i|i) j e
    · rfl
    · exact g.f_deg i j e
  comm := by
    rintro (i|i) k <;> simp [Fintype.sum_sum_type]
    · exact (congrArg (fun u => u.f i k) h).symm
    · exact g.comm i k

@[simp] lemma coneDesc_f_inl (g : B ⟶ D) (h) (i j) :
    (coneDesc f g h).f (inl₀ i) j = 0 := rfl
@[simp] lemma coneDesc_f_inr (g : B ⟶ D) (h) (i j) :
    (coneDesc f g h).f (inr₀ i) j = g.f i j := rfl
@[reassoc (attr := simp)] lemma inCone_desc (g : B ⟶ D) (h) :
    inCone f ≫ coneDesc f g h = g := by ext; simp [inCone_comp_f]

def coneLift (g : D ⟶ A.shift 1) (h : g ≫ shiftMap f 1 = 0) : D ⟶ cone f where
  f i := Sum.rec (g.f i) (fun _ => 0)
  f_deg := by
    rintro i (j|j) e
    · exact g.f_deg i j e
    · rfl
  comm := by
    rintro i (k|k) <;> simp [Fintype.sum_sum_type]
    · simpa using g.comm i k
    · exact congrArg (fun u => u.f i k) h

@[simp] lemma coneLift_f_inl (g : D ⟶ A.shift 1) (h) (i j) :
    (coneLift f g h).f i (inl₀ j) = g.f i j := rfl
@[simp] lemma coneLift_f_inr (g : D ⟶ A.shift 1) (h) (i j) :
    (coneLift f g h).f i (inr₀ j) = 0 := rfl
@[reassoc (attr := simp)] lemma lift_πCone (g : D ⟶ A.shift 1) (h) :
    coneLift f g h ≫ πCone f = g := by ext; simp [comp_πCone_f]

variable {A' B' : Cell C} (f' : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B')
    (h : a ≫ f' = f ≫ b)

/-- Morphism between cones from a strict square. -/
def coneMap (h : a ≫ f' = f ≫ b) : cone f ⟶ cone f' where
  f := Sum.rec (fun i => Sum.rec (a.f i) (fun _ => 0))
    (fun i => Sum.rec (fun _ => 0) (b.f i))
  f_deg := by
    rintro (i|i) (j|j) e
    · exact a.f_deg i j (by simpa using e)
    · rfl
    · rfl
    · exact b.f_deg i j e
  comm := by
    rintro (i|i) (k|k) <;> simp [Fintype.sum_sum_type]
    · exact a.comm i k
    · exact congrArg (fun u => u.f i k) h
    · exact b.comm i k

@[simp] lemma coneMap_f_inl_inl (i j) :
    (coneMap f f' a b h).f (inl₀ i) (inl₀ j) = a.f i j := rfl
@[simp] lemma coneMap_f_inl_inr (i j) :
    (coneMap f f' a b h).f (inl₀ i) (inr₀ j) = 0 := rfl
@[simp] lemma coneMap_f_inr_inl (i j) :
    (coneMap f f' a b h).f (inr₀ i) (inl₀ j) = 0 := rfl
@[simp] lemma coneMap_f_inr_inr (i j) :
    (coneMap f f' a b h).f (inr₀ i) (inr₀ j) = b.f i j := rfl

@[reassoc (attr := simp)] lemma inCone_coneMap :
    inCone f ≫ coneMap f f' a b h = b ≫ inCone f' := by
  ext i (j|j) <;> rw [inCone_comp_f] <;> simp [comp_f]

@[reassoc (attr := simp)] lemma coneMap_πCone :
    coneMap f f' a b h ≫ πCone f' = πCone f ≫ shiftMap a 1 := by
  ext (i|i) j <;> rw [comp_πCone_f] <;> simp [comp_f]

@[simp] lemma coneMap_id (h0) :
    coneMap f f (𝟙 _) (𝟙 _) h0 = 𝟙 _ := by
  ext (i|i) (j|j) <;> simp

lemma coneMap_comp {A'' B'' : Cell C} (f'' : A'' ⟶ B'')
    (a' : A' ⟶ A'') (b' : B' ⟶ B'') (h') :
    coneMap f f' a b h ≫ coneMap f' f'' a' b' h' =
      coneMap f f'' (a ≫ a') (b ≫ b')
        (by rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]) := by
  ext (i|i) (j|j) <;> simp [comp_f, Fintype.sum_sum_type]

@[simps hom inv] def coneIso (x : A ≅ A') (y : B ≅ B') (w : x.hom ≫ f' = f ≫ y.hom) :
    cone f ≅ cone f' where
  hom := coneMap f f' x.hom y.hom w
  inv := coneMap f' f x.inv y.inv (by
    rw [Iso.inv_comp_eq, ← Category.assoc, w, Category.assoc, y.hom_inv_id, Category.comp_id])
  hom_inv_id := by rw [coneMap_comp]; simp
  inv_hom_id := by rw [coneMap_comp]; simp

instance [IsIso a] [IsIso b] : IsIso (coneMap f f' a b h) :=
  (coneIso f f' (asIso a) (asIso b) h).isIso_hom

end cone

/-- Cell of a pair `(X, Y)` (argument the map `Y ⟶ X`). -/
abbrev pair {X Y : C} (f : Y ⟶ X) : Cell C := cone (singleMap f)

/-- Between cells of pairs. -/
abbrev pairMap {X Y X' Y' : C}
    (f : Y ⟶ X) (f' : Y' ⟶ X') (a : Y ⟶ Y') (b : X ⟶ X') (h : a ≫ f' = f ≫ b) :
    pair f ⟶ pair f' :=
  coneMap _ _ (singleMap a) (singleMap b) (by rw [← singleMap_comp, h, singleMap_comp])

end OAI.NumberTheory.Transcendence.Cell
