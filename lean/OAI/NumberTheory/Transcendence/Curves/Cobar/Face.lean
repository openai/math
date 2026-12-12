module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.Data.Fin.SuccPred
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# The path cosimplicial object

Cofaces in any Cartesian monoidal category. The k-th term is `pw U k`,
a left-associated product from the unit. Also a relative version
X × pw U k for X over U.

`face x y` : collapse simplicial **time** t_j=t_{j+1}, with values y
at maximal time, x at minimal time. We use the convention slots 0...(k−1)
in **decreasing** time order. Numbering cofaces from zero (0 inserts y;
last inserts x).

`rface x h` : relative; the value y is supplied by h : X → U.

The identities needed to normalize the cellular cobar construction
are expressed via `reset x j`, setting slot j to x.

Finally, the relative object for X = U has an extra codegeneracy
dropping the parameter slot X; this gives contractibility back to
the point x.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cobar
open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
variable {X Y Z U V : C}
variable {k : ℕ}

/-- Power, left-associated from unit. -/
@[implicit_reducible] def pw (U : C) : ℕ → C
  | 0 => 𝟙_ C
  | k+1 => pw U k ⊗ U

/-- Get a slot. -/
def get (U : C) : ∀ {k}, Fin k → (pw U k ⟶ U)
  | 0 => Fin.elim0
  | k+1 => Fin.lastCases (snd (pw U k) U) (fun i => fst (pw U k) U ≫ get U i)

lemma pw_zero (U : C) : pw U 0 = 𝟙_ C := rfl
lemma pw_succ (U : C) (k : ℕ) : pw U (k+1) = pw U k ⊗ U := rfl

lemma get_last (U : C) (k : ℕ) :
    get U (Fin.last k) = snd (pw U k) U := by simp only [get, Fin.lastCases_last]

lemma get_castSucc (U : C) (i : Fin k) :
    get U i.castSucc = fst (pw U k) U ≫ get U i := by
  simp only [get, Fin.lastCases_castSucc]

lemma pw_ext {f g : X ⟶ pw U k} (h : ∀ i, f ≫ get U i = g ≫ get U i) : f = g := by
  induction k with
  | zero => exact toUnit_unique _ _
  | succ k ih =>
    refine hom_ext _ _ (ih fun i => ?_) ?_
    · simpa only [get_castSucc, Category.assoc] using h i.castSucc
    · simpa only [get_last] using h (Fin.last k)

/-- Assemble by slots. -/
def pack : ∀ {k}, (Fin k → (X ⟶ U)) → (X ⟶ pw U k)
  | 0, _ => toUnit X
  | k+1, f => lift (pack (fun i : Fin k => f i.castSucc)) (f (Fin.last k))

@[reassoc (attr := simp)] lemma pack_get (f : Fin k → (X ⟶ U)) (i : Fin k) :
    pack f ≫ get U i = f i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [pack]
    induction i using Fin.lastCases with
    | last => rw [get_last, lift_snd]
    | cast i => rw [get_castSucc, lift_fst_assoc, ih]

def pwMap (f : U ⟶ V) (k : ℕ) : pw U k ⟶ pw V k :=
  pack (fun i => get U i ≫ f)

@[reassoc (attr := simp)] lemma pwMap_get (f : U ⟶ V) (i : Fin k) :
    pwMap f k ≫ get V i = get U i ≫ f := pack_get _ _

@[simp] lemma pwMap_id (U : C) (k : ℕ) : pwMap (𝟙 U) k = 𝟙 _ :=
  pw_ext (by simp)

lemma pwMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (k : ℕ) :
    pwMap (f ≫ g) k = pwMap f k ≫ pwMap g k :=
  pw_ext (by simp)

lemma pwMap_zero (f : U ⟶ V) : pwMap f 0 = 𝟙 (𝟙_ C) :=
  toUnit_unique _ _

lemma pwMap_succ (f : U ⟶ V) (k : ℕ) :
    pwMap f (k+1) = pwMap f k ⊗ₘ f := by
  refine pw_ext (fun i => ?_)
  rw [pwMap_get]
  induction i using Fin.lastCases with
  | last => rw [get_last, get_last, tensorHom_snd]
  | cast i => rw [get_castSucc, get_castSucc, tensorHom_fst_assoc, pwMap_get, Category.assoc]

/-! ## Index combinatorics -/

/-- Slot as position including endpoints. -/
def pos (i : Fin k) : Fin (k+2) := i.castSucc.succ
@[simp] lemma val_pos (i : Fin k) : (pos i).val = i.val + 1 := rfl

variable {M : Type*}

/-- Slot extension: [y, slots..., x]. -/
def extend (x y : M) (f : Fin k → M) : Fin (k+2) → M :=
  Fin.cases y (Fin.lastCases x f)

@[simp] lemma extend_zero (x y : M) (f : Fin k → M) : extend x y f 0 = y := rfl

@[simp] lemma extend_pos (x y : M) (f : Fin k → M) (i : Fin k) :
    extend x y f (pos i) = f i := by simp [pos, extend]

@[simp] lemma extend_last (x y : M) (f : Fin k → M) :
    extend x y f (Fin.last _) = x := by
  change extend x y f (Fin.last k).succ = x
  simp only [extend, Fin.cases_succ, Fin.lastCases_last]

@[elab_as_elim] lemma pos_cases {P : Fin (k+2) → Prop} (zero : P 0)
    (last : P (Fin.last _)) (mid : ∀ i, P (pos i)) (a : Fin (k+2)) : P a := by
  induction a using Fin.cases with
  | zero => exact zero
  | succ a =>
    induction a using Fin.lastCases with
    | last => exact last
    | cast i => exact mid i

lemma predAbove_twice {a b : Fin (k+2)} (h : a ≤ b) (i : Fin (k+4)) :
    b.predAbove (a.castSucc.predAbove i) = a.predAbove (b.succ.predAbove i) :=
  congrArg (fun f => SimplexCategory.Hom.toOrderHom f i) (SimplexCategory.σ_comp_σ h)

/-! ## Absolute cofaces -/

variable (x y : 𝟙_ C ⟶ U)

def coord : Fin (k+2) → (pw U k ⟶ U) :=
  extend (toUnit _ ≫ x) (toUnit _ ≫ y) (get U)

@[simp] lemma coord_zero : coord (k := k) x y 0 = toUnit _ ≫ y := rfl
@[simp] lemma coord_last : coord (k := k) x y (Fin.last _) = toUnit _ ≫ x :=
  extend_last _ _ _
@[simp] lemma coord_pos (i : Fin k) : coord x y (pos i) = get U i :=
  extend_pos _ _ _ _

/-- Path coface. -/
def face (a : Fin (k+2)) : pw U k ⟶ pw U (k+1) :=
  pack (fun i => coord x y (a.predAbove (pos i)))

@[reassoc (attr := simp)] lemma face_get (a : Fin (k+2)) (i : Fin (k+1)) :
    face x y a ≫ get U i = coord x y (a.predAbove (pos i)) :=
  pack_get _ _

@[reassoc (attr := simp)] lemma face_coord (a : Fin (k+2)) (c : Fin (k+3)) :
    face x y a ≫ coord x y c = coord x y (a.predAbove c) := by
  induction c using pos_cases <;> simp

@[reassoc] lemma face_face {a b : Fin (k+2)} (h : a ≤ b) :
    face x y b ≫ face x y a.castSucc = face x y a ≫ face x y b.succ :=
  pw_ext (by simp [predAbove_twice h])

variable {x y} {x' y' : 𝟙_ C ⟶ V}

@[reassoc] lemma pwMap_coord (f : U ⟶ V) (hx : x ≫ f = x') (hy : y ≫ f = y')
    (c : Fin (k+2)) : pwMap f k ≫ coord x' y' c = coord x y c ≫ f := by
  induction c using pos_cases <;> simp [hx, hy]

@[reassoc] lemma face_pwMap (f : U ⟶ V) (hx : x ≫ f = x') (hy : y ≫ f = y')
    (a : Fin (k+2)) :
    face x y a ≫ pwMap f (k+1) = pwMap f k ≫ face x' y' a :=
  pw_ext (by simp [pwMap_coord f hx hy])

/-! ## Compatibility across categories -/

variable {D : Type*} [Category* D] [CartesianMonoidalCategory D]
variable (F : C ⥤ D) {W : D}

/-- Map to power over a functor, even without product preservation. -/
def pwAlong (f : F.obj U ⟶ W) (k : ℕ) : F.obj (pw U k) ⟶ pw W k :=
  pack (fun i => F.map (get U i) ≫ f)

@[reassoc (attr := simp)] lemma pwAlong_get (f : F.obj U ⟶ W) (i : Fin k) :
    pwAlong F f k ≫ get W i = F.map (get U i) ≫ f := pack_get _ _

@[reassoc] lemma pwAlong_coord (f : F.obj U ⟶ W) {x' y' : 𝟙_ D ⟶ W}
    (hx : F.map x ≫ f = toUnit _ ≫ x') (hy : F.map y ≫ f = toUnit _ ≫ y')
    (c : Fin (k+2)) :
    pwAlong F f k ≫ coord x' y' c = F.map (coord x y c) ≫ f := by
  induction c using pos_cases <;> simp [hx, hy]

@[reassoc] lemma face_pwAlong (f : F.obj U ⟶ W) {x' y' : 𝟙_ D ⟶ W}
    (hx : F.map x ≫ f = toUnit _ ≫ x') (hy : F.map y ≫ f = toUnit _ ≫ y')
    (a : Fin (k+2)) :
    F.map (face x y a) ≫ pwAlong F f (k+1) = pwAlong F f k ≫ face x' y' a :=
  pw_ext (by simp [pwAlong_coord F f hx hy, ← Functor.map_comp_assoc])

lemma pwAlong_zero (f : F.obj U ⟶ W) :
    pwAlong F f 0 = toUnit (F.obj (𝟙_ C)) :=
  toUnit_unique _ _

lemma pwAlong_succ (f : F.obj U ⟶ W) (k : ℕ) :
    pwAlong F f (k+1) = prodComparison F (pw U k) U ≫ (pwAlong F f k ⊗ₘ f) := by
  refine pw_ext (fun i => ?_)
  rw [pwAlong_get, Category.assoc]
  induction i using Fin.lastCases with
  | last => rw [get_last, get_last, tensorHom_snd, prodComparison_snd_assoc]
  | cast i =>
    rw [get_castSucc, get_castSucc, tensorHom_fst_assoc, pwAlong_get, prodComparison_fst_assoc,
      F.map_comp, Category.assoc]

instance [F.Monoidal] (f : F.obj U ⟶ W) [IsIso f] (k : ℕ) :
    IsIso (pwAlong F f k) := by
  induction k with
  | zero =>
    rw [pwAlong_zero, toUnit_unique (toUnit _) (Functor.OplaxMonoidal.η F)]
    infer_instance
  | succ k ih =>
    rw [pwAlong_succ, ← Functor.OplaxMonoidal.δ_of_cartesianMonoidalCategory]
    infer_instance

/-! ## Relative cofaces -/

variable (x y) (h : X ⟶ U)

def rcoord : Fin (k+2) → (X ⊗ pw U k ⟶ U) :=
  extend (toUnit _ ≫ x) (fst _ _ ≫ h) (fun i => snd _ _ ≫ get U i)

@[simp] lemma rcoord_zero : rcoord (k := k) x h 0 = fst _ _ ≫ h := rfl
@[simp] lemma rcoord_last : rcoord (k := k) x h (Fin.last _) = toUnit _ ≫ x :=
  extend_last _ _ _
@[simp] lemma rcoord_pos (i : Fin k) : rcoord x h (pos i) = snd _ _ ≫ get U i :=
  extend_pos _ _ _ _

def rface (a : Fin (k+2)) : X ⊗ pw U k ⟶ X ⊗ pw U (k+1) :=
  lift (fst _ _) (pack (fun i => rcoord x h (a.predAbove (pos i))))

@[reassoc (attr := simp)] lemma rface_fst (a : Fin (k+2)) :
    rface x h a ≫ fst _ _ = fst _ _ := lift_fst _ _

@[reassoc (attr := simp)] lemma rface_get (a : Fin (k+2)) (i : Fin (k+1)) :
    rface x h a ≫ snd _ _ ≫ get U i = rcoord x h (a.predAbove (pos i)) := by
  simp [rface]

@[reassoc (attr := simp)] lemma rface_rcoord (a : Fin (k+2)) (c : Fin (k+3)) :
    rface x h a ≫ rcoord x h c = rcoord x h (a.predAbove c) := by
  induction c using pos_cases <;> simp

lemma pw_ext₂ {f g : Y ⟶ X ⊗ pw U k} (h₁ : f ≫ fst _ _ = g ≫ fst _ _)
    (h₂ : ∀ i, f ≫ snd _ _ ≫ get U i = g ≫ snd _ _ ≫ get U i) : f = g :=
  hom_ext _ _ h₁ (pw_ext (fun i => by rw [Category.assoc, Category.assoc, h₂]))

@[reassoc] lemma rface_rface {a b : Fin (k+2)} (hab : a ≤ b) :
    rface x h b ≫ rface x h a.castSucc = rface x h a ≫ rface x h b.succ :=
  pw_ext₂ (by simp) (by simp [predAbove_twice hab])

@[reassoc] lemma whisker_rcoord {h' : Y ⟶ U} (f : X ⟶ Y) (hf : f ≫ h' = h)
    (c : Fin (k+2)) :
    f ▷ pw U k ≫ rcoord x h' c = rcoord x h c := by
  induction c using pos_cases <;> simp [hf]

@[reassoc] lemma rface_natural {h' : Y ⟶ U} (f : X ⟶ Y) (hf : f ≫ h' = h)
    (a : Fin (k+2)) :
    f ▷ pw U k ≫ rface x h' a = rface x h a ≫ f ▷ pw U (k+1) :=
  pw_ext₂ (by simp) (by simp [whisker_rcoord x h _ hf])

@[reassoc] lemma assoc_rcoord (Z : C) (c : Fin (k+2)) :
    (α_ Z X (pw U k)).hom ≫ snd _ _ ≫ rcoord x h c =
      rcoord x (snd Z X ≫ h) c := by
  induction c using pos_cases <;> simp

@[reassoc] lemma rface_assoc (Z : C) (a : Fin (k+2)) :
    rface x (snd Z X ≫ h) a ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ Z ◁ rface x h a :=
  hom_ext _ _ (by simp) (pw_ext₂ (by simp) (by simp [assoc_rcoord]))

@[reassoc] lemma snd_coord (X : C) (c : Fin (k+2)) :
    snd X _ ≫ coord x y c = rcoord x (toUnit X ≫ y) c := by
  induction c using pos_cases <;> simp

lemma rface_const (X : C) (a : Fin (k+2)) :
    rface x (toUnit X ≫ y) a = X ◁ face x y a :=
  pw_ext₂ (by simp) (by simp [snd_coord])

@[reassoc] lemma rface_leftUnitor (a : Fin (k+2)) :
    rface x y a ≫ (λ_ _).hom = (λ_ _).hom ≫ face x y a := by
  have e := rface_const x y (𝟙_ C) a
  rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp] at e
  rw [e, leftUnitor_naturality]

lemma first_left :
    face (k := 0) x y 0 ≫ (λ_ U).hom = y := by
  erw [leftUnitor_hom, ← get_last U 0, face_get]
  change toUnit _ ≫ y = y
  rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]

lemma first_right :
    face (k := 0) x y 1 ≫ (λ_ U).hom = x := by
  erw [leftUnitor_hom, ← get_last U 0, face_get]
  change toUnit _ ≫ x = x
  rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]

lemma first_self : face (k := 0) x x 0 = face (k := 0) x x 1 := rfl

/-! ## Resets

For each i and coface a, after resetting i then applying a, the output
is fixed by some reset j.

Conversely, applying a then resetting j, this ignores some input slot i
except when a = j or j+1; these two exceptional cases agree.
-/

def reset (i : Fin k) : pw U k ⟶ pw U k :=
  pack (fun j => if j = i then toUnit _ ≫ x else get U j)

lemma reset_get (i j : Fin k) :
    reset x i ≫ get U j = if j = i then toUnit _ ≫ x else get U j :=
  pack_get _ _

lemma reset_castSucc (i : Fin k) :
    reset x i.castSucc = reset x i ▷ U := by
  refine pw_ext (fun j => ?_)
  rw [reset_get]
  induction j using Fin.lastCases with
  | last => rw [get_last, ite_eq_right (Fin.castSucc_ne_last _).symm, whiskerRight_snd]
  | cast j =>
    rw [get_castSucc, whiskerRight_fst_assoc, reset_get]
    by_cases h : j = i <;> simp [h]
    rfl

lemma reset_last :
    reset x (Fin.last k) = pw U k ◁ (toUnit U ≫ x) := by
  refine pw_ext (fun j => ?_)
  rw [reset_get]
  induction j using Fin.lastCases with
  | last => rw [get_last, ite_eq_left rfl, whiskerLeft_snd]; simp; rfl
  | cast j => rw [get_castSucc, ite_eq_right (Fin.castSucc_ne_last _), whiskerLeft_fst_assoc]

lemma reset_rcoord_ne (i : Fin k) (c : Fin (k+2)) (hc : c ≠ pos i) :
    X ◁ reset x i ≫ rcoord x h c = rcoord x h c := by
  induction c using pos_cases with
  | zero => simp
  | last => simp
  | mid j => rw [rcoord_pos, whiskerLeft_snd_assoc, reset_get,
      ite_eq_right (mt (congrArg pos) hc)]

lemma reset_rcoord (i : Fin k) :
    X ◁ reset x i ≫ rcoord x h (pos i) = toUnit _ ≫ x := by
  simp [reset_get]

lemma exists_reset_out (i : Fin k) (a : Fin (k+2)) :
    ∃ j : Fin (k+1), a.predAbove (pos j) = pos i := by
  obtain ⟨c, hc⟩ := Fin.predAbove_surjective a (pos i)
  induction c using pos_cases with
  | zero => simpa [pos] using hc.symm
  | last =>
    rw [Fin.predAbove_right_last] at hc
    have := congrArg Fin.val hc
    simp only [Fin.val_last, val_pos] at this
    omega
  | mid j => exact ⟨j, hc⟩

lemma reset_out {i : Fin k} {j : Fin (k+1)} {a : Fin (k+2)}
    (hij : a.predAbove (pos j) = pos i) :
    X ◁ reset x i ≫ rface x h a ≫ X ◁ reset x j =
      X ◁ reset x i ≫ rface x h a := by
  refine pw_ext₂ (by simp) (fun l => ?_)
  simp only [Category.assoc, whiskerLeft_snd_assoc, reset_get]
  split
  · subst l
    simp [hij, reset_get]
  · rfl

private lemma val_pred (p : Fin k) (c : Fin (k+1)) :
    (p.predAbove c).val = if p.val < c.val then c.val - 1 else c.val := by
  simp [Fin.predAbove, Fin.lt_def, apply_dite Fin.val]

lemma exists_reset_in (j : Fin (k+1)) (a : Fin (k+2))
    (ha : a ≠ j.castSucc) (ha' : a ≠ j.succ) :
    ∃ i : Fin k, ∀ l : Fin (k+1), l ≠ j → a.predAbove (pos l) ≠ pos i := by
  replace ha : a.val ≠ j.val := fun e => ha (Fin.ext e)
  replace ha' : a.val ≠ j.val + 1 := fun e => ha' (Fin.ext e)
  let i := if a.val < j.val then j.val - 1 else j.val
  let i' : Fin k := ⟨i, by dsimp [i]; split <;> omega⟩
  refine ⟨i', fun l h e => ?_⟩
  have hne : l.val ≠ j.val := fun hval => h (Fin.ext hval)
  have e' : (if a.val < l.val + 1 then l.val + 1 - 1 else l.val + 1) = i + 1 :=
    (val_pred a (pos l)).symm.trans (congrArg Fin.val e)
  dsimp only [i] at e'
  split_ifs at e' <;> omega

lemma reset_in {i : Fin k} {j : Fin (k+1)} {a : Fin (k+2)}
    (hij : ∀ l : Fin (k+1), l ≠ j → a.predAbove (pos l) ≠ pos i) :
    X ◁ reset x i ≫ rface x h a ≫ X ◁ reset x j =
      rface x h a ≫ X ◁ reset x j := by
  refine pw_ext₂ (by simp) (fun l => ?_)
  simp only [Category.assoc, whiskerLeft_snd_assoc, reset_get]
  split
  · simp
  · rw [rface_get, reset_rcoord_ne _ _ _ _ (hij _ ‹_›)]

lemma reset_cancel (j : Fin (k+1)) :
    rface x h j.castSucc ≫ X ◁ reset x j = rface x h j.succ ≫ X ◁ reset x j := by
  refine pw_ext₂ (by simp) (fun l => ?_)
  simp only [Category.assoc, whiskerLeft_snd_assoc, reset_get]
  split
  · simp
  · rename_i hne
    have hne' : l.val ≠ j.val := fun hval => hne (Fin.ext hval)
    have e : j.castSucc.predAbove (pos l) = j.succ.predAbove (pos l) := by
      apply Fin.ext
      have hval : (if j.val < l.val + 1 then l.val + 1 - 1 else l.val + 1) =
          (if j.val + 1 < l.val + 1 then l.val + 1 - 1 else l.val + 1) := by
        rcases lt_or_gt_of_ne hne' with hlt | hlt
        · have h₁ : ¬j.val < l.val + 1 := by omega
          have h₂ : ¬j.val + 1 < l.val + 1 := by omega
          rw [ite_eq_right h₁, ite_eq_right h₂]
        · have h₁ : j.val < l.val + 1 := by omega
          have h₂ : j.val + 1 < l.val + 1 := by omega
          rw [ite_eq_left h₁, ite_eq_left h₂]
      exact (val_pred j.castSucc (pos l)).trans (hval.trans (val_pred j.succ (pos l)).symm)
    rw [rface_get, rface_get, e]

/-! ## Extra codegeneracy of the universal path -/

/-- Forget parameter and promote first slot to parameter. -/
def extra (U : C) (k : ℕ) : U ⊗ pw U (k+1) ⟶ U ⊗ pw U k :=
  lift (snd _ _ ≫ get U 0) (pack (fun i => snd _ _ ≫ get U i.succ))

lemma extra_rcoord (c : Fin (k+2)) :
    extra U k ≫ rcoord x (𝟙 U) c = rcoord x (𝟙 U) c.succ := by
  induction c using pos_cases with
  | zero =>
    rw [rcoord_zero, Category.comp_id, extra, lift_fst]
    exact (rcoord_pos x (𝟙 U) (0 : Fin (k+1))).symm
  | last => simp
  | mid i =>
    rw [rcoord_pos, extra, lift_snd_assoc, pack_get]
    exact (rcoord_pos x (𝟙 U) i.succ).symm

lemma extra_ext {f g : X ⟶ U ⊗ pw U k}
    (h : ∀ c, f ≫ rcoord x (𝟙 U) c = g ≫ rcoord x (𝟙 U) c) : f = g :=
  pw_ext₂ (by simpa using h 0) (fun i => by simpa using h (pos i))

lemma zero_extra : rface x (𝟙 U) 0 ≫ extra U k = 𝟙 _ :=
  extra_ext x (by simp [extra_rcoord])

lemma succ_extra (a : Fin (k+2)) :
    rface x (𝟙 U) a.succ ≫ extra U (k+1) = extra U k ≫ rface x (𝟙 U) a :=
  extra_ext x (by simp [extra_rcoord])

lemma one_extra :
    rface x (𝟙 U) 1 ≫ extra U 0 = (toUnit U ≫ x) ▷ pw U 0 := by
  refine pw_ext₂ ?_ (fun i => i.elim0)
  rw [Category.assoc, extra, lift_fst, rface_get, whiskerRight_fst, comp_toUnit_assoc]
  rfl

end OAI.NumberTheory.Transcendence.Curves.Cobar
