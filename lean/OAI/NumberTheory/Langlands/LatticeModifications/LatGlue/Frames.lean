module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatGlue.Cocycle
public import OAI.NumberTheory.Langlands.LatticeModifications.LatGlue.Cover.Sections
public import OAI.NumberTheory.Langlands.LatticeModifications.LatGauge

/-!
# Ghost frames for patching

We consider a family of ghost frames on principal opens whose transition
matrices on overlaps are regular. They define a Witt cocycle; applying the
patching lemma to it and its dual we construct global sections which
locally form bases.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.LatGlue
open AG _root_.WittVector Matrix

variable {k : Type} [CommRing k] {p n : ℕ} [Fact p.Prime] {A B C : CommAlgCat.{0} k}

abbrev G (p n : ℕ) [Fact p.Prime] (A : CommAlgCat.{0} k) := Mat n (Ghost p A)

def imb : W p n A →+* G p n A := (algebraMap _ _).mapMatrix

def restrict (f : A ⟶ B) : G p n A →+* G p n B :=
  (Ghost.res f).mapMatrix

lemma restrict_comp (f : A ⟶ B) (g : B ⟶ C) (x : G p n A) :
    restrict g (restrict f x) = restrict (f ≫ g) x :=
  Matrix.ext fun _ _ ↦ Ghost.res_comp ..

lemma restrict_imb (f : A ⟶ B) (x : W p n A) :
    restrict f (imb x) = imb (res f x) :=
  Matrix.ext fun _ _ ↦ Ghost.map_witt ..

lemma imb_injective [ZeroCast k p] [PerfectRing A p] :
    Function.Injective (imb : W p n A →+* _) :=
  fun _ _ h ↦ Matrix.ext fun i j ↦
    Ghost.witt_injective p A (congrArg (fun m ↦ m i j) h)

variable {ι : Type} {s : ι → A}

lemma Cover.mat [ZeroCast k p] [PerfectRing k p] [PerfectRing A p]
    (hs : Cover s) (x : ∀ i, G p n (AwayAlg (s i)))
    (h : ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (f : A ⟶ B) (i j) (hi hj),
      restrict (liftAway _ f hi) (x i) = restrict (liftAway _ f hj) (x j)) :
    ∃ y : G p n A, ∀ i, restrict (toAway (s i)) y = x i := by
  choose y hy using fun a b ↦ hs.glue (X := Ghost.space p k) p (fun i ↦ x i a b)
    (fun f i j hi hj ↦ congrArg (fun m ↦ m a b) (h f i j hi hj))
  exact ⟨of y, fun i ↦ Matrix.ext fun a b ↦ hy a b i⟩

def Cocycle.dual (c : Cocycle p n s) : Cocycle p n s where
  change f i j hi hj := (c.change f j i hj hi).transpose
  self _ _ _ := by rw [c.self, transpose_one]
  comp _ _ _ _ _ _ _ := by rw [← transpose_mul, c.comp]
  nat f g i j hi hj := by rw [← c.nat f g j i hj hi]; rfl

variable (p n) in
abbrev Frames (s : ι → A) := ∀ i, MatUnit n (Ghost p (AwayAlg (s i)))

variable (g : Frames p n s)

def Compatible : Prop :=
  ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (f : A ⟶ B) (i j) (hi hj),
    ∃ x, restrict (liftAway _ f hi) (g i).val * imb x =
      restrict (liftAway _ f hj) (g j).val

variable [ZeroCast k p]

lemma compatible_cocycle (hg : Compatible g) :
    ∃ c : Cocycle p n s,
    ∀ {B : CommAlgCat.{0} k} [PerfectRing B p] (f : A ⟶ B) (i j) (hi hj),
      restrict (liftAway _ f hi) (g i).val * imb (c.change f i j hi hj) =
        restrict (liftAway _ f hj) (g j).val := by
  unfold Compatible at hg
  choose x hx using @hg
  refine ⟨⟨x, ?_, ?_, ?_⟩, hx⟩
  · intro B _ f i hi
    apply imb_injective
    apply ((g i).isUnit.map (restrict (liftAway _ f hi))).mul_left_cancel
    rw [hx, map_one, mul_one]
  · intro B _ f i j l hi hj hl
    apply imb_injective
    apply ((g i).isUnit.map (restrict (liftAway _ f hi))).mul_left_cancel
    rw [map_mul, ← mul_assoc, hx, hx, hx]
  · intro B C _ _ f φ i j hi hj
    have e (l) (hl : IsUnit (f (s l))) :
        liftAway (s l) (f ≫ φ) (hl.map φ.hom) = liftAway _ f hl ≫ φ := by
      erw [← cancel_epi (toAway _), toAway_liftAway, toAway_liftAway_assoc]
    apply imb_injective
    apply ((g i).isUnit.map (restrict (liftAway _ (f ≫ φ) (hi.map φ.hom)))).mul_left_cancel
    erw [hx, ← restrict_imb, e i hi, e j hj, ← restrict_comp, ← map_mul, hx, restrict_comp]

variable [PerfectRing k p] [PerfectRing A p] [Finite ι]

lemma columns (hs : Cover s) (hg : Compatible g) (l : ι) :
    ∃ (x : G p n A) (u : Tuple p n s), IsUnit (u l) ∧
      ∀ i, restrict (toAway (s i)) x = (g i).val * imb (u i) := by
  obtain ⟨c,hc⟩ := compatible_cocycle g hg
  obtain ⟨u,h,hu⟩ := c.sections hs l
  obtain ⟨x,hx⟩ := hs.mat (fun i ↦ (g i).val * imb (u i)) (by
    intro B _ f i j hi hj
    rw [map_mul, map_mul, restrict_imb, restrict_imb, ← ev, ← ev,
      h f i j hi hj, map_mul, ← mul_assoc, hc])
  exact ⟨x,u,hu,hx⟩

lemma rows (hs : Cover s) (hg : Compatible g) (l : ι) :
    ∃ (x : G p n A) (u : Tuple p n s), IsUnit (u l) ∧
      ∀ i, restrict (toAway (s i)) x * (g i).val = imb (u i) := by
  obtain ⟨c,hc⟩ := compatible_cocycle g hg
  obtain ⟨v,h,hv⟩ := c.dual.sections hs l
  let u : Tuple p n s := fun i ↦ (v i).transpose
  let y (i) := imb (u i) * (g i).inv
  have e (i) : y i * (g i).val = imb (u i) := by unfold y; rw [ mul_assoc,
    (g i).inv_val, mul_one]
  obtain ⟨x,hx⟩ := hs.mat y (by
    intro B _ f i j hi hj
    have hu : ev s f i hi (u i) = ev s f j hj (u j) * c.change f j i hj hi := by
      change (ev s f i hi (v i))ᵀ = _
      rw [h f i j hi hj, transpose_mul]
      rfl
    apply ((g i).isUnit.map (restrict (liftAway _ f hi))).mul_right_cancel
    rw [← map_mul, e, restrict_imb, ← hc f j i hj hi, ← mul_assoc,
      ← map_mul, e, restrict_imb, ← map_mul]
    exact congrArg imb hu)
  refine ⟨x,u,?_,fun i ↦ by rw [hx, e]⟩
  rw [isUnit_iff_isUnit_det] at hv ⊢
  rwa [det_transpose]

end OAI.NumberTheory.Langlands.LatticeModifications.LatGlue
