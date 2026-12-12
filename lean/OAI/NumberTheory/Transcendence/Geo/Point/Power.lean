module

public import OAI.NumberTheory.Transcendence.Geo.Point.Cart

/-! # Fiber powers in SFT

We construct `power A n` using the binary product API. Projection and
universal property as an absolute scheme (also for the empty power),
over the base, and for points over arbitrary rings.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.SFT

universe u
variable {S T : Scheme.{u}} {A B C : SFT S} {n : ℕ}

/-- Fiber power, indexed by `Fin n`. -/
def power (A : SFT S) : ℕ → SFT S
  | 0 => base S
  | n+1 => A.prod (power A n)

lemma power_zero (A : SFT S) : A.power 0 = base S := rfl
lemma power_succ (A : SFT S) (n : ℕ) : A.power (n+1) = A.prod (A.power n) := rfl

/-- Coordinate on the fiber power. -/
def powerProj (A : SFT S) : {n : ℕ} → Fin n → (A.power n ⟶ A)
  | 0, i => i.elim0
  | n+1, i => Fin.cases (fst A (A.power n)) (fun j => snd A (A.power n) ≫ powerProj A j) i

lemma powerProj_zero (A : SFT S) (n : ℕ) :
    A.powerProj (0 : Fin (n+1)) = fst A (A.power n) := rfl

lemma powerProj_succ (A : SFT S) (i : Fin n) :
    A.powerProj i.succ = snd A (A.power n) ≫ A.powerProj i := rfl

set_option backward.isDefEq.respectTransparency false in
lemma power_hom_ext {f g : T ⟶ (A.power n).X}
    (h₀ : f ≫ (A.power n).π = g ≫ (A.power n).π)
    (h : ∀ i, f ≫ (A.powerProj i).hom = g ≫ (A.powerProj i).hom) : f = g := by
  induction n with
  | zero =>
    change f ≫ 𝟙 _ = g ≫ 𝟙 _ at h₀
    simpa using h₀
  | succ n ih =>
    apply (prod_pb A (A.power n)).hom_ext (h 0)
    apply ih
    · simp only [Category.assoc, Hom.over]; exact h₀
    · intro i
      erw [Category.assoc, Category.assoc]
      exact h i.succ

lemma power_exists_lift (t : T ⟶ S) (a : Fin n → (T ⟶ A.X))
    (h : ∀ i, a i ≫ A.π = t) :
    ∃ f : T ⟶ (A.power n).X,
      f ≫ (A.power n).π = t ∧ ∀ i, f ≫ (A.powerProj i).hom = a i := by
  induction n with
  | zero => exact ⟨t, Category.comp_id t, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨b, hb, hb'⟩ := ih (fun i => a i.succ) (fun i => h i.succ)
    have sq := prod_pb A (A.power n)
    refine ⟨sq.lift (a 0) b ((h 0).trans hb.symm), ?_, ?_⟩
    · exact (sq.lift_fst_assoc _ _ _ A.π).trans (h 0)
    · refine Fin.cases (sq.lift_fst ..) ?_
      exact fun i => (sq.lift_snd_assoc ..).trans (hb' i)

section

variable (t : T ⟶ S) (a : Fin n → (T ⟶ A.X)) (h : ∀ i, a i ≫ A.π = t)

/-- Absolute universal property. -/
def powerLiftHom : T ⟶ (A.power n).X :=
  Classical.choose (power_exists_lift t a h)

@[reassoc (attr := simp)]
lemma powerLiftHom_over : powerLiftHom t a h ≫ (A.power n).π = t :=
  (Classical.choose_spec (power_exists_lift t a h)).1

@[reassoc (attr := simp)]
lemma powerLiftHom_proj (i : Fin n) : powerLiftHom t a h ≫ (A.powerProj i).hom = a i :=
  (Classical.choose_spec (power_exists_lift t a h)).2 i

end

lemma power_ext {f g : B ⟶ A.power n}
    (h : ∀ i, f ≫ A.powerProj i = g ≫ A.powerProj i) : f = g :=
  Hom.ext (power_hom_ext (by simp) (fun i => congrArg Hom.hom (h i)))

/-- Relative universal property. -/
def powerLift (a : Fin n → (B ⟶ A)) : B ⟶ A.power n :=
  ⟨powerLiftHom B.π (fun i => (a i).hom) (fun i => (a i).over), powerLiftHom_over ..⟩

@[reassoc (attr := simp)]
lemma powerLift_proj (a : Fin n → (B ⟶ A)) (i : Fin n) :
    powerLift a ≫ A.powerProj i = a i :=
  Hom.ext (powerLiftHom_proj _ _ (fun i => (a i).over) i)

@[reassoc (attr := simp)]
lemma powerLift_hom_proj (a : Fin n → (B ⟶ A)) (i : Fin n) :
    (powerLift a).hom ≫ (A.powerProj i).hom = (a i).hom :=
  congrArg Hom.hom (powerLift_proj a i)

@[simp] lemma powerLift_powerProj (A : SFT S) (n : ℕ) :
    powerLift A.powerProj = 𝟙 (A.power n) := by
  apply power_ext; simp

lemma comp_powerLift (f : C ⟶ B) (a : Fin n → (B ⟶ A)) :
    f ≫ powerLift a = powerLift (fun i => f ≫ a i) := by
  apply power_ext; simp


/-- Map by a morphism at each coordinate. -/
def powerMap (a : Fin n → (A ⟶ B)) : A.power n ⟶ B.power n :=
  powerLift (fun i => A.powerProj i ≫ a i)

@[reassoc (attr := simp)]
lemma powerMap_proj (a : Fin n → (A ⟶ B)) (i : Fin n) :
    powerMap a ≫ B.powerProj i = A.powerProj i ≫ a i :=
  powerLift_proj _ _

@[reassoc (attr := simp)]
lemma powerMap_hom_proj (a : Fin n → (A ⟶ B)) (i : Fin n) :
    (powerMap a).hom ≫ (B.powerProj i).hom = (A.powerProj i).hom ≫ (a i).hom :=
  congrArg Hom.hom (powerMap_proj a i)

@[simp] lemma powerMap_id (A : SFT S) (n : ℕ) :
    powerMap (fun _ => 𝟙 A) = 𝟙 (A.power n) := by
  apply power_ext; simp

lemma powerMap_comp (a : Fin n → (A ⟶ B)) (b : Fin n → (B ⟶ C)) :
    powerMap (fun i => a i ≫ b i) = powerMap a ≫ powerMap b := by
  apply power_ext; simp

lemma power_property (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.IsStableUnderBaseChange] (h : P A.π) (n : ℕ) : P (A.power n).π := by
  induction n with
  | zero => exact P.id_mem S
  | succ n ih =>
    exact P.comp_mem _ _ (P.of_isPullback (prod_pb A (A.power n)).flip ih) h


/-! ## Points -/

variable {R : Type u} [CommRing R] {s : S.pt R}

lemma power_pt_hom_ext {x y : (A.power n).X.pt R}
    (h₀ : (A.power n).π.pt x = (A.power n).π.pt y)
    (h : ∀ i, (A.powerProj i).hom.pt x = (A.powerProj i).hom.pt y) : x = y :=
  Scheme.pt.ext (power_hom_ext (congrArg Scheme.pt.hom h₀)
    (fun i => congrArg Scheme.pt.hom (h i)))

lemma power_pt_ext {x y : (A.power n).pt s}
    (h : ∀ i, (A.powerProj i).pt x = (A.powerProj i).pt y) : x = y :=
  Subtype.ext (power_pt_hom_ext (x.property.trans y.property.symm)
    (fun i => congrArg Subtype.val (h i)))

/-- Make a point. -/
def powerPt (a : Fin n → A.pt s) : (A.power n).pt s :=
  ⟨⟨powerLiftHom s.hom (fun i => (a i).val.hom)
    (fun i => congrArg Scheme.pt.hom (a i).property)⟩,
    Scheme.pt.ext (powerLiftHom_over _ _ (fun i => congrArg Scheme.pt.hom (a i).property))⟩

@[simp] lemma powerPt_proj (a : Fin n → A.pt s) (i : Fin n) :
    (A.powerProj i).pt (powerPt a) = a i :=
  Subtype.ext (Scheme.pt.ext
    (powerLiftHom_proj _ _ (fun i => congrArg Scheme.pt.hom (a i).property) i))

@[simp] lemma powerPt_hom_proj (a : Fin n → A.pt s) (i : Fin n) :
    (A.powerProj i).hom.pt (powerPt a).val = (a i).val :=
  congrArg Subtype.val (powerPt_proj a i)


@[simp] lemma powerPt_powerProj (x : (A.power n).pt s) :
    powerPt (fun i => (A.powerProj i).pt x) = x := by
  apply power_pt_ext; simp

lemma powerLift_pt (a : Fin n → (B ⟶ A)) (x : B.pt s) :
    (powerLift a).pt x = powerPt (fun i => (a i).pt x) := by
  apply power_pt_ext
  intro i
  rw [powerPt_proj, ← pt_comp, powerLift_proj]

@[simp] lemma powerMap_powerPt (a : Fin n → (A ⟶ B)) (x : Fin n → A.pt s) :
    (powerMap a).pt (powerPt x) = powerPt (fun i => (a i).pt (x i)) := by
  simp [powerMap, powerLift_pt]

end AlgebraicGeometry.SFT
