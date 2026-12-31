module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.DeckSections
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Resm

/-!
# Descent data on module-valued presheaves

Deck.Down extends a presheaf downstairs by action on every arrow of
the quotient. It gives an action of the deck group on global sections,
with invariants the sections of the extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck

open CategoryTheory Opposite

universe u
variable {k : Type} [CommRing k] {D : Display k} {G : Type} [Group G] (S : Deck D G)
variable {R : Type*} [CommRing R]

/-- Descent data on a module presheaf. -/
@[ext]
structure Down (P : D.Testᵒᵖ ⥤ ModuleCat.{u} R) where
  res {X Y} (f : S.Arr X Y) : VAt P Y →ₗ[R] VAt P X
  res_comp {X Y Z} (f : S.Arr X Y) (g : S.Arr Y Z) (x) :
    res (S.comp f g) x = res f (res g x)
  res_unit {X Y} (f : X ⟶ Y) (x) : res (S.unit f) x = resm P f x

theorem factor_arr {X Y} (f : S.Arr X Y) :
    ∃ g a, f = S.comp (S.shift' g X) (S.unit a) := ⟨_, S.factor _ f rfl⟩

namespace Down

variable {S} {P Q : D.Testᵒᵖ ⥤ ModuleCat.{u} R} (A : S.Down P)
variable {X Y Z : D.Test}

/-- Downstairs presheaf. -/
def pre : S.quot.Testᵒᵖ ⥤ ModuleCat.{u} R where
  obj X := VAt P (S.up X.unop)
  map f := ModuleCat.ofHom (A.res f.unop)
  map_id X := ConcreteCategory.hom_ext _ _ fun x =>
    (A.res_unit (𝟙 (S.up X.unop)) x).trans (by rw [resm_id]; rfl)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => A.res_comp g.unop f.unop x

/-- Identification upstairs. -/
def iso : P ≅ S.upstairs A.pre :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro _ _ f
    apply ConcreteCategory.hom_ext
    intro x
    exact (A.res_unit f.unop x).symm)

/-- Move pullback. -/
def move (g : G) (X) : VAt P ((S.move g).obj X) →ₗ[R] VAt P X :=
  A.res (S.shift' g X)

theorem natural (g) (f : X ⟶ Y) (x) :
    resm P f (A.move g Y x) = A.move g X (resm P ((S.move g).map f) x) := by
  rw [← A.res_unit, ← A.res_unit, move, move, ← A.res_comp, S.natural', A.res_comp]

theorem move_factor (g : G) (f : (S.move g).obj X ⟶ Y) (x) :
    A.res (S.comp (S.shift' g X) (S.unit f)) x = A.move g X (resm P f x) := by
  rw [A.res_comp, A.res_unit, move]

theorem ext_move {A B : S.Down P} (h : ∀ g X x, A.move g X x = B.move g X x) :
    A = B := by
  apply Down.ext
  funext X Y f
  obtain ⟨g,f,rfl⟩ := S.factor_arr f
  exact LinearMap.ext fun x => by rw [move_factor, move_factor, h]

/-- Pullback of global sections. -/
def pull (g : G) : Γₘ P →ₗ[R] Γₘ P :=
  (Γₘ.mapIso A.iso).symm.toLinearMap ∘ₗ S.pull g ∘ₗ (Γₘ.mapIso A.iso).toLinearMap

theorem pull_app (g : G) (x : Γₘ P) (X) :
    (A.pull g x).app X = A.move g X (x.app ((S.move g).obj X)) := rfl

theorem pull_at (f : S.Arr X Y) (x : Γₘ P) :
    (A.pull (S.tag' f) x).app X = A.res f (x.app Y) :=
  S.pull_at (X := X) (Y := Y) _ f rfl (Γₘ.mapIso A.iso x)

@[simp] theorem pull_one (x : Γₘ P) : A.pull 1 x = x :=
  (Γₘ.mapIso A.iso).injective (S.pull_one _)

theorem pull_mul (g h : G) (x : Γₘ P) :
    A.pull (g * h) x = A.pull h (A.pull g x) :=
  (Γₘ.mapIso A.iso).injective (S.pull_mul _ _ _)

/-- Invariant sections. -/
def invariants : Γₘ A.pre ≃ₗ[R] fixed A.pull :=
  S.invariantsEquiv A.pull (Γₘ.mapIso A.iso) fun _ _ => rfl

theorem invariants_app (x) (X) :
    (A.invariants x).val.app X = x.app (S.incl.obj X) := rfl

/-- Compatibility of maps upstairs. -/
def Maps (B : S.Down Q) (η : P ⟶ Q) : Prop :=
  ∀ ⦃X Y⦄ (f : S.Arr X Y) x, B.res f (appm η Y x) = appm η X (A.res f x)

theorem maps_of_move {B : S.Down Q} (η : P ⟶ Q)
    (h : ∀ g X x, B.move g X (appm η _ x) = appm η X (A.move g X x)) :
    A.Maps B η := by
  intro X Y f x
  obtain ⟨g,f,rfl⟩ := S.factor_arr f
  rw [move_factor, move_factor, resm_appm, h]

/-- Descend equivariant maps. -/
def Maps.hom {A : S.Down P} {B : S.Down Q} {η : P ⟶ Q} (h : A.Maps B η) :
    A.pre ⟶ B.pre :=
  mkAppm (fun X => appm η (S.up X)) fun _ _ f x => h f x

theorem Maps.pull {A : S.Down P} {B : S.Down Q} {η : P ⟶ Q} (h : A.Maps B η) (g x) :
    B.pull g (Γₘ.map η x) = Γₘ.map η (A.pull g x) :=
  Γₘ.ext fun X => h (S.shift' g X) _

variable (w : G →* R)

/-- Twist; downstairs this is definitionally Deck.twist. -/
def twist : S.Down P where
  res f := w (S.tag' f) • A.res f
  res_comp f g x := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      res_comp, S.tag_comp', map_mul, mul_comm, mul_smul]
  res_unit f x := by rw [S.tag_unit', map_one, one_smul, res_unit]

theorem twist_res (f : S.Arr X Y) (x) :
    (A.twist w).res f x = w (S.tag' f) • A.res f x := rfl

theorem twist_move (g X x) : (A.twist w).move g X x = w g • A.move g X x := by
  rw [move, twist_res, S.tag_shift']
  rfl

theorem twist_pull (g x) : (A.twist w).pull g x = w g • A.pull g x :=
  Γₘ.ext fun X => A.twist_move w g X _

theorem Maps.twist {A : S.Down P} {B : S.Down Q} {η : P ⟶ Q} (h : A.Maps B η) :
    (A.twist w).Maps (B.twist w) η :=
  fun _ _ f x => by rw [twist_res, twist_res, map_smul, h f x]

end Down
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck
