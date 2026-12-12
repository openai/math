module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohNat
public import OAI.NumberTheory.Transcendence.Geo.Cx.CompletionExact
public import OAI.NumberTheory.Transcendence.Geo.Cx.Tensor
public import OAI.NumberTheory.Transcendence.Geo.Cx.RBCExact

/-!
# Paths for computing comparison

Generic API for nodes and arrows of zigzags of complexes, valued on a base
category, including objectwise derived completion and holim.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.LDR

open CategoryTheory Cx Function

universe w v u

abbrev Node (K : Type u) [Category.{v} K] := (Cell K)ᵒᵖ ⥤ Cx.{w}

variable {C : Type*} [Category* C] {F : C ⥤ Cx} {G : C ⥤ Cx}

/-! ## Completion -/

@[implicit_reducible]
def dCp (p : ℕ) (F : C ⥤ Cx) : C ⥤ Cx where
  obj X := DerivedCompletion p (F.obj X)
  map f := DerivedCompletion.map p (F.map f)
  map_id X := by rw [F.map_id]; rfl
  map_comp _ _ := by rw [F.map_comp]; rfl

def dCpAr (p : ℕ) (f : NatX F G) : NatX (dCp p F) (dCp p G) where
  app X := DerivedCompletion.map p (f.app X)
  naturality g := congrArg (DerivedCompletion.map p) (f.naturality g)


lemma qiso_dCpAr (p : ℕ) {f : NatX F G} (hf : NatX.Qiso f) : NatX.Qiso (dCpAr p f) :=
  fun X => DerivedCompletion.qiso_map p (hf X)

def dCpOf (p : ℕ) (F : C ⥤ Cx) : NatX F (dCp p F) where
  app X := DerivedCompletion.ofCx p (F.obj X)
  naturality _ := DerivedCompletion.map_ofCx p _

/-! ## Tensor -/

section

attribute [local instance] scalarInt

@[implicit_reducible]
def totL (X : Cx) (F : C ⥤ Cx) : C ⥤ Cx where
  obj A := tensor ℤ X (F.obj A)
  map f := tensor.map Hom.linear_id (F.map f).linear_int
  map_id _ := by simp; rfl
  map_comp _ _ := by
    rw [F.map_comp]
    exact (tensor.comp_map Hom.linear_id (Hom.linear_int _) Hom.linear_id (Hom.linear_int _)).symm

def totLAr {X Y : Cx} (g : X ⟶ₖ Y) (f : NatX F G) :
    NatX (totL X F) (totL Y G) where
  app A := tensor.map g.linear_int (f.app A).linear_int
  naturality u := tensor.hom_ext (by intros; simp [totL, f.naturality_apply])

abbrev totLL {X Y : Cx} (g : X ⟶ₖ Y) (F : C ⥤ Cx) :
    NatX (totL X F) (totL Y F) := totLAr g (.id F)

lemma totLAr_comp {X Y Z : Cx} {H : C ⥤ Cx} (g : X ⟶ₖ Y) (h : Y ⟶ₖ Z)
    (f : NatX F G) (e : NatX G H) :
    (totLAr h e).comp (totLAr g f) = totLAr (h.comp g) (e.comp f) :=
  NatX.ext (fun A => tensor.comp_map g.linear_int (f.app A).linear_int h.linear_int (e.app A).linear_int)

end

/-! ## Homotopy limit -/

section
variable (F : ℕ → C ⥤ Cx) (s : ∀ n, NatX (F (n + 1)) (F n))

@[implicit_reducible]
def glim : C ⥤ Cx where
  obj X := holim (fun n => (s n).app X)
  map f := holim.map _ _ (fun n => (F n).map f) (fun n => ((s n).naturality f).symm)
  map_id X := by simp; rfl
  map_comp f g := by simp; rfl

def glimProj (n : ℕ) : NatX (glim F s) (F n) where
  app _ := holim.π _ n
  naturality _ := rfl

variable {F} {G : ℕ → C ⥤ Cx} (t : ∀ n, NatX (G (n + 1)) (G n))
  (f : ∀ n, NatX (F n) (G n))
  (sq : ∀ n, (t n).comp (f (n + 1)) = (f n).comp (s n))

def glimAr (s : ∀ n, NatX (F (n + 1)) (F n)) (t : ∀ n, NatX (G (n + 1)) (G n))
    (f : ∀ n, NatX (F n) (G n))
    (sq : ∀ n, (t n).comp (f (n + 1)) = (f n).comp (s n)) : NatX (glim F s) (glim G t) where
  app X := holim.map _ _ (fun n => (f n).app X) (fun n => congrArg (fun g => g.app X) (sq n))
  naturality g := by
    unfold glim
    dsimp
    erw [← holim.map_comp, ← holim.map_comp]
    simp_rw [NatX.naturality]


lemma qiso_glimAr (h : ∀ n, NatX.Qiso (f n)) : NatX.Qiso (glimAr s t f sq) :=
  fun X => holim.qiso_map _ _ _ (fun n => congrArg (fun g => g.app X) (sq n)) (fun n => h n X)

def glimLift {B : C ⥤ Cx} (u : ∀ n, NatX B (F n))
    (sq : ∀ n, (s n).comp (u (n + 1)) = u n) : NatX B (glim F s) where
  app X := holim.lift _ (fun n => (u n).app X) (fun n => congrArg (fun g => g.app X) (sq n))
  naturality g := by
    refine Hom.ext fun i x => fiber.ext (pi.ext (fun n => (u n).naturality_apply g x)) ?_
    change (pi.map (fun n => (F n).map g)).f (i - 1) 0 = 0
    exact map_zero _

end

/-! ## Coefficients -/

@[implicit_reducible]
def cfc (R : Type*) (M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (F : C ⥤ Cx) [ScalarF R F] : C ⥤ Cx where
  obj X := coeff R M (F.obj X)
  map f := coeff.mapRight M (linear_map F f)
  map_id X := coeff.hom_ext (by simp)
  map_comp f g := coeff.hom_ext (by simp)

instance (R : Type*) (M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (F : C ⥤ Cx) [ScalarF R F] : ScalarF R (cfc R M F) where
  scalar _ := coeff.scalar
  linear f := coeff.linear_mapRight (linear_map F f)


section
variable (R : Type*) {M : Type*} {N : Type*}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def cfcIncl (F : C ⥤ Cx) [ScalarF R F] (m : M) : NatX F (cfc R M F) where
  app X := coeff.incl R (F.obj X) m
  naturality _ := by ext; simp [cfc]

variable {R} in
def cfcLeft (f : M →ₗ[R] N) (F : C ⥤ Cx) [ScalarF R F] :
    NatX (cfc R M F) (cfc R N F) where
  app X := coeff.mapLeft f (F.obj X)
  naturality _ := coeff.hom_ext (by simp [cfc])

variable (M) [ScalarF R F] [ScalarF R G]

def cfcRight (f : NatX F G) (hf : ∀ X, (f.app X).Linear R) :
    NatX (cfc R M F) (cfc R M G) where
  app X := coeff.mapRight M (hf X)
  naturality _ := coeff.hom_ext (by simp [cfc, f.naturality_apply])

lemma qiso_cfcRight [Module.Flat R M] (f : NatX F G) (hf : ∀ X, (f.app X).Linear R)
    (h : NatX.Qiso f) : NatX.Qiso (cfcRight R M f hf) :=
  fun X => coeff.qiso_mapRight M (hf X) (h X)
end


section

attribute [local instance] scalarInt ScalarF.int

abbrev ratA (F : C ⥤ Cx) := cfc ℤ ℚ F

abbrev ratAr (f : NatX F G) : NatX (ratA F) (ratA G) :=
  cfcRight ℤ ℚ f (fun _ => Hom.linear_int _)

abbrev ratOf (F : C ⥤ Cx) : NatX F (ratA F) :=
  cfcIncl ℤ F (1 : ℚ)

lemma ratOf_nat (f : NatX F G) :
    (ratAr f).comp (ratOf F) = (ratOf G).comp f := by
  ext X i x
  exact coeff.mapRight_mk (f.app X).linear_int (1 : ℚ) x

lemma flat_ratA : Module.Flat ℤ ℚ :=
  IsLocalization.flat ℚ (nonZeroDivisors ℤ)

lemma qiso_ratAr {f : NatX F G} (hf : NatX.Qiso f) : NatX.Qiso (ratAr f) :=
  have := flat_ratA
  qiso_cfcRight ℤ ℚ f (fun _ => Hom.linear_int _) hf

end
end OAI.NumberTheory.Transcendence.Deep.LDR
