module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Cone
public import OAI.NumberTheory.Transcendence.Geo.Cx.HomScalar

/-!
# Pointwise cones, fibers, shifts

For diagrams `P : C ⥤ Cx`, working with natural transformations in
a fixed universe.

Linear actions: `LinearF f R` pointwise; `letI : Fact (LinearF f R) := ...`
for `coneF` or `fiberF`. Locally enabling `factLinearRat` and
`factLinearFRat` can be convenient for rational actions.
-/

@[expose] public section
noncomputable section

open CategoryTheory
universe u

namespace OAI.NumberTheory.Transcendence.Cx

variable {C : Type*} [Category* C]
  {P Q T : C ⥤ Cx.{u}} {a b : C} {i : ℤ} {R : Type*} [Ring R]

lemma naturality_apply (f : P ⟶ Q) (u : a ⟶ b) (x : (P.obj a).E i) :
    (f.app b).f i ((P.map u).f i x) = (Q.map u).f i ((f.app a).f i x) :=
  congrArg (fun g => g.f i x) (f.naturality u)

def LinearF (f : P ⟶ Q) (R : Type*) [Ring R] [ScalarF R P] [ScalarF R Q] : Prop :=
  ∀ a, (f.app a).Linear R

instance (priority := low) [ScalarF R P] [ScalarF R Q] (f : P ⟶ Q)
    [h : Fact (LinearF f R)] (a : C) : Fact ((f.app a).Linear R) := ⟨h.out a⟩

lemma factLinearRat {X Y : Cx} [X.Scalar ℚ] [Y.Scalar ℚ] (f : X ⟶ₖ Y) : Fact (f.Linear ℚ) :=
  ⟨f.linear_rat⟩

lemma factLinearFRat [ScalarF ℚ P] [ScalarF ℚ Q] (f : P ⟶ Q) : Fact (LinearF f ℚ) :=
  ⟨fun _ => Hom.linear_rat _⟩

/-- A homotopy natural in the diagram index. -/
@[ext]
structure HomotopyF (f g : P ⟶ Q) where
  app (a : C) : Homotopy (f.app a) (g.app a)
  naturality {a b : C} (u : a ⟶ b) {i : ℤ} (x : (P.obj a).E i) :
    (app b).s i ((P.map u).f i x) = (Q.map u).f _ ((app a).s i x)

namespace HomotopyF

variable {f g h : P ⟶ Q}

def ofEq (e : f = g) : HomotopyF f g where
  app a := Homotopy.ofEq (congrArg (·.app a) e)
  naturality _ _ := by simp

def symm (H : HomotopyF f g) : HomotopyF g f where
  app a := (H.app a).symm
  naturality _ _ := by simp [H.naturality]

def trans (H : HomotopyF f g) (K : HomotopyF g h) : HomotopyF f h where
  app a := (H.app a).trans (K.app a)
  naturality _ _ := by simp [H.naturality, K.naturality]

def pre (H : HomotopyF f g) (v : T ⟶ P) : HomotopyF (v ≫ f) (v ≫ g) where
  app a := (H.app a).pre (v.app a)
  naturality _ _ := by simp [naturality_apply, H.naturality]

def post (H : HomotopyF f g) (v : Q ⟶ T) : HomotopyF (f ≫ v) (g ≫ v) where
  app a := (H.app a).post (v.app a)
  naturality _ _ := by simp [H.naturality, naturality_apply]

@[simp] lemma ofEq_app (e : f = g) (a : C) :
    (ofEq e).app a = Homotopy.ofEq (congrArg (·.app a) e) := rfl

@[simp] lemma symm_app (H : HomotopyF f g) (a : C) : H.symm.app a = (H.app a).symm := rfl

@[simp] lemma trans_app (H : HomotopyF f g) (K : HomotopyF g h) (a : C) :
    (H.trans K).app a = (H.app a).trans (K.app a) := rfl

@[simp] lemma pre_app (H : HomotopyF f g) (v : T ⟶ P) (a : C) :
    (H.pre v).app a = (H.app a).pre (v.app a) := rfl

@[simp] lemma post_app (H : HomotopyF f g) (v : Q ⟶ T) (a : C) :
    (H.post v).app a = (H.app a).post (v.app a) := rfl

def congr (H : HomotopyF f g) {f' g' : P ⟶ Q} (ef : f = f') (eg : g = g') :
    HomotopyF f' g' := by subst f' g'; exact H

@[simp] lemma congr_app_s (H : HomotopyF f g) {f' g' : P ⟶ Q} (ef : f = f') (eg : g = g') :
    ((H.congr ef eg).app a).s i = (H.app a).s i := by subst f' g'; rfl

def add (H : HomotopyF f g) {f' g' : P ⟶ Q} (K : HomotopyF f' g') :
    HomotopyF (f + f') (g + g') where
  app a := {
    s i := (H.app a).s i + (K.app a).s i
    s_d _ _ := by simp [(H.app a).s_d, (K.app a).s_d]; rw [sub_add_sub_comm, sub_add_sub_comm] }
  naturality _ _ := by simp [H.naturality, K.naturality]

@[simp] lemma add_app_s (H : HomotopyF f g) {f' g' : P ⟶ Q} (K : HomotopyF f' g') :
    ((H.add K).app a).s i = (H.app a).s i + (K.app a).s i := rfl

def smul [ScalarF R Q] (r : R) (H : HomotopyF f g) : HomotopyF (r • f) (r • g) where
  app a := {
    s i := r • (H.app a).s i
    s_d _ _ := by simp [(H.app a).s_d, smul_sub] }
  naturality u _ := by simp [H.naturality, (linear_map Q u (R := R)).map_smul]

@[simp] lemma smul_app_s [ScalarF R Q] (r : R) (H : HomotopyF f g) :
    ((H.smul r).app a).s i = r • (H.app a).s i := rfl

def sum {I : Type*} (s : Finset I) {f g : I → (P ⟶ Q)} (H : ∀ t, HomotopyF (f t) (g t)) :
    HomotopyF (∑ t ∈ s, f t) (∑ t ∈ s, g t) where
  app a := {
    s i := ∑ t ∈ s, ((H t).app a).s i
    s_d _ _ := by
      simp [AddMonoidHom.finsetSum_apply, Homotopy.s_d, Finset.sum_sub_distrib] }
  naturality _ _ := by simp [AddMonoidHom.finsetSum_apply, HomotopyF.naturality]

@[simp] lemma sum_app_s {I : Type*} (s : Finset I) {f g : I → (P ⟶ Q)}
    (H : ∀ t, HomotopyF (f t) (g t)) :
    ((sum s H).app a).s i = ∑ t ∈ s, ((H t).app a).s i := rfl

end HomotopyF

/-! ## Shifts -/

@[implicit_reducible]
def shiftF (P : C ⥤ Cx) (n : ℤ) : C ⥤ Cx where
  obj a := (P.obj a).shift n
  map u := (P.map u).shift n
  map_id _ := by rw [P.map_id]; rfl
  map_comp _ _ := by rw [P.map_comp]; rfl

@[simp] lemma shiftF_obj (n) : (shiftF P n).obj a = (P.obj a).shift n := rfl
@[simp] lemma shiftF_map (n) (u : a ⟶ b) : (shiftF P n).map u = (P.map u).shift n := rfl

instance [ScalarF R P] (n) : ScalarF R (shiftF P n) where
  scalar a := inferInstanceAs (((P.obj a).shift n).Scalar R)
  linear u := (linear_map P u).shift n

def shiftF.map (f : P ⟶ Q) (n) : shiftF P n ⟶ shiftF Q n where
  app a := (f.app a).shift n
  naturality _ _ u := congrArg (Hom.shift · n) (f.naturality u)

@[simp] lemma shiftF.map_app (f : P ⟶ Q) (n) : (shiftF.map f n).app a = (f.app a).shift n := rfl

/-! ## Cones -/

@[implicit_reducible]
def coneF (f : P ⟶ Q) : C ⥤ Cx where
  obj a := cone (f.app a)
  map u := cone.map (P.map u) (Q.map u) (f.naturality u)
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

@[simp] lemma coneF_obj (f : P ⟶ Q) : (coneF f).obj a = cone (f.app a) := rfl

@[simp] lemma coneF_map (f : P ⟶ Q) (u : a ⟶ b) :
    (coneF f).map u = cone.map (P.map u) (Q.map u) (f.naturality u) := rfl

namespace coneF

instance [ScalarF R P] [ScalarF R Q] (f : P ⟶ Q) [Fact (LinearF f R)] :
    ScalarF R (coneF f) where
  scalar a := inferInstanceAs ((cone (f.app a)).Scalar R)
  linear u := cone.linear_map _ _ (f.naturality u) (linear_map P u) (linear_map Q u)

def ι (f : P ⟶ Q) : Q ⟶ coneF f where
  app a := cone.ι (f.app a)
  naturality _ _ u := (cone.map_ι _ _ (f.naturality u)).symm

def π (f : P ⟶ Q) : coneF f ⟶ shiftF P 1 where
  app a := cone.π (f.app a)
  naturality _ _ _ := rfl

@[simp] lemma ι_app (f : P ⟶ Q) : (ι f).app a = cone.ι (f.app a) := rfl
@[simp] lemma π_app (f : P ⟶ Q) : (π f).app a = cone.π (f.app a) := rfl

def homotopy (f : P ⟶ Q) : HomotopyF (f ≫ ι f) 0 where
  app a := cone.homotopy (f.app a)
  naturality _ _ _ := by
    apply cone.ext <;> simp

variable {f : P ⟶ Q}

def desc (g : Q ⟶ T) (H : HomotopyF (f ≫ g) 0) : coneF f ⟶ T where
  app a := cone.desc (g.app a) (H.app a)
  naturality _ _ _ := by ext; simp [H.naturality, naturality_apply]

@[simp] lemma desc_app (g : Q ⟶ T) (H : HomotopyF (f ≫ g) 0) :
    (desc g H).app a = cone.desc (g.app a) (H.app a) := rfl

@[simp] lemma ι_desc (g : Q ⟶ T) (H : HomotopyF (f ≫ g) 0) : ι f ≫ desc g H = g :=
  NatTrans.ext (funext fun _ => cone.desc_ι _ _)

variable {P' Q' : C ⥤ Cx.{u}} {g : P' ⟶ Q'}

def map (p : P ⟶ P') (q : Q ⟶ Q') (w : p ≫ g = f ≫ q) : coneF f ⟶ coneF g where
  app a := cone.map (p.app a) (q.app a) (congrArg (·.app a) w)
  naturality _ _ _ := by
    apply cat_ext; intros
    apply cone.ext <;> simp [naturality_apply]

@[simp] lemma map_app (p : P ⟶ P') (q : Q ⟶ Q') (w : p ≫ g = f ≫ q) :
    (map p q w).app a = cone.map (p.app a) (q.app a) (congrArg (·.app a) w) := rfl

end coneF

/-! ## Fibers -/

@[implicit_reducible]
def fiberF (f : P ⟶ Q) : C ⥤ Cx where
  obj a := fiber (f.app a)
  map u := fiber.map (P.map u) (Q.map u) (f.naturality u)
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

@[simp] lemma fiberF_obj (f : P ⟶ Q) : (fiberF f).obj a = fiber (f.app a) := rfl

@[simp] lemma fiberF_map (f : P ⟶ Q) (u : a ⟶ b) :
    (fiberF f).map u = fiber.map (P.map u) (Q.map u) (f.naturality u) := rfl

namespace fiberF

instance [ScalarF R P] [ScalarF R Q] (f : P ⟶ Q) [Fact (LinearF f R)] :
    ScalarF R (fiberF f) where
  scalar a := inferInstanceAs ((fiber (f.app a)).Scalar R)
  linear u := fiber.linear_map _ _ (f.naturality u) (linear_map P u) (linear_map Q u)

def ι (f : P ⟶ Q) : shiftF Q (-1) ⟶ fiberF f where
  app a := fiber.ι (f.app a)
  naturality _ _ u := (fiber.map_ι _ _ (f.naturality u)).symm

def π (f : P ⟶ Q) : fiberF f ⟶ P where
  app a := fiber.π (f.app a)
  naturality _ _ _ := rfl

@[simp] lemma ι_app (f : P ⟶ Q) : (ι f).app a = fiber.ι (f.app a) := rfl
@[simp] lemma π_app (f : P ⟶ Q) : (π f).app a = fiber.π (f.app a) := rfl

def homotopy (f : P ⟶ Q) : HomotopyF (π f ≫ f) 0 where
  app a := fiber.homotopy (f.app a)
  naturality _ _ _ := rfl

variable {f : P ⟶ Q}

def lift (g : T ⟶ P) (H : HomotopyF (g ≫ f) 0) : T ⟶ fiberF f where
  app a := fiber.lift (g.app a) (H.app a)
  naturality _ _ _ := by
    apply cat_ext; intros
    apply fiber.ext <;> simp [H.naturality, naturality_apply]

@[simp] lemma lift_app (g : T ⟶ P) (H : HomotopyF (g ≫ f) 0) :
    (lift g H).app a = fiber.lift (g.app a) (H.app a) := rfl

@[simp] lemma lift_π (g : T ⟶ P) (H : HomotopyF (g ≫ f) 0) : lift g H ≫ π f = g :=
  rfl

variable {P' Q' : C ⥤ Cx.{u}} {g : P' ⟶ Q'}

def map (p : P ⟶ P') (q : Q ⟶ Q') (w : p ≫ g = f ≫ q) : fiberF f ⟶ fiberF g where
  app a := fiber.map (p.app a) (q.app a) (congrArg (·.app a) w)
  naturality _ _ _ := by
    apply cat_ext; intros
    apply fiber.ext <;> simp [naturality_apply]

@[simp] lemma map_app (p : P ⟶ P') (q : Q ⟶ Q') (w : p ≫ g = f ≫ q) :
    (map p q w).app a = fiber.map (p.app a) (q.app a) (congrArg (·.app a) w) := rfl

end fiberF

/-- Cone-fiber isomorphism for diagrams. -/
def coneF.iso (f : P ⟶ Q) : coneF f ≅ shiftF (fiberF f) 1 :=
  NatIso.ofComponents (fun a => cone.iso (f.app a))
    (fun u => cone.iso_naturality _ _ (f.naturality u))

@[simp] lemma coneF.iso_hom_app (f : P ⟶ Q) :
    (coneF.iso f).hom.app a = (cone.iso (f.app a)).hom := rfl

@[simp] lemma coneF.iso_inv_app (f : P ⟶ Q) :
    (coneF.iso f).inv.app a = (cone.iso (f.app a)).inv := rfl

end OAI.NumberTheory.Transcendence.Cx
