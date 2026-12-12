module

public import OAI.NumberTheory.Transcendence.Geo.Cx.SemiBase
public import OAI.NumberTheory.Transcendence.Geo.Cx.TowerExact

/-!
# Semicosimplicial complexes and totalization

`Cx.Semi (X : ℕ → Cx)` consists of the cofaces and relations.
Same data as standard functors from `SemiSimplexCategory`:
* `F.toFunctor`, `Semi.ofFunctor`, inverse on the nose.
* This indexed presentation keeps term types syntactically clean
  (e.g. `simp` on towers of products, fibers, and maps).
* `F.map` on all arrows is characterized by `map_δ`, `map_id`,
  `map_comp` (not definitional, use these lemmas).
* `Semi.Hom` and `Semi.Product` are natural chain maps and natural
  pairings (compatibility only required on faces).
* `F.tot` abbreviates `F.tower.tot`: product total with differential
  alternating sum of cofaces plus signed vertical differential.
  For quasi-isomorphisms and vanishing see TowerExact.
* For products on total complexes see AW.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial

universe u v w u' v' w'

namespace OAI.NumberTheory.Transcendence.Cx

@[ext] structure Semi (X : ℕ → Cx) where
  face {n} (i : Fin (n+2)) : X n ⟶ₖ X (n+1)
  face_face {n} {i j : Fin (n+2)} (h : i ≤ j) :
    (face j.succ).comp (face i) = (face i.castSucc).comp (face j)

namespace Semi

variable {X : ℕ → Cx.{u}} {Y : ℕ → Cx.{v}} {Z : ℕ → Cx.{w}}
  {X' : ℕ → Cx.{u'}} {Y' : ℕ → Cx.{v'}} {Z' : ℕ → Cx.{w'}}
  {F : Semi X} {G : Semi Y} {J : Semi Z}
  {F' : Semi X'} {G' : Semi Y'} {J' : Semi Z'}
  {m n p : ℕ} {i : ℤ}
  {R S : Type*} [Ring R] [Ring S]

section
variable (F)

def map (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : X m ⟶ₖ X n := Build.eval X F.face α

@[simp] lemma map_id : F.map (𝟙 ⦋n⦌ₛ) = Hom.id _ := Build.eval_id ..

lemma map_comp (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (β : ⦋n⦌ₛ ⟶ ⦋p⦌ₛ) :
    F.map (α ≫ β) = (F.map β).comp (F.map α) :=
  Build.eval_comp X F.face F.face_face α β

@[simp] lemma map_δ (i : Fin (n+2)) : F.map (δ i) = F.face i :=
  ofFaces_map_δ X F.face F.face_face i

@[implicit_reducible] def toFunctor : SemiSimplexCategory ⥤ Cx where
  obj a := X a.len
  map α := F.map α
  map_id _ := F.map_id
  map_comp α β := F.map_comp α β

@[simp] lemma toFunctor_obj : F.toFunctor.obj ⦋n⦌ₛ = X n := rfl
@[simp] lemma toFunctor_map (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : F.toFunctor.map α = F.map α := rfl

end

section
variable (P : SemiSimplexCategory ⥤ Cx)

@[implicit_reducible] def ofFunctor : Semi (fun n => P.obj ⦋n⦌ₛ) where
  face i := P.map (δ i)
  face_face h := by rw [← comp_eq, ← comp_eq, ← P.map_comp, ← P.map_comp, δ_comp_δ h]

@[simp] lemma ofFunctor_face (i : Fin (n+2)) : (ofFunctor P).face i = P.map (δ i) := rfl

@[simp] lemma ofFunctor_map (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : (ofFunctor P).map α = P.map α := by
  induction α using hom_induction with
  | hid => rw [map_id, P.map_id]; rfl
  | step α i ih => rw [map_comp, ih, map_δ, ofFunctor_face, P.map_comp]; rfl

@[simp] lemma to_ofFunctor : (ofFunctor P).toFunctor = P :=
  CategoryTheory.Functor.ext (fun _ => rfl) (by rintro ⟨⟩ ⟨⟩ _; simp)

end

@[simp] lemma of_toFunctor (F : Semi X) : ofFunctor F.toFunctor = F := by
  ext
  simp

class IsLinear (F : Semi X) (R : Type*) [Ring R] [∀ n, (X n).Scalar R] : Prop where
  linear {n : ℕ} (i : Fin (n+2)) : (F.face i).Linear R

section
variable (F) [∀ n, (X n).Scalar R] [F.IsLinear R]

@[simp] lemma linear_face (i : Fin (n+2)) : (F.face i).Linear R := IsLinear.linear i

@[simp] lemma linear_map (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : (F.map α).Linear R := by
  induction α using hom_induction with
  | hid => simp
  | step α i ih => rw [map_comp, map_δ]; exact (F.linear_face i).comp ih

@[simp] lemma face_f_smul (a : Fin (n+2)) (r : R) (x : (X n).E i) :
    (F.face a).f _ (r • x) = r • (F.face a).f _ x := linear_face ..

@[simp] lemma map_f_smul (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (r : R) (x : (X m).E i) :
    (F.map α).f _ (r • x) = r • (F.map α).f _ x := linear_map ..

instance : ScalarF R F.toFunctor where
  scalar a := (inferInstance : (X a.len).Scalar R)
  linear α := F.linear_map α

end

instance (P : SemiSimplexCategory ⥤ Cx) [ScalarF R P] : (ofFunctor P).IsLinear R where
  linear _ := Cx.linear_map _ _

attribute [local instance] scalarInt in
lemma linear_int (F : Semi X) : F.IsLinear ℤ where
  linear _ := Hom.linear_int _

/-! ## Tower -/

section
variable {A : Cx} {B : Cx}

@[simp] lemma alt_f (f : Fin n → (A ⟶ₖ B)) (i : ℤ) :
    (alt f).f i = alt (fun k => (f k).f i) :=
  map_alt ({toFun := fun g => g.f i, map_zero' := rfl, map_add' := fun _ _ => rfl} :
    (A ⟶ₖ B) →+ (A.E i →+ B.E i)) f

@[simp] lemma alt_H (f : Fin n → (A ⟶ₖ B)) (i : ℤ) :
    (alt f).H i = alt (fun k => (f k).H i) := by
  simpa only [Hom.HAdd_apply] using map_alt (Hom.HAdd A B i) f

end

lemma face_face_f (F : Semi X) {a b : Fin (n+2)} (h : a ≤ b) (x : (X n).E i) :
    (F.face b.succ).f i ((F.face a).f i x) =
      (F.face a.castSucc).f i ((F.face b).f i x) :=
  Hom.congr_f (F.face_face h) x

/-- Tower with horizontal differential alternating sum of cofaces. -/
@[implicit_reducible] def tower (F : Semi X) : Tower X where
  d _ := alt F.face
  d_d _ := by
    ext i x
    rw [Hom.comp_f, alt_f, AddMonoidHom.comp_apply, alt_apply]
    simp
    apply alt_alt
    exact fun _ _ h => F.face_face_f h x

lemma tower_d (F : Semi X) (n : ℕ) : F.tower.d n = alt F.face := rfl

lemma tower_d_zero (F : Semi X) : F.tower.d 0 = F.face 0 - F.face 1 := by
  simp [tower_d, alt_succ]

instance [∀ n, (X n).Scalar R] [F.IsLinear R] : F.tower.IsLinear R where
  linear _ := by intro i r x; simp [tower_d, alt_smul]

abbrev tot (F : Semi X) : Cx := F.tower.tot

/-! ## Morphisms -/

structure Hom (F : Semi X) (G : Semi Y) where
  app (n : ℕ) : X n ⟶ₖ Y n
  comm {n : ℕ} (i : Fin (n+2)) : (G.face i).comp (app n) = (app (n+1)).comp (F.face i)

namespace Hom

@[simp] lemma comm_f (f : F.Hom G) (a : Fin (p+2)) (x : (X p).E i) :
    (G.face a).f i ((f.app p).f i x) = (f.app (p+1)).f i ((F.face a).f i x) :=
  Cx.Hom.congr_f (f.comm a) x

@[simp] lemma comm_H (f : F.Hom G) (a : Fin (p+2)) (x : (X p).H i) :
    (G.face a).H i ((f.app p).H i x) = (f.app (p+1)).H i ((F.face a).H i x) := by
  simpa using Cx.Hom.congr_H (f.comm a) x

lemma app_injective : Function.Injective (app : Hom F G → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext]
lemma ext {α β : Hom F G} (h : ∀ a, α.app a = β.app a) : α = β :=
  app_injective (funext h)

def id (F : Semi X) : Hom F F where
  app _ := Cx.Hom.id _
  comm _ := rfl

def comp (β : Hom G J) (α : Hom F G) : Hom F J where
  app p := (β.app p).comp (α.app p)
  comm f := by rw [← Cx.Hom.comp_assoc, β.comm, Cx.Hom.comp_assoc, α.comm, ← Cx.Hom.comp_assoc]

@[simp] lemma id_app (p : ℕ) : (id F).app p = Cx.Hom.id _ := rfl
@[simp] lemma comp_app (β : Hom G J) (α : Hom F G) (p : ℕ) :
    (β.comp α).app p = (β.app p).comp (α.app p) := rfl
@[simp] lemma id_comp (α : Hom F G) : (id G).comp α = α := rfl
@[simp] lemma comp_id (α : Hom F G) : α.comp (id F) = α := rfl
lemma comp_assoc {A : ℕ → Cx} {W : Semi A} (γ : Hom J W) (β : Hom G J) (α : Hom F G) :
    (γ.comp β).comp α = γ.comp (β.comp α) := rfl

instance : Zero (Hom F G) := ⟨⟨0, by simp⟩⟩
instance : Add (Hom F G) :=
  ⟨fun α β => ⟨α.app + β.app, fun _ => by ext; simp⟩⟩
instance : Neg (Hom F G) :=
  ⟨fun α => ⟨-α.app, fun _ => by ext; simp⟩⟩
instance : Sub (Hom F G) :=
  ⟨fun α β => ⟨α.app - β.app, fun _ => by ext; simp⟩⟩
instance : SMul ℕ (Hom F G) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by ext; simp⟩⟩
instance : SMul ℤ (Hom F G) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by ext; simp⟩⟩

instance : AddCommGroup (Hom F G) :=
  Function.Injective.addCommGroup app app_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_app (p : ℕ) : (0 : Hom F G).app p = 0 := rfl
@[simp] lemma add_app (α β : Hom F G) (p : ℕ) : (α + β).app p = α.app p + β.app p := rfl
@[simp] lemma neg_app (α : Hom F G) (p : ℕ) : (-α).app p = -α.app p := rfl
@[simp] lemma sub_app (α β : Hom F G) (p : ℕ) : (α - β).app p = α.app p - β.app p := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : Hom F G) (p : ℕ) : (n • α).app p = n • α.app p := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : Hom F G) (p : ℕ) : (n • α).app p = n • α.app p := rfl

def Linear (f : F.Hom G) (R : Type*) [Ring R] [∀ p, (X p).Scalar R] [∀ p, (Y p).Scalar R] : Prop :=
  ∀ p, (f.app p).Linear R

def Semilinear (f : F.Hom G) (σ : R →+* S) [∀ p, (X p).Scalar R] [∀ p, (Y p).Scalar S] : Prop :=
  ∀ p, (f.app p).Semilinear σ

lemma naturality (f : F.Hom G) (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) :
    (G.map α).comp (f.app m) = (f.app n).comp (F.map α) := by
  induction α using hom_induction with
  | hid => simp
  | step α i ih => rw [map_comp, map_comp, map_δ, map_δ, Cx.Hom.comp_assoc, ih,
                         ← Cx.Hom.comp_assoc, f.comm, Cx.Hom.comp_assoc]

@[simp] lemma naturality_f (f : F.Hom G) (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (x : (X m).E i) :
    (G.map α).f i ((f.app m).f i x) = (f.app n).f i ((F.map α).f i x) :=
  Cx.Hom.congr_f (f.naturality α) x

def toNatX (f : F.Hom G) : NatX F.toFunctor G.toFunctor where
  app a := f.app a.len
  naturality α := f.naturality α

@[simp] lemma toNatX_app (f : F.Hom G) (n : ℕ) : f.toNatX.app ⦋n⦌ₛ = f.app n := rfl

section
variable {P : SemiSimplexCategory ⥤ Cx} {Q : SemiSimplexCategory ⥤ Cx}

def ofNatX (f : NatX P Q) : (ofFunctor P).Hom (ofFunctor Q) where
  app n := f.app ⦋n⦌ₛ
  comm i := f.naturality (δ i)

@[simp] lemma ofNatX_app (f : NatX P Q) (n : ℕ) : (ofNatX f).app n = f.app ⦋n⦌ₛ := rfl

end

def tower (f : F.Hom G) : F.tower.Hom G.tower where
  app := f.app
  comm _ := by ext; simp [tower_d]

@[simp] lemma tower_app (f : F.Hom G) (n : ℕ) : f.tower.app n = f.app n := rfl

@[simp] lemma tower_id : (id F).tower = Tower.Hom.id _ := rfl
@[simp] lemma tower_comp (g : G.Hom J) (f : F.Hom G) :
    (g.comp f).tower = g.tower.comp f.tower := rfl
@[simp] lemma tower_zero : (0 : F.Hom G).tower = 0 := rfl
@[simp] lemma tower_add (f g : F.Hom G) : (f+g).tower = f.tower + g.tower := rfl

abbrev tot (f : F.Hom G) : F.tot ⟶ₖ G.tot := f.tower.tot

@[simp] lemma eval_tot (f : F.Hom G) (p : ℕ) (x : F.tot.E i) :
    Tower.eval p (f.tot.f _ x) = (f.app p).f _ (Tower.eval p x) := rfl

@[simp] lemma tot_id : (id F).tot = Cx.Hom.id _ := rfl
@[simp] lemma tot_comp (g : G.Hom J) (f : F.Hom G) :
    (g.comp f).tot = g.tot.comp f.tot := rfl
@[simp] lemma tot_zero : (0 : F.Hom G).tot = 0 := rfl
@[simp] lemma tot_add (f g : F.Hom G) : (f+g).tot = f.tot + g.tot := rfl

lemma Linear.tot [∀ p, (X p).Scalar R] [∀ p, (Y p).Scalar R] [F.IsLinear R] [G.IsLinear R]
    {f : F.Hom G} (h : f.Linear R) : f.tot.Linear R :=
  Tower.Hom.Linear.tot h

lemma Semilinear.tot [∀ p, (X p).Scalar R] [∀ p, (Y p).Scalar S] [F.IsLinear R] [G.IsLinear S]
    {σ : R →+* S} {f : F.Hom G} (h : f.Semilinear σ) : f.tot.Semilinear σ :=
  Tower.Hom.Semilinear.tot h

lemma qiso_tot (f : F.Hom G) (h : ∀ n, (f.app n).Qiso) : f.tot.Qiso :=
  f.tower.qiso_tot h

end Hom

/-- Totalization functor on the standard functor category. -/
@[implicit_reducible]
def totalization : (SemiSimplexCategory ⥤ Cx) ⥤ Cx where
  obj P := (ofFunctor P).tot
  map f := (Hom.ofNatX (NatX.ofNatTrans f)).tot
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ## Augmentations -/

@[implicit_reducible] def constant (A : Cx) : Semi (fun _ => A) where
  face _ := Cx.Hom.id _
  face_face _ := rfl

variable {A : Cx} {B : Cx}

@[simp] lemma constant_face (a : Fin (n+2)) : (constant A).face a = Cx.Hom.id _ := rfl

@[simp] lemma constant_map (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : (constant A).map α = Cx.Hom.id _ := by
  induction α using hom_induction with
  | hid => simp
  | step α i ih => simp [map_comp, ih]

instance [A.Scalar R] : (constant A).IsLinear R where
  linear _ := Cx.Hom.linear_id

def IsAug (F : Semi X) (a : A ⟶ₖ X 0) : Prop := (F.face 0).comp a = (F.face 1).comp a

lemma isAug_iff (F : Semi X) (a : A ⟶ₖ X 0) :
    F.IsAug a ↔ (F.tower.d 0).comp a = 0 := by
  rw [IsAug, tower_d_zero, ← sub_eq_zero]; rfl

variable {a : A ⟶ₖ X 0}

lemma IsAug.w (ha : F.IsAug a) : (F.tower.d 0).comp a = 0 := (isAug_iff F a).mp ha

abbrev aug (F : Semi X) (a : A ⟶ₖ X 0) (ha : F.IsAug a) : A ⟶ₖ F.tot := F.tower.aug a ha.w

/-- Vertex-independence, for any element equalizing the cofaces. -/
lemma vertex_f_eq (F : Semi X) (p q : Fin (n+1)) {x : (X 0).E i}
    (h : (F.face 0).f i x = (F.face 1).f i x) :
    (F.map (vertex p)).f i x = (F.map (vertex q)).f i x := by
  have e (p q : Fin (n+1)) (hle : p < q) :
      (F.map (vertex p)).f i x = (F.map (vertex q)).f i x := by
    obtain ⟨_, hp, hq⟩ := edge_exists hle
    rw [← hp, ← hq]
    simp [map_comp, h]
  rcases lt_trichotomy p q with h|rfl|h
  · exact e p q h
  · rfl
  · exact (e q p h).symm

lemma IsAug.vertex_eq (ha : F.IsAug a) (p q : Fin (n+1)) :
    (F.map (vertex p)).comp a = (F.map (vertex q)).comp a :=
  Cx.Hom.ext fun _ x => F.vertex_f_eq p q (Cx.Hom.congr_f ha x)

def lift (F : Semi X) (a : A ⟶ₖ X 0) (ha : F.IsAug a) : (constant A).Hom F where
  app _ := (F.map (vertex 0)).comp a
  comm i := by
    rw [← map_δ, ← Cx.Hom.comp_assoc, ← map_comp, vertex_comp, constant_face, Cx.Hom.comp_id]
    exact ha.vertex_eq ..

lemma lift_app (ha : F.IsAug a) (p : Fin (n+1)) :
    (F.lift a ha).app n = (F.map (vertex p)).comp a := ha.vertex_eq ..

@[simp] lemma lift_app_zero (ha : F.IsAug a) : (F.lift a ha).app 0 = a := by
  rw [lift_app ha 0, end_eq (vertex 0), map_id, Cx.Hom.id_comp]

lemma Hom.isAug (f : (constant A).Hom F) : F.IsAug (f.app 0) := by
  rw [IsAug, f.comm, f.comm]; rfl

@[simp] lemma lift_app_id (f : (constant A).Hom F) : F.lift (f.app 0) f.isAug = f :=
  Hom.ext fun _ => by rw [lift_app _ 0, f.naturality, constant_map, Cx.Hom.comp_id]

lemma Hom.isAug_comp (f : F.Hom G) (ha : F.IsAug a) :
    G.IsAug ((f.app 0).comp a) := by
  rw [IsAug, ← Cx.Hom.comp_assoc, f.comm, Cx.Hom.comp_assoc, ha,
      ← Cx.Hom.comp_assoc, ← f.comm, Cx.Hom.comp_assoc]

lemma map_aug (f : F.Hom G) {b : B ⟶ₖ Y 0} (ha : F.IsAug a) (hb : G.IsAug b)
    (g : A ⟶ₖ B) (h : b.comp g = (f.app 0).comp a) :
    (G.aug b hb).comp g = f.tot.comp (F.aug a ha) :=
  Tower.map_aug a ha.w b hb.w f.tower g h

/-- An extra codegeneracy. -/
structure Extra (F : Semi X) (a : A ⟶ₖ X 0) where
  r : X 0 ⟶ₖ A
  s (n : ℕ) : X (n+1) ⟶ₖ X n
  retract : r.comp a = Cx.Hom.id _
  s_zero (n : ℕ) : (s n).comp (F.face 0) = Cx.Hom.id _
  s_one : (s 0).comp (F.face 1) = a.comp r
  s_succ {n : ℕ} (i : Fin (n+2)) : (s (n+1)).comp (F.face i.succ) = (F.face i).comp (s n)

lemma alt_comp {C : Cx} (f : Fin n → (B ⟶ₖ A)) (g : C ⟶ₖ B) :
    (alt f : B ⟶ₖ A).comp g = alt (fun i => (f i).comp g) := by ext; simp

lemma comp_alt {C : Cx} (g : B ⟶ₖ A) (f : Fin n → (C ⟶ₖ B)) :
    g.comp (alt f) = alt (fun i => g.comp (f i)) := by ext; simp

def Extra.splitting (s : F.Extra a) : F.tower.Splitting a where
  r := s.r
  s := s.s
  retract := s.retract
  zero := by rw [tower_d, comp_alt]; simp [alt_succ, s.s_zero]; exact s.s_one
  succ n := by
    rw [tower_d, tower_d, comp_alt, alt_comp, alt_succ, s.s_zero]
    simp [s.s_succ]

lemma Extra.qiso_aug (s : F.Extra a) (ha : F.IsAug a) : (F.aug a ha).Qiso :=
  s.splitting.qiso_aug ha.w

lemma constant_isAug (A : Cx) : (constant A).IsAug (Cx.Hom.id A) := rfl

def constantExtra (A : Cx) : (constant A).Extra (Cx.Hom.id A) where
  r := Cx.Hom.id A
  s _ := Cx.Hom.id A
  retract := rfl
  s_zero _ := rfl
  s_one := rfl
  s_succ _ := rfl

abbrev constantAug (A : Cx) : A ⟶ₖ (constant A).tot := (constant A).aug _ (constant_isAug A)

@[simp] lemma qiso_constantAug (A : Cx) : (constantAug A).Qiso :=
  (constantExtra A).qiso_aug _

@[simp] lemma qiso_constant_π (A : Cx) : (constant A).tower.π.Qiso :=
  (qiso_constantAug A).cancel_right (by
    unfold constantAug aug
    rw [Tower.π_aug]; simp)

/-! ## Products -/

@[ext] structure Product (F : Semi X) (G : Semi Y) (J : Semi Z) where
  app (n : ℕ) : Pairing (X n) (Y n) (Z n)
  comm {n : ℕ} (i : Fin (n+2)) :
    (app n).Maps (app (n+1)) (F.face i) (G.face i) (J.face i)

namespace Product

lemma naturality (P : Product F G J) (α : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) :
    (P.app m).Maps (P.app n) (F.map α) (G.map α) (J.map α) := by
  induction α using hom_induction with
  | hid => rw [map_id, map_id, map_id]; intro; intros; rfl
  | step α i ih => rw [map_comp, map_comp, map_comp, map_δ, map_δ, map_δ]
                   exact (P.comm i).comp ih

def toPairingF (P : Product F G J) : PairingF F.toFunctor G.toFunctor J.toFunctor where
  app a := P.app a.len
  naturality α := P.naturality α

@[simp] lemma toPairingF_app (P : Product F G J) (n : ℕ) :
    P.toPairingF.app ⦋n⦌ₛ = P.app n := rfl

section
variable {L : SemiSimplexCategory ⥤ Cx} {M : SemiSimplexCategory ⥤ Cx}
  {N : SemiSimplexCategory ⥤ Cx}

def ofPairingF (P : PairingF L M N) : Product (ofFunctor L) (ofFunctor M) (ofFunctor N) where
  app n := P.app ⦋n⦌ₛ
  comm i := P.naturality (δ i)

@[simp] lemma ofPairingF_app (P : PairingF L M N) (n : ℕ) :
    (ofPairingF P).app n = P.app ⦋n⦌ₛ := rfl

end

def pre (P : Product F G J) (f : F'.Hom F) (g : G'.Hom G) : Product F' G' J where
  app n := (P.app n).pre (f.app n) (g.app n)
  comm k := by
    intro i j l h x y
    rw [Pairing.pre_f_apply, Pairing.pre_f_apply, P.comm]
    simp

def post (P : Product F G J) (j : J.Hom J') : Product F G J' where
  app n := (P.app n).post (j.app n)
  comm k := by
    intro i _ l h x y
    rw [Pairing.post_f_apply, Pairing.post_f_apply, j.comm_f, P.comm]

def flip (P : Product F G J) : Product G F J where
  app n := (P.app n).flip
  comm i := (P.comm i).flip

@[simp] lemma pre_app (P : Product F G J) (f : F'.Hom F) (g : G'.Hom G) (n : ℕ) :
    (P.pre f g).app n = (P.app n).pre (f.app n) (g.app n) := rfl
@[simp] lemma post_app (P : Product F G J) (j : J.Hom J') (n : ℕ) :
    (P.post j).app n = (P.app n).post (j.app n) := rfl
@[simp] lemma flip_app (P : Product F G J) (n : ℕ) : P.flip.app n = (P.app n).flip := rfl
@[simp] lemma flip_flip (P : Product F G J) : P.flip.flip = P := by ext; simp

def Bilinear (P : Product F G J) (R : Type*) [Ring R]
    [∀ n, (X n).Scalar R] [∀ n, (Y n).Scalar R] [∀ n, (Z n).Scalar R] : Prop :=
  ∀ n, (P.app n).Bilinear R

def Maps (P : Product F G J) (Q : Product F' G' J')
    (f : F.Hom F') (g : G.Hom G') (j : J.Hom J') : Prop :=
  ∀ n, (P.app n).Maps (Q.app n) (f.app n) (g.app n) (j.app n)

def Assoc (P : Product F G J) (Q : Product J F' J')
    (R : Product G F' G') (S : Product F G' J') : Prop :=
  ∀ n, (P.app n).Assoc (Q.app n) (R.app n) (S.app n)

end Product
end Semi
end OAI.NumberTheory.Transcendence.Cx
