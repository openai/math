module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
import Mathlib.Tactic.Abel

/-!
# Paths and pairing homotopies

`Pairing.Homotopy p q` (ds+s∂ = p−q).
The path complex corepresents homotopies and pairing homotopies;
`H.toPath` converts in either case.
The analogous notion for diagrams of complexes is
`PairingF.Homotopy`.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u v w u' v' w'

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {X' : Cx.{u'}} {Y' : Cx.{v'}} {Z' : Cx.{w'}}
  {i j k l : ℤ} {R S : Type*} [Ring R] [Ring S]

/-! ## The path complex -/

def path.diff (X : Cx) : X.prod X ⟶ₖ X := prod.π₁ X X - prod.π₂ X X

@[simp] lemma path.diff_f_apply (x : (X.prod X).E i) :
    (diff X).f i x = prod.fst x - prod.snd x := rfl

instance [X.Scalar R] : Fact ((path.diff X).Linear R) :=
  ⟨prod.linear_π₁.sub prod.linear_π₂⟩

/-- Path complex. Terms are triples (x₁, x₂, s) and
differential (dx₁, dx₂, x₁ − x₂ − ds). -/
abbrev path (X : Cx) := fiber (path.diff X)

namespace path

def π₁ (X : Cx) : X.path ⟶ₖ X := (prod.π₁ X X).comp (fiber.π _)
def π₂ (X : Cx) : X.path ⟶ₖ X := (prod.π₂ X X).comp (fiber.π _)

@[simp] lemma π₁_f_apply (x : X.path.E i) : (π₁ X).f i x = prod.fst (fiber.fst x) := rfl
@[simp] lemma π₂_f_apply (x : X.path.E i) : (π₂ X).f i x = prod.snd (fiber.fst x) := rfl

@[simp] lemma linear_π₁ [X.Scalar R] : (π₁ X).Linear R := fun _ _ _ => rfl
@[simp] lemma linear_π₂ [X.Scalar R] : (π₂ X).Linear R := fun _ _ _ => rfl

def homotopy (X : Cx) : Homotopy (π₁ X) (π₂ X) where
  s _ := fiber.snd
  s_d _ _ := rfl
@[simp] lemma homotopy_s : (homotopy X).s i = fiber.snd := rfl

end path

namespace Homotopy

variable {f g : X ⟶ₖ Y}

def toPath (H : Homotopy f g) : X ⟶ₖ Y.path :=
  fiber.lift (prod.lift f g) {
    s := H.s
    s_d _ _ := by simp [H.s_d] }

@[simp] lemma toPath_f_apply (H : Homotopy f g) (x : X.E i) :
    H.toPath.f _ x = fiber.mk (prod.mk (f.f i x) (g.f i x)) (H.s i x) := rfl

@[simp] lemma π₁_toPath (H : Homotopy f g) : (path.π₁ Y).comp H.toPath = f := rfl
@[simp] lemma π₂_toPath (H : Homotopy f g) : (path.π₂ Y).comp H.toPath = g := rfl

lemma linear_toPath [X.Scalar R] [Y.Scalar R] {H : Homotopy f g}
    (hf : f.Linear R) (hg : g.Linear R) (hH : H.Linear R) : H.toPath.Linear R :=
  fiber.linear_lift (prod.linear_lift hf hg) hH

end Homotopy

namespace path

@[simp] lemma toPath_homotopy : (homotopy X).toPath = Hom.id _ := rfl

@[simp] lemma toPath_pre (a : Y ⟶ₖ X.path) : ((homotopy X).pre a).toPath = a := rfl

def const (X : Cx) : X ⟶ₖ X.path := (Homotopy.ofEq (rfl (a := Hom.id X))).toPath

@[simp] lemma const_f_apply (x : X.E i) :
    (const X).f i x = fiber.mk (prod.mk x x) 0 := rfl
@[simp] lemma π₁_const : (π₁ X).comp (const X) = Hom.id X := rfl
@[simp] lemma π₂_const : (π₂ X).comp (const X) = Hom.id X := rfl
@[simp] lemma linear_const [X.Scalar R] : (const X).Linear R := by intro i r x; ext <;> simp

def map (f : X ⟶ₖ Y) : X.path ⟶ₖ Y.path :=
  fiber.map (prod.map f f) f (by ext; simp)

@[simp] lemma fst_map (f : X ⟶ₖ Y) (x : X.path.E i) :
    fiber.fst ((map f).f i x) = (prod.map f f).f i (fiber.fst x) := rfl
@[simp] lemma snd_map (f : X ⟶ₖ Y) (x : X.path.E i) :
    fiber.snd ((map f).f i x) = f.f _ (fiber.snd x) := rfl

lemma linear_map [X.Scalar R] [Y.Scalar R] {f : X ⟶ₖ Y} (hf : f.Linear R) :
    (map f).Linear R := by intro i r x; ext <;> simp [hf.map_smul]

@[simp] lemma map_id : map (Hom.id X) = Hom.id _ := rfl
@[simp] lemma map_comp (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) : map (g.comp f) = (map g).comp (map f) := rfl
@[simp] lemma π₁_map (f : X ⟶ₖ Y) : (π₁ Y).comp (map f) = f.comp (π₁ X) := rfl
@[simp] lemma π₂_map (f : X ⟶ₖ Y) : (π₂ Y).comp (map f) = f.comp (π₂ X) := rfl

def retract (X : Cx) : Homotopy (Hom.id _) ((const X).comp (π₂ X)) where
  s i := {
    toFun := fun x => fiber.mk (prod.mk (fiber.snd x) 0) 0
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp }
  s_d _ _ := by ext <;> simp

@[simp] lemma qiso_const : (const X).Qiso := by
  intro i
  refine Function.bijective_iff_has_inverse.mpr ⟨(π₂ X).H i, ?_, ?_⟩
  · intro x
    rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, π₂_const, Hom.id_H]; rfl
  · intro x
    simpa using DFunLike.congr_fun ((retract X).H_eq i).symm x

@[simp] lemma qiso_π₁ : (π₁ X).Qiso := qiso_const.cancel_right (by simp)
@[simp] lemma qiso_π₂ : (π₂ X).Qiso := qiso_const.cancel_right (by simp)

end path

/-! ## Pairing homotopy -/

namespace Pairing

structure Homotopy (p q : Pairing X Y Z) where
  s {i j k : ℤ} (h : i+j-1=k) : X.E i →+ Y.E j →+ Z.E k
  d_s {i j k i' j' k' : ℤ} (h : i+j-1=k) (hi : i+1=i') (hj : j+1=j') (hk : k+1=k')
    (x : X.E i) (y : Y.E j) :
    Z.d hk (s h x y) =
      p.f (by omega) x y - q.f (by omega) x y -
      (s (by omega) (X.d hi x) y + sign i • s (by omega) x (Y.d hj y))

namespace Homotopy

variable {p q t : Pairing X Y Z}

@[ext] lemma ext {H K : Homotopy p q}
    (h : ∀ {i j k : ℤ} (e : i+j-1=k) (x : X.E i) (y : Y.E j), H.s e x y = K.s e x y) :
    H = K := by
  cases H; cases K; congr
  funext i j k e
  ext x y
  exact h e x y

lemma H_eq (H : Homotopy p q) (h : i+j=k) : p.H h = q.H h := by
  ext x y
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  obtain ⟨y,hy,rfl⟩ := cl_surj y
  rw [p.H_cl _ hx hy, q.H_cl _ hx hy, cl_eq_cl (p.cycle h hx hy) (q.cycle h hx hy)]
  exact ⟨H.s (by omega) x y, by rw [H.d_s _ rfl rfl]; simp [hx.d_zero, hy.d_zero]⟩

@[simp] lemma reindex_s (H : Homotopy p q) (e : k=l) (h : i+j-1=k) (x : X.E i) (y : Y.E j) :
    Z.reindex e (H.s h x y) = H.s (by omega) x y := by subst l; rfl
@[simp] lemma s_reindex_left (H : Homotopy p q) (h : i+j-1=k) (e : l=i) (x : X.E l) (y : Y.E j) :
    H.s h (X.reindex e x) y = H.s (by omega) x y := by subst l; rfl
@[simp] lemma s_reindex_right (H : Homotopy p q) (h : i+j-1=k) (e : l=j) (x : X.E i) (y : Y.E l) :
    H.s h x (Y.reindex e y) = H.s (by omega) x y := by subst l; rfl

def ofEq (e : p = q) : Homotopy p q where
  s _ := 0
  d_s _ _ _ _ _ _ := by simp [e]

def symm (H : Homotopy p q) : Homotopy q p where
  s h := -(H.s h)
  d_s _ hi hj _ _ _ := by simp; rw [H.d_s _ hi hj]; abel

def trans (H : Homotopy p q) (K : Homotopy q t) : Homotopy p t where
  s h := H.s h + K.s h
  d_s _ hi hj _ _ _ := by simp [smul_add]; rw [H.d_s _ hi hj, K.d_s _ hi hj]; abel

@[simp] lemma ofEq_s (e : p = q) (h : i+j-1=k) : (ofEq e).s h = 0 := rfl
@[simp] lemma symm_s (H : Homotopy p q) (h : i+j-1=k) : H.symm.s h = -(H.s h) := rfl
@[simp] lemma trans_s (H : Homotopy p q) (K : Homotopy q t) (h : i+j-1=k) :
    (H.trans K).s h = H.s h + K.s h := rfl

def pre (H : Homotopy p q) (a : X' ⟶ₖ X) (b : Y' ⟶ₖ Y) :
    Homotopy (p.pre a b) (q.pre a b) where
  s h := biAdd (fun x y => H.s h (a.f _ x) (b.f _ y)) (by simp) (by simp)
  d_s _ hi hj _ _ _ := by simp; rw [H.d_s _ hi hj, a.comm, b.comm]

def post (H : Homotopy p q) (c : Z ⟶ₖ Z') :
    Homotopy (p.post c) (q.post c) where
  s h := biAdd (fun x y => c.f _ (H.s h x y)) (by simp) (by simp)
  d_s _ hi hj _ _ _ := by simp; rw [H.d_s _ hi hj]; simp

def flip (H : Homotopy p q) : Homotopy p.flip q.flip where
  s {i j _} _ := sign (i*j) • (H.s (by omega)).flip
  d_s {i j k i' j' k'} h hi hj hk x y := by
    subst i' j'
    simp
    rw [H.d_s _ rfl rfl]
    simp [add_mul, mul_add, sign_add, mul_smul, smul_add, smul_sub]
    rw [smul_comm (sign i), sign_smul_sign_smul]
    rw [add_comm]

@[simp] lemma pre_s (H : Homotopy p q) (a : X' ⟶ₖ X) (b : Y' ⟶ₖ Y)
    (h : i+j-1=k) (x : X'.E i) (y : Y'.E j) :
    (H.pre a b).s h x y = H.s h (a.f i x) (b.f j y) := rfl

@[simp] lemma post_s (H : Homotopy p q) (c : Z ⟶ₖ Z') (h : i+j-1=k) (x : X.E i) (y : Y.E j) :
    (H.post c).s h x y = c.f _ (H.s h x y) := rfl

@[simp] lemma flip_s (H : Homotopy p q) (h : i+j-1=k) (y : Y.E i) (x : X.E j) :
    H.flip.s h y x = sign (i*j) • H.s (by omega) x y := rfl

/-- Compose a pairing with a homotopy on output. -/
def postCompose (p : Pairing X Y Z) {c c' : Z ⟶ₖ Z'} (H : Cx.Homotopy c c') :
    Homotopy (p.post c) (p.post c') where
  s {_ _ k} _ := biAdd
    (fun x y => Z'.reindex (by omega) (H.s (k+1) (p.f (by omega) x y)))
    (by simp) (by simp)
  d_s {i j k i' j' k'} h hi hj hk x y := by
    subst k'
    simp
    rw [eq_sub_iff_add_eq, ← H.equation rfl (p.f (by omega : i+j=k+1) x y),
      p.leibniz _ hi hj rfl]
    simp

def preLeft (p : Pairing X Y Z) {a a' : X' ⟶ₖ X} (H : Cx.Homotopy a a') (b : Y' ⟶ₖ Y) :
    Homotopy (p.pre a b) (p.pre a' b) where
  s _ := biAdd (fun x y => p.f (by omega) (H.s _ x) (b.f _ y)) (by simp) (by simp)
  d_s {_ _ _ i' _ _} _ hi hj _ _ _ := by
    simp
    rw [p.leibniz _ (show _ = i'-1 by omega) hj, H.s_d]
    simp; abel

def preRight (p : Pairing X Y Z) (a : X' ⟶ₖ X) {b b' : Y' ⟶ₖ Y} (H : Cx.Homotopy b b') :
    Homotopy (p.pre a b) (p.pre a b') where
  s {i _ _} _ := biAdd
    (fun x y => sign i • p.f (by omega) (a.f _ x) (H.s _ y))
    (by simp [smul_add]) (by simp [smul_add])
  d_s {i _ _ i' j' _} _ hi hj _ _ _ := by
    subst i'
    simp
    rw [p.leibniz _ rfl (show _ = j'-1 by omega), H.s_d]
    simp [smul_add]; abel

@[simp] lemma postCompose_s (p : Pairing X Y Z) {c c' : Z ⟶ₖ Z'} (H : Cx.Homotopy c c')
    (h : i+j-1=k) (x : X.E i) (y : Y.E j) :
    (postCompose p H).s h x y = Z'.reindex (by omega) (H.s (k+1) (p.f (by omega) x y)) := rfl

@[simp] lemma preLeft_s (p : Pairing X Y Z) {a a' : X' ⟶ₖ X} (H : Cx.Homotopy a a') (b : Y' ⟶ₖ Y)
    (h : i+j-1=k) (x : X'.E i) (y : Y'.E j) :
    (preLeft p H b).s h x y = p.f (by omega) (H.s _ x) (b.f _ y) := rfl

@[simp] lemma preRight_s (p : Pairing X Y Z) (a : X' ⟶ₖ X) {b b' : Y' ⟶ₖ Y} (H : Cx.Homotopy b b')
    (h : i+j-1=k) (x : X'.E i) (y : Y'.E j) :
    (preRight p a H).s h x y = sign i • p.f (by omega) (a.f _ x) (H.s _ y) := rfl

/-! ## Path conversion -/

def toPath (H : Homotopy p q) : Pairing X Y Z.path where
  f h := biAdd
    (fun x y => fiber.mk (prod.mk (p.f h x y) (q.f h x y)) (H.s (by omega) x y))
    (by intros; ext <;> simp) (by intros; ext <;> simp)
  leibniz h hi hj _ _ _ := by
    ext <;> simp
    · rw [p.leibniz h hi hj]
    · rw [q.leibniz h hi hj]
    · rw [H.d_s _ hi hj]; simp

@[simp] lemma toPath_f_apply (H : Homotopy p q) (h : i+j=k) (x : X.E i) (y : Y.E j) :
    H.toPath.f h x y =
      fiber.mk (prod.mk (p.f h x y) (q.f h x y)) (H.s (by omega) x y) := rfl

@[simp] lemma π₁_toPath (H : Homotopy p q) : H.toPath.post (path.π₁ Z) = p := rfl
@[simp] lemma π₂_toPath (H : Homotopy p q) : H.toPath.post (path.π₂ Z) = q := rfl

def ofPath (r : Pairing X Y Z.path) (hp : r.post (path.π₁ Z) = p) (hq : r.post (path.π₂ Z) = q) :
    Homotopy p q :=
  (ofEq hp.symm).trans ((postCompose r (path.homotopy Z)).trans (ofEq hq))

lemma ofPath_s (r : Pairing X Y Z.path) (hp : r.post (path.π₁ Z) = p) (hq : r.post (path.π₂ Z) = q)
    (h : i+j-1=k) (e : i+j=l) (x : X.E i) (y : Y.E j) :
    (ofPath r hp hq).s h x y = Z.reindex (by omega) (fiber.snd (r.f e x y)) := by
  obtain rfl : l=k+1 := by omega
  simp [ofPath]

@[simp] lemma to_ofPath (r : Pairing X Y Z.path)
    (hp : r.post (path.π₁ Z) = p) (hq : r.post (path.π₂ Z) = q) :
    (ofPath r hp hq).toPath = r := by
  subst p q
  ext i j k h x y <;> simp
  rw [ofPath_s _ _ _ _ h, reindex_refl]

@[simp] lemma of_toPath (H : Homotopy p q) : ofPath H.toPath H.π₁_toPath H.π₂_toPath = H := by
  ext i j k h x y
  rw [ofPath_s _ _ _ _ rfl]
  simp

/-- Naturality in maps; asserts compatibility on homotopies only. -/
def Maps {p' q' : Pairing X' Y' Z'} (H : Homotopy p q) (H' : Homotopy p' q')
    (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (c : Z ⟶ₖ Z') : Prop :=
  ∀ ⦃i j k : ℤ⦄ (h : i+j-1=k) (x : X.E i) (y : Y.E j),
    c.f k (H.s h x y) = H'.s h (a.f i x) (b.f j y)

section
variable {p' q' : Pairing X' Y' Z'} {H : Homotopy p q} {H' : Homotopy p' q'}
  {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'} {c : Z ⟶ₖ Z'}

lemma Maps.toPath (h : H.Maps H' a b c) (hp : p.Maps p' a b c) (hq : q.Maps q' a b c) :
    H.toPath.Maps H'.toPath a b (path.map c) := by
  intro i j k g x y
  ext <;> simp
  · rw [hp]
  · rw [hq]
  · rw [h]

lemma maps_ofPath {r : Pairing X Y Z.path} {r' : Pairing X' Y' Z'.path}
    (h : r.Maps r' a b (path.map c))
    (hp : r.post (path.π₁ Z) = p) (hq : r.post (path.π₂ Z) = q)
    (hp' : r'.post (path.π₁ Z') = p') (hq' : r'.post (path.π₂ Z') = q') :
    (ofPath r hp hq).Maps (ofPath r' hp' hq') a b c := by
  intro i j k g x y
  rw [ofPath_s _ _ _ _ rfl, ofPath_s _ _ _ _ rfl, ← h]
  simp

lemma Maps.flip (h : H.Maps H' a b c) : H.flip.Maps H'.flip b a c := by
  intro i j k g y x; simp; rw [h]

lemma Maps.symm (h : H.Maps H' a b c) : H.symm.Maps H'.symm a b c := by
  intro i j k g x y; simp; rw [h]

lemma Maps.trans {t' : Pairing X' Y' Z'} {K : Homotopy q t} {K' : Homotopy q' t'}
    (h : H.Maps H' a b c) (h' : K.Maps K' a b c) :
    (H.trans K).Maps (H'.trans K') a b c := by
  intro i j k g x y; simp; rw [h,h']

end

/-- Bilinear homotopy (no condition here on the endpoint pairings). -/
structure Bilinear (H : Homotopy p q) (R : Type*) [Ring R]
    [X.Scalar R] [Y.Scalar R] [Z.Scalar R] : Prop where
  left ⦃i j k : ℤ⦄ (h : i+j-1=k) (r : R) (x : X.E i) (y : Y.E j) :
    H.s h (r • x) y = r • H.s h x y
  right ⦃i j k : ℤ⦄ (h : i+j-1=k) (r : R) (x : X.E i) (y : Y.E j) :
    H.s h x (r • y) = r • H.s h x y

section
variable [X.Scalar R] [Y.Scalar R] [Z.Scalar R] {H : Homotopy p q}

lemma Bilinear.toPath (h : H.Bilinear R) (hp : p.Bilinear R) (hq : q.Bilinear R) :
    H.toPath.Bilinear R where
  left := by
    intro i j k e r x y
    rw [toPath_f_apply, hp.left, hq.left, h.left, toPath_f_apply]
    rfl
  right := by
    intro i j k e r x y
    rw [toPath_f_apply, hp.right, hq.right, h.right, toPath_f_apply]
    rfl

lemma bilinear_ofPath {r : Pairing X Y Z.path} (h : r.Bilinear R)
    (hp : r.post (path.π₁ Z) = p) (hq : r.post (path.π₂ Z) = q) :
    (ofPath r hp hq).Bilinear R := by
  constructor <;> intro i j k e s x y <;> rw [ofPath_s _ _ _ _ rfl, ofPath_s _ _ _ _ rfl]
  · rw [h.left]; simp
  · rw [h.right]; simp

@[simp] lemma bilinear_ofEq (e : p = q) : (ofEq e).Bilinear R := by constructor <;> simp

lemma Bilinear.flip (h : H.Bilinear R) : H.flip.Bilinear R where
  left := by intros; rw [flip_s, flip_s, h.right, smul_comm]
  right := by intros; rw [flip_s, flip_s, h.left, smul_comm]

lemma Bilinear.symm (h : H.Bilinear R) : H.symm.Bilinear R where
  left := by simp [h.left]
  right := by simp [h.right]

lemma Bilinear.trans {K : Homotopy q t} (h : H.Bilinear R) (g : K.Bilinear R) :
    (H.trans K).Bilinear R where
  left := by simp [h.left, g.left, smul_add]
  right := by simp [h.right, g.right, smul_add]

end
end Homotopy
end Pairing

/-! ## Natural pairing homotopy -/

variable {C : Type*} [Category* C]

@[implicit_reducible]
def pathF (P : C ⥤ Cx) : C ⥤ Cx where
  obj i := (P.obj i).path
  map f := path.map (P.map f)
  map_id i := by rw [P.map_id]; rfl
  map_comp f g := by rw [P.map_comp]; rfl

@[simp] lemma pathF_obj (P : C ⥤ Cx) (i : C) : (pathF P).obj i = (P.obj i).path := rfl
@[simp] lemma pathF_map (P : C ⥤ Cx) {i j : C} (f : i ⟶ j) :
    (pathF P).map f = path.map (P.map f) := rfl

instance (P : C ⥤ Cx) [ScalarF R P] : ScalarF R (pathF P) where
  scalar i := (inferInstance : (P.obj i).path.Scalar R)
  linear f := path.linear_map (Cx.linear_map P f)

def pathF.π₁ (P : C ⥤ Cx) : pathF P ⟶ P where
  app _ := path.π₁ _
  naturality _ _ _ := rfl

def pathF.π₂ (P : C ⥤ Cx) : pathF P ⟶ P where
  app _ := path.π₂ _
  naturality _ _ _ := rfl

def pathF.const (P : C ⥤ Cx) : P ⟶ pathF P where
  app _ := path.const _
  naturality i j f := by
    change (path.const _).comp (P.map f) = (path.map (P.map f)).comp (path.const _)
    ext <;> simp

@[simp] lemma pathF.π₁_app (P : C ⥤ Cx) (a : C) : (π₁ P).app a = path.π₁ _ := rfl
@[simp] lemma pathF.π₂_app (P : C ⥤ Cx) (a : C) : (π₂ P).app a = path.π₂ _ := rfl
@[simp] lemma pathF.const_app (P : C ⥤ Cx) (a : C) : (const P).app a = path.const _ := rfl

@[simp] lemma pathF.const_π₁ (P : C ⥤ Cx) : const P ≫ π₁ P = 𝟙 P := rfl
@[simp] lemma pathF.const_π₂ (P : C ⥤ Cx) : const P ≫ π₂ P = 𝟙 P := rfl

namespace PairingF

variable {P : C ⥤ Cx.{u}} {Q : C ⥤ Cx.{v}} {V : C ⥤ Cx.{w}}
  {P' : C ⥤ Cx.{u'}} {Q' : C ⥤ Cx.{v'}} {V' : C ⥤ Cx.{w'}}

@[ext] structure Homotopy (p q : PairingF P Q V) where
  app (a : C) : Pairing.Homotopy (p.app a) (q.app a)
  naturality {a b : C} (f : a ⟶ b) : (app a).Maps (app b) (P.map f) (Q.map f) (V.map f)

namespace Homotopy

variable {p q t : PairingF P Q V}

def ofEq (e : p = q) : Homotopy p q where
  app a := .ofEq (by rw [e])
  naturality _ := by intro i j k h x y; simp

def symm (H : Homotopy p q) : Homotopy q p where
  app a := (H.app a).symm
  naturality f := (H.naturality f).symm

def trans (H : Homotopy p q) (K : Homotopy q t) : Homotopy p t where
  app a := (H.app a).trans (K.app a)
  naturality f := (H.naturality f).trans (K.naturality f)

def flip (H : Homotopy p q) : Homotopy p.flip q.flip where
  app a := (H.app a).flip
  naturality f := (H.naturality f).flip

def pre (H : Homotopy p q) (a : NatX P' P) (b : NatX Q' Q) :
    Homotopy (p.pre a b) (q.pre a b) where
  app i := (H.app i).pre (a.app i) (b.app i)
  naturality f := by
    intro i j k h x y
    simp; rw [H.naturality, a.naturality_apply, b.naturality_apply]

def post (H : Homotopy p q) (c : NatX V V') : Homotopy (p.post c) (q.post c) where
  app i := (H.app i).post (c.app i)
  naturality f := by
    intro i j k h x y
    simp; rw [c.naturality_apply, H.naturality]

def whisker (H : Homotopy p q) {D : Type*} [Category* D] (F : D ⥤ C) :
    Homotopy (p.whisker F) (q.whisker F) where
  app i := H.app (F.obj i)
  naturality f := H.naturality (F.map f)

@[simp] lemma ofEq_app (e : p = q) (i : C) : (ofEq e).app i = .ofEq (by rw [e]) := rfl
@[simp] lemma symm_app (H : Homotopy p q) (i : C) : H.symm.app i = (H.app i).symm := rfl
@[simp] lemma trans_app (H : Homotopy p q) (K : Homotopy q t) (i : C) :
    (H.trans K).app i = (H.app i).trans (K.app i) := rfl
@[simp] lemma flip_app (H : Homotopy p q) (i : C) : H.flip.app i = (H.app i).flip := rfl
@[simp] lemma pre_app (H : Homotopy p q) (a : NatX P' P) (b : NatX Q' Q) (i : C) :
    (H.pre a b).app i = (H.app i).pre (a.app i) (b.app i) := rfl
@[simp] lemma post_app (H : Homotopy p q) (c : NatX V V') (i : C) :
    (H.post c).app i = (H.app i).post (c.app i) := rfl
@[simp] lemma whisker_app (H : Homotopy p q) {D : Type*} [Category* D] (F : D ⥤ C) (i : D) :
    (H.whisker F).app i = H.app (F.obj i) := rfl

def Maps {p' q' : PairingF P' Q' V'} (H : Homotopy p q) (H' : Homotopy p' q')
    (a : NatX P P') (b : NatX Q Q') (c : NatX V V') : Prop :=
  ∀ i, (H.app i).Maps (H'.app i) (a.app i) (b.app i) (c.app i)

def Bilinear (H : Homotopy p q) (R : Type*) [Ring R] [ScalarF R P] [ScalarF R Q] [ScalarF R V] :
    Prop := ∀ i, (H.app i).Bilinear R

def toPath (H : Homotopy p q) : PairingF P Q (pathF V) where
  app i := (H.app i).toPath
  naturality f := (H.naturality f).toPath (p.naturality f) (q.naturality f)

@[simp] lemma toPath_app (H : Homotopy p q) (i : C) :
    H.toPath.app i = (H.app i).toPath := rfl

@[simp] lemma π₁_toPath (H : Homotopy p q) :
    H.toPath.post (.ofNatTrans (pathF.π₁ V)) = p := rfl
@[simp] lemma π₂_toPath (H : Homotopy p q) :
    H.toPath.post (.ofNatTrans (pathF.π₂ V)) = q := rfl

lemma Bilinear.toPath [ScalarF R P] [ScalarF R Q] [ScalarF R V] {H : Homotopy p q}
    (h : H.Bilinear R) (hp : p.Bilinear R) (hq : q.Bilinear R) :
    H.toPath.Bilinear R :=
  fun i => (h i).toPath (hp i) (hq i)

section
variable (r : PairingF P Q (pathF V))
  (hp : r.post (.ofNatTrans (pathF.π₁ V)) = p)
  (hq : r.post (.ofNatTrans (pathF.π₂ V)) = q)

def ofPath : Homotopy p q where
  app i := .ofPath (r.app i) (congrArg (fun x => x.app i) hp) (congrArg (fun x => x.app i) hq)
  naturality f := Pairing.Homotopy.maps_ofPath (r.naturality f) _ _ _ _

@[simp] lemma ofPath_app (i : C) : (ofPath r hp hq).app i =
    .ofPath (r.app i) (congrArg (fun x => x.app i) hp) (congrArg (fun x => x.app i) hq) := rfl

@[simp] lemma to_ofPath : (ofPath r hp hq).toPath = r :=
  PairingF.ext (funext fun i => Pairing.Homotopy.to_ofPath (Z := V.obj i) (r.app i)
    (congrArg (fun x => x.app i) hp) (congrArg (fun x => x.app i) hq))

end

@[simp] lemma of_toPath (H : Homotopy p q) : ofPath H.toPath H.π₁_toPath H.π₂_toPath = H :=
  PairingF.Homotopy.ext (funext fun i => (H.app i).of_toPath)

end Homotopy
end PairingF
end OAI.NumberTheory.Transcendence.Cx
