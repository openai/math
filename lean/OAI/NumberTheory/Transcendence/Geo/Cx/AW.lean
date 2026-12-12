module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Semi
public import OAI.NumberTheory.Transcendence.Geo.Cx.TowerProduct
public import OAI.NumberTheory.Transcendence.Geo.Cx.Path

/-!
# Alexander–Whitney products on semicosimplicial complexes

For a natural chain pairing `P : Product F G J` on semicosimplicial complexes,
`P.aw` is the horizontal graded pairing obtained by composing with the front
and back faces. Hence `P.tot`, the convolution pairing on total complexes.

We check associativity, unit and functoriality including natural homotopies.
See AWFlip for compatibility with symmetry up to natural homotopy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx.Semi

open CategoryTheory Simplicial
open scoped Tower

variable {X : ℕ → Cx} {Y : ℕ → Cx} {Z : ℕ → Cx}
  {F : Semi X} {G : Semi Y} {J : Semi Z}
  {X' : ℕ → Cx} {Y' : ℕ → Cx} {Z' : ℕ → Cx}
  {F' : Semi X'} {G' : Semi Y'} {J' : Semi Z'}
  {a b n : ℕ} {i j k : ℤ} {R : Type*} [Ring R]

lemma map_comp_f (F : Semi X) (f : ⦋a⦌ₛ ⟶ ⦋b⦌ₛ) (g : ⦋b⦌ₛ ⟶ ⦋n⦌ₛ)
    (x : (X a).E i) :
    (F.map (f ≫ g)).f _ x = (F.map g).f _ ((F.map f).f _ x) := by simp [map_comp]

namespace Product

variable (P : Product F G J)

def aw : Tower.Product F.tower G.tower J.tower where
  app h := (P.app _).pre (F.map (front h)) (G.map (back h))
  leibniz {a b n i j k} h g x y := by
    have comm (p : Fin (n+2)) := (P.comm p) g
    simpa [tower_d, comm, map_comp] using alt_aw h (by omega) (by omega)
      (fun f l => (P.app (n+1)).f g ((F.map f).f _ x) ((G.map l).f _ y))

@[simp] lemma aw_app (h : a+b=n) :
    P.aw.app h = (P.app n).pre (F.map (front h)) (G.map (back h)) := rfl

lemma aw_app_zero : P.aw.app (zero_add 0) = P.app 0 := by ext; simp

def tot : Pairing F.tot G.tot J.tot := P.aw.tot

open Tower (vdeg eval)

lemma eval_tot (h : i+j=k) (x : F.tot.E i) (y : G.tot.E j) (n : ℕ) :
    eval n (P.tot.f h x y) =
      Tower.cuts n fun a b g => sign (vdeg i a * b) •
        (P.app n).f (by vomega)
          ((F.map (front g)).f _ (eval a x))
          ((G.map (back g)).f _ (eval b y)) := rfl

lemma maps_π : P.tot.Maps (P.app 0) F.tower.π G.tower.π J.tower.π := by
  rw [← aw_app_zero]
  exact P.aw.maps_π

lemma maps_aug {A : Cx} {B : Cx} {C : Cx} (p : Pairing A B C)
    {a : A ⟶ₖ X 0} {b : B ⟶ₖ Y 0} {c : C ⟶ₖ Z 0}
    (ha : F.IsAug a) (hb : G.IsAug b) (hc : J.IsAug c)
    (hp : p.Maps (P.app 0) a b c) :
    p.Maps P.tot (F.aug a ha) (G.aug b hb) (J.aug c hc) :=
  P.aw.maps_aug p ha.w hb.w hc.w (by rwa [aw_app_zero])

variable {P}

lemma Maps.aw {Q : Product F' G' J'} {f : F.Hom F'} {g : G.Hom G'} {l : J.Hom J'}
    (hm : P.Maps Q f g l) :
    P.aw.Maps Q.aw f.tower g.tower l.tower := by
  intro a b n h i j k e x y
  rw [aw_app, aw_app, Hom.tower_app, Hom.tower_app, Hom.tower_app,
    Pairing.pre_f_apply, Pairing.pre_f_apply, hm]
  simp

lemma Maps.tot {Q : Product F' G' J'} {f : F.Hom F'} {g : G.Hom G'} {l : J.Hom J'}
    (hm : P.Maps Q f g l) :
    P.tot.Maps Q.tot f.tot g.tot l.tot := hm.aw.tot

lemma Assoc.aw {Q : Product J F' J'} {S : Product G F' G'} {W : Product F G' J'}
    (hp : P.Assoc Q S W) : P.aw.Assoc Q.aw S.aw W.aw := by
  intro a b c d e n h g t i j k _ _ _ u v w x y z
  simp only [aw_app,Pairing.pre_f_apply]
  rw [P.naturality, S.naturality, hp n u v w]
  simp only [← map_comp_f, front_front h t g, back_front h t g,
    back_back g (by omega : a+e=n) h]

lemma Assoc.tot {Q : Product J F' J'} {S : Product G F' G'} {W : Product F G' J'}
    (hp : P.Assoc Q S W) : P.tot.Assoc Q.tot S.tot W.tot := hp.aw.tot

@[simp] lemma tot_pre (P : Product F G J) (f : F'.Hom F) (g : G'.Hom G) :
    (P.pre f g).tot = P.tot.pre f.tot g.tot := by ext; simp [eval_tot]

@[simp] lemma tot_post (P : Product F G J) (l : J.Hom J') :
    (P.post l).tot = P.tot.post l.tot := by ext; simp [eval_tot]

def LeftLinear (P : Product F G J) (R : Type*) [Ring R]
    [∀ a, (X a).Scalar R] [∀ n, (Z n).Scalar R] : Prop :=
  ∀ n, (P.app n).LeftLinear R

section
variable [∀ a, (X a).Scalar R] [∀ n, (Z n).Scalar R] [F.IsLinear R]

lemma LeftLinear.aw (hp : P.LeftLinear R) : P.aw.LeftLinear R := by
  intro a b n h i j k e r x y
  rw [aw_app,Pairing.pre_f_apply,Pairing.pre_f_apply,map_f_smul,hp n]

lemma LeftLinear.tot [J.IsLinear R] (hp : P.LeftLinear R) : P.tot.LeftLinear R :=
  hp.aw.tot

end

def RightLinear (P : Product F G J) (R : Type*) [Ring R]
    [∀ a, (Y a).Scalar R] [∀ n, (Z n).Scalar R] : Prop :=
  ∀ n, (P.app n).RightLinear R

section
variable [∀ a, (Y a).Scalar R] [∀ n, (Z n).Scalar R] [G.IsLinear R]

lemma RightLinear.aw (hp : P.RightLinear R) : P.aw.RightLinear R := by
  intro a b n h i j k e r x y
  rw [aw_app,Pairing.pre_f_apply,Pairing.pre_f_apply,map_f_smul,hp n]

lemma RightLinear.tot [J.IsLinear R] (hp : P.RightLinear R) : P.tot.RightLinear R :=
  hp.aw.tot

end

section
variable [∀ a, (X a).Scalar R] [∀ b, (Y b).Scalar R] [∀ n, (Z n).Scalar R]
  [F.IsLinear R] [G.IsLinear R]

lemma Bilinear.aw (hp : P.Bilinear R) : P.aw.Bilinear R := by
  intro a b n h
  rw [aw_app]
  exact (hp n).pre (F.linear_map _) (G.linear_map _)

lemma Bilinear.tot [J.IsLinear R] (hp : P.Bilinear R) : P.tot.Bilinear R :=
  hp.aw.tot

end

end Product

/-! ## Pairing with horizontal degree-zero cocycles -/

/-- A family of elements natural in the simplex. -/
def Compatible (F : Semi X) (x : ∀ n, (X n).E i) : Prop :=
  ∀ ⦃n⦄ (p : Fin (n+2)), (F.face p).f _ (x n) = x (n+1)

lemma Compatible.map {x : ∀ n, (X n).E i} (hx : F.Compatible x) (f : ⦋a⦌ₛ ⟶ ⦋n⦌ₛ) :
    (F.map f).f _ (x a) = x n := by
  induction f using hom_induction with
  | hid => simp
  | step f p ih =>
    rw [map_comp_f,ih,map_δ,hx]

lemma Compatible.of_constant {A : Cx} (f : Hom (constant A) F) (x : A.E i) :
    F.Compatible (fun n => (f.app n).f _ x) := by intro n p; simp

def ofZero (F : Semi X) (x : (X 0).E i) : F.tot.E i :=
  F.tower.entry 0 (by vomega) x

lemma Compatible.cycle {x : ∀ n, (X n).E i} (hx : F.Compatible x) (hc : (X 0).Cycle (x 0)) :
    F.tot.Cycle (F.ofZero (x 0)) := by
  apply F.tower.cycle_entry_zero hc
  rw [tower_d_zero,Cx.Hom.sub_f,AddMonoidHom.sub_apply,hx,hx,sub_self]

namespace Product

open Tower (vdeg eval)

lemma eval_left (P : Product F G J) {x : ∀ n, (X n).E i} (hx : F.Compatible x)
    (h : i+j=k) (y : G.tot.E j) (n : ℕ) :
    eval n (P.tot.f h (F.ofZero (x 0)) y) =
      sign (i*n) • (P.app n).f (by vomega) (x n) (eval n y) := by
  rw [tot, ofZero, Tower.Product.eval_entry_left _ _ (zero_add n)]
  simp [hx.map]

lemma eval_right (P : Product F G J) {y : ∀ n, (Y n).E j} (hy : G.Compatible y)
    (h : i+j=k) (x : F.tot.E i) (n : ℕ) :
    eval n (P.tot.f h x (G.ofZero (y 0))) =
      (P.app n).f (by vomega) (eval n x) (y n) := by
  rw [tot, ofZero, Tower.Product.eval_entry_right _ _ (add_zero n)]
  simp [hy.map]

lemma left_unit (P : Product F G G) {e : ∀ n, (X n).E 0} (he : F.Compatible e)
    (h : ∀ n j (y : (Y n).E j), (P.app n).f (zero_add j) (e n) y = y)
    (y : G.tot.E j) :
    P.tot.f (zero_add j) (F.ofZero (e 0)) y = y := by
  ext
  rw [eval_left _ he]
  simp [h]

lemma right_unit (P : Product F G F) {e : ∀ n, (Y n).E 0} (he : G.Compatible e)
    (h : ∀ n i (x : (X n).E i), (P.app n).f (add_zero i) x (e n) = x)
    (x : F.tot.E i) :
    P.tot.f (add_zero i) x (G.ofZero (e 0)) = x := by
  ext
  rw [eval_right _ he,h]

lemma dga (P : Product F F F) {e : ∀ n, (X n).E 0} (he : F.Compatible e)
    (h : ∀ n, (P.app n).DGA (e n)) : P.tot.DGA (F.ofZero (e 0)) where
  assoc := Assoc.tot (fun n => (h n).assoc)
  cycle_one := he.cycle (h 0).cycle_one
  one_mul := P.left_unit he (fun n _ => (h n).one_mul)
  mul_one := P.right_unit he (fun n _ => (h n).mul_one)

end Product

/-! ## Paths -/

@[implicit_reducible] def paths (F : Semi X) : Semi (fun a => (X a).path) where
  face p := path.map (F.face p)
  face_face h := by rw [← path.map_comp, ← path.map_comp, F.face_face h]

@[simp] lemma paths_face (F : Semi X) (p : Fin (n+2)) :
    F.paths.face p = path.map (F.face p) := rfl

@[simp] lemma paths_map (F : Semi X) (f : ⦋a⦌ₛ ⟶ ⦋n⦌ₛ) :
    F.paths.map f = path.map (F.map f) := by
  induction f using hom_induction with
  | hid => simp
  | step f p ih => simp [map_comp,ih]

instance [∀ n, (X n).Scalar R] [F.IsLinear R] : F.paths.IsLinear R where
  linear p := path.linear_map (F.linear_face p)

namespace paths
variable (F)

def π₁ : F.paths.Hom F where
  app _ := path.π₁ _
  comm _ := rfl

def π₂ : F.paths.Hom F where
  app _ := path.π₂ _
  comm _ := rfl

@[simp] lemma π₁_app (n : ℕ) : (π₁ F).app n = path.π₁ _ := rfl
@[simp] lemma π₂_app (n : ℕ) : (π₂ F).app n = path.π₂ _ := rfl

def col : Tower.ColHomotopy (π₁ F).tower (π₂ F).tower where
  app _ := path.homotopy _
  comm _ _ _ := by simp [tower_d]

def homotopy : Homotopy (π₁ F).tot (π₂ F).tot := (col F).tot

@[simp] lemma eval_homotopy_s (n : ℕ) (x : F.paths.tot.E i) :
    Tower.eval n ((homotopy F).s _ x) =
      sign n • (X n).reindex (by vomega) (fiber.snd (Tower.eval n x)) := rfl

end paths

/-! ## Natural homotopies of pairings -/

namespace Product

open Tower (eval vdeg)

@[ext] structure Homotopy (P Q : Product F G J) where
  app (n : ℕ) : Pairing.Homotopy (P.app n) (Q.app n)
  comm {n : ℕ} (p : Fin (n+2)) :
    (app n).Maps (app (n+1)) (F.face p) (G.face p) (J.face p)

namespace Homotopy

variable {P Q : Product F G J} {P' Q' : Product F' G' J'}

lemma naturality (H : Homotopy P Q) (f : ⦋a⦌ₛ ⟶ ⦋n⦌ₛ) :
    (H.app a).Maps (H.app n) (F.map f) (G.map f) (J.map f) := by
  induction f using hom_induction with
  | hid => simp only [map_id]; intro; intros; rfl
  | step f p ih =>
    intro i j k h x y
    rw [map_comp_f, map_comp_f, map_comp_f, map_δ,map_δ,map_δ, ih, H.comm]

def toPaths (H : Homotopy P Q) : Product F G J.paths where
  app n := (H.app n).toPath
  comm p := (H.comm p).toPath (P.comm p) (Q.comm p)

@[simp] lemma toPaths_app (H : Homotopy P Q) (n : ℕ) :
    H.toPaths.app n = (H.app n).toPath := rfl

@[simp] lemma π₁_toPaths (H : Homotopy P Q) : H.toPaths.post (paths.π₁ _) = P := rfl
@[simp] lemma π₂_toPaths (H : Homotopy P Q) : H.toPaths.post (paths.π₂ _) = Q := rfl

def tot (H : Homotopy P Q) : Pairing.Homotopy P.tot Q.tot :=
  (Pairing.Homotopy.ofEq (tot_post H.toPaths (paths.π₁ _))).trans <|
    (Pairing.Homotopy.postCompose H.toPaths.tot (paths.homotopy _)).trans
    (Pairing.Homotopy.ofEq (tot_post _ (paths.π₂ _)).symm)

set_option backward.isDefEq.respectTransparency false in
lemma eval_tot (H : Homotopy P Q) (h : i+j-1=k) (x : F.tot.E i) (y : G.tot.E j) (n : ℕ) :
    eval n (H.tot.s h x y) =
      sign n • Tower.cuts n (fun a b g => sign (vdeg i a * b) •
        (H.app n).s (by vomega)
          ((F.map (front g)).f _ (eval a x))
          ((G.map (back g)).f _ (eval b y))) := by
  simp [tot,Product.eval_tot]

def Maps (H : Homotopy P Q) (H' : Homotopy P' Q') (f : F.Hom F') (g : G.Hom G') (l : J.Hom J') :
    Prop := ∀ n, (H.app n).Maps (H'.app n) (f.app n) (g.app n) (l.app n)

lemma Maps.tot {H : Homotopy P Q} {H' : Homotopy P' Q'} {f : F.Hom F'} {g : G.Hom G'} {l : J.Hom J'}
    (hm : H.Maps H' f g l) : H.tot.Maps H'.tot f.tot g.tot l.tot := by
  intro i j k h x y
  ext
  simp [eval_tot, hm _ _]

def Bilinear (H : Homotopy P Q) (R : Type*) [Ring R] [∀ n, (X n).Scalar R] [∀ n, (Y n).Scalar R]
    [∀ n, (Z n).Scalar R] : Prop :=
  ∀ n, (H.app n).Bilinear R

lemma Bilinear.tot [∀ n, (X n).Scalar R] [∀ n, (Y n).Scalar R] [∀ n, (Z n).Scalar R]
    [F.IsLinear R] [G.IsLinear R] [J.IsLinear R]
    {H : Homotopy P Q} (hH : H.Bilinear R) : H.tot.Bilinear R := by
  constructor <;> intro _ _ _ _ r _ _ <;> ext
  · simp [eval_tot, (hH _).left, smul_comm _ r, Tower.cuts_smul]
  · simp [eval_tot, (hH _).right, smul_comm _ r, Tower.cuts_smul]

lemma maps_π (H : Homotopy P Q) :
    H.tot.Maps (H.app 0) F.tower.π G.tower.π J.tower.π := by
  intro i j k h x y
  simp [eval_tot]

lemma maps_aug {A : Cx} {B : Cx} {C : Cx} {p q : Pairing A B C} (h : Pairing.Homotopy p q)
    {a : A ⟶ₖ X 0} {b : B ⟶ₖ Y 0} {c : C ⟶ₖ Z 0}
    (ha : F.IsAug a) (hb : G.IsAug b) (hc : J.IsAug c)
    (H : Homotopy P Q) (hp : h.Maps (H.app 0) a b c) :
    h.Maps H.tot (F.aug a ha) (G.aug b hb) (J.aug c hc) := by
  intro i j k e x y
  ext n
  cases n with
  | zero => simp [aug, eval_tot, hp e]
  | succ n =>
    rw [eval_tot]
    simp only [aug, Tower.aug_f_apply, Tower.eval_entry_ne (Nat.succ_ne_zero n)]
    rw [Tower.cuts_eq_zero, smul_zero]
    intro a b g
    by_cases h : a = 0
    · simp [show b ≠ 0 by omega]
    · simp [h]

def toPairingF (H : Homotopy P Q) : PairingF.Homotopy P.toPairingF Q.toPairingF where
  app s := H.app s.len
  naturality f := H.naturality f

section
variable {L : SemiSimplexCategory ⥤ Cx} {M : SemiSimplexCategory ⥤ Cx}
  {N : SemiSimplexCategory ⥤ Cx} {p q : PairingF L M N}

def ofPairingF (H : PairingF.Homotopy p q) : Homotopy (ofPairingF p) (ofPairingF q) where
  app n := H.app ⦋n⦌ₛ
  comm i := H.naturality (δ i)

@[simp] lemma ofPairingF_app (H : PairingF.Homotopy p q) (n : ℕ) :
    (ofPairingF H).app n = H.app ⦋n⦌ₛ := rfl

end

end Homotopy
end Product
end OAI.NumberTheory.Transcendence.Cx.Semi
