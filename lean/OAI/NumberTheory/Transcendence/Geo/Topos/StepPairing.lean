module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Pairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.Step

/-!
# Pairings on iterated skies

On `GIter`, via pointwise application at any of the iterations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

open Site (G GIter)

variable {R : Site} {S : Site} {T : Site}
variable {X : CxSh S} {Y : CxSh S} {Z : CxSh S}
variable {X' : CxSh S} {Y' : CxSh S} {Z' : CxSh S}
variable {A : CxSh T} {B : CxSh T} {C : CxSh T}
variable {K : Type*} [Ring K]

section
variable (X) {p : S.pt} {n : ℕ} {W : S.pt → Type*} {i j : ℤ}

def stepVal (w : GIter W n p) (f : ∀ p, W p → (X.stalk p).E i) :
    ((X.step n).stalk p).E i :=
  GIter.map n f w

lemma stepVal_add (w : GIter W n p) (f g : ∀ p, W p → (X.stalk p).E i) :
    X.stepVal w f + X.stepVal w g = X.stepVal w (fun p a => f p a + g p a) :=
  GIter.add_map f g w

lemma stepVal_d (h : i+1=j) (w : GIter W n p) (f : ∀ p, W p → (X.stalk p).E i) :
    ((X.step n).stalk p).d h (X.stepVal w f) =
      X.stepVal w (fun p a => (X.stalk p).d h (f p a)) :=
  GIter.map_map (fun p => (X.stalk p).d h) f w

lemma stepVal_zsmul (r : ℤ) (w : GIter W n p) (f : ∀ p, W p → (X.stalk p).E i) :
    r • X.stepVal w f = X.stepVal w (fun p a => r • f p a) :=
  GIter.zsmul_map f w r

lemma stepVal_smul [X.Scalar K] (r : K)
    (w : GIter W n p) (f : ∀ p, W p → (X.stalk p).E i) :
    r • X.stepVal w f = X.stepVal w (fun p a => r • f p a) :=
  GIter.map_map (fun _ => (r • ·)) f w

variable {X} {k : ℤ}
local notation "D" A:max p:max i:max => (Cx.E (stalk A p) i)

@[elab_as_elim] lemma stepInd₂
    {P : D (X.step n) p i → D (Y.step n) p j → Prop}
    (x y)
    (h : ∀ (w : GIter (fun q => D X q i × D Y q j) n p) f g,
      P (X.stepVal w f) (Y.stepVal w g)) : P x y :=
  GIter.inductionOn₂ (P := P) x y (fun f g w => h w f g)

@[elab_as_elim] lemma stepInd₃
    {P : D (X.step n) p i → D (Y.step n) p j → D (Z.step n) p k → Prop}
    (x y z)
    (h : ∀ (w : GIter (fun q => D X q i × D Y q j × D Z q k) n p) f g l,
      P (X.stepVal w f) (Y.stepVal w g) (Z.stepVal w l)) : P x y z :=
  GIter.inductionOn₃ (P := P) x y z (fun f g l w => h w f g l)

end

namespace Pairing

variable (P : Pairing X Y Z) {i j k : ℤ} {W : S.pt → Type*} {n : ℕ} {p : S.pt}

def stepFn (n : ℕ) (p : S.pt) (h : i+j=k) :
    ((X.step n).stalk p).E i → ((Y.step n).stalk p).E j → ((Z.step n).stalk p).E k :=
  GIter.map₂ n (fun p x y => (P.app p).f h x y)

lemma stepFn_val (h : i+j=k) (w : GIter W n p) (f g) :
    P.stepFn n p h (X.stepVal w f) (Y.stepVal w g) =
      Z.stepVal w (fun q a => (P.app q).f h (f q a) (g q a)) :=
  GIter.map₂_map (fun q x y => (P.app q).f h x y) f g w

def step (n : ℕ) : Pairing (X.step n) (Y.step n) (Z.step n) where
  app p := {
    f h := Cx.biAdd (P.stepFn n p h)
      (fun x z y => by induction x,z,y using stepInd₃; simp [stepVal_add, stepFn_val])
      (fun x y z => by induction x,y,z using stepInd₃; simp [stepVal_add, stepFn_val])
    leibniz h hi hj hk x y := by
      induction x,y using stepInd₂
      simp only [Cx.biAdd_apply, stepFn_val, stepVal_d, stepVal_add, stepVal_zsmul,
        Cx.Pairing.leibniz _ h hi hj hk] }
  map h := GIter.sheets_map₂ n (fun p x y => (P.app p).f h x y)

abbrev sky : Pairing X.sky Y.sky Z.sky := P.step 0

lemma step_succ (n : ℕ) : P.step (n+1) = (P.step n).sky := rfl

lemma step_val (h : i+j=k) (w : GIter W n p) (f g) :
    ((P.step n).app p).f h (X.stepVal w f) (Y.stepVal w g) =
      Z.stepVal w (fun q a => (P.app q).f h (f q a) (g q a)) :=
  P.stepFn_val h w f g

lemma maps_extract (p : S.pt) :
    (P.sky.app p).Maps (P.app p) (extract _ p) (extract _ p) (extract _ p) :=
  fun _ _ _ h x y => G.extract_map₂ (fun q a b => (P.app q).f h a b) x y

lemma maps_coact : P.Maps P.sky X.coact Y.coact Z.coact :=
  fun p _ _ _ h x y => (P.map h).coact p x y

lemma flip_step (n : ℕ) : P.flip.step n = (P.step n).flip := by
  ext p i j k h x y
  induction x,y using stepInd₂
  simp [step_val, stepVal_zsmul]

lemma MapsArrow.step {P} {Q : Pairing A B C} {a : X.Arrow A} {b : Y.Arrow B} {c : Z.Arrow C}
    (m : MapsArrow P Q a b c) (n : ℕ) :
    (P.step n).MapsArrow (Q.step n) (a.step n) (b.step n) (c.step n) := by
  induction m using MapsArrow.inductionOn with | ofHom f a b c m =>
  exact ⟨rfl,rfl,fun _ i j k h => f.it_map₂
    (fun p => (a.app p).f i) (fun p => (b.app p).f j) (fun p => (c.app p).f k)
    (fun p x y => (P.app p).f h x y) (fun p x y => (Q.app p).f h x y) (fun p => m p h)⟩

lemma Maps.step {P : Pairing X Y Z} {P' : Pairing X' Y' Z'} {a b c}
    (m : P.Maps P' a b c) (n : ℕ) :
    (P.step n).Maps (P'.step n) (a.step n) (b.step n) (c.step n) := by
  rw [← mapsArrow_arrow, Hom.arrow_step, Hom.arrow_step, Hom.arrow_step]
  exact m.arrow.step n

lemma maps_coface (i : Fin (n+2)) :
    (P.step n).Maps (P.step (n+1)) (X.coface i) (Y.coface i) (Z.coface i) := by
  induction n with
  | zero =>
    cases i using Fin.cases
    · exact (P.step 0).maps_coact
    rename_i i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact P.maps_coact.step 0
  | succ n ih =>
    cases i using Fin.cases
    · exact (P.step (n+1)).maps_coact
    rename_i i
    exact (ih i).step 0

variable {P}

lemma Assoc.step {Q : Pairing Z X' Z'} {P' : Pairing Y X' Y'} {Q' : Pairing X Y' Z'}
    (m : P.Assoc Q P' Q') (n : ℕ) :
    (P.step n).Assoc (Q.step n) (P'.step n) (Q'.step n) := by
  intro p _ _ _ _ _ _ e₁ e₂ e₃ x y z
  induction x,y,z using stepInd₃
  simp only [step_val, m _ e₁ e₂ e₃]

lemma LeftLinear.step [Z.Scalar K] [X.Scalar K] (m : P.LeftLinear K) (n : ℕ) :
    (P.step n).LeftLinear K := by
  intro p i j k h r x y
  induction x,y using stepInd₂
  simp only [stepVal_smul, step_val, m _ h]

lemma RightLinear.step [Z.Scalar K] [Y.Scalar K] (m : P.RightLinear K) (n : ℕ) :
    (P.step n).RightLinear K := by
  intro p i j k h r x y
  induction x,y using stepInd₂
  simp only [stepVal_smul, step_val, m _ h]

lemma Bilinear.step [Z.Scalar K] [X.Scalar K] [Y.Scalar K]
    (m : P.Bilinear K) (n : ℕ) :
    (P.step n).Bilinear K :=
  bilinear (m.left.step n) (m.right.step n)

end Pairing
end OAI.NumberTheory.Transcendence.CxSh
