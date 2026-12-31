module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record
public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Palette
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Wave

/-! Twin gate dictionary. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin
open _root_.NumberField Model

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

namespace Side
variable (s : Side F E)

abbrev V (n : ℕ) := s.R.Vec (s.prec n)
abbrev L := double s.R.rep
abbrev rear : s.L := Model.rear s.K s.R.rep
def ray (g : AbsGal F) (p : Polynomial (𝓞 E)) : s.L :=
  Model.ray s.R.rep g (s.play p)

end Side

namespace ArrayPair

open ArithmeticGeometry.Langlands

variable (A : ArrayPair F E)

abbrev Fits := ∀ q, A.Full q

variable {n : ℕ}

def out (q : Bool) (x : A.Box n) (j : (A.s q).ι) : (A.s q).Tape n := x () (A.seat q j) q

variable (h : A.Fits)

def outputs (n : ℕ) : A.Box n ≃ ∀ q, (A.s q).V n where
  toFun x q := A.out q x
  invFun y _ j q := y q ((A.order (h q)).symm j)
  left_inv x := by
    funext _ j q
    change x () (A.order (h q) _) q = _
    rw [Equiv.apply_symm_apply]
  right_inv y := by
    funext q j
    change y q ((A.order (h q)).symm (A.order (h q) j)) = y q j
    rw [Equiv.symm_apply_apply]

include h in
lemma box_ext {x y : A.Box n} (H : ∀ q, A.out q x = A.out q y) : x = y :=
  (A.outputs h _).injective (funext H)

def pal (q : Bool) (n : ℕ) : Palette (A.Ω n) (A.s q).K (A.s q).R.duet ((A.s q).prec n) :=
  let e := (A.outputs h n).trans (Equiv.piSplitAt q _)
  ⟨_, ((e.prodCongr e).trans (Equiv.prodProdProdComm ..)).trans
    ((Equiv.sumArrowEquivProdArrow ..).symm.prodCongr (Equiv.refl _))⟩

lemma pal_col (q : Bool) (x : A.Ω n) :
    (A.pal h q n).col x = Sum.elim (A.out q x.1) (A.out q x.2) := rfl

/-- Forward slice. -/
def put (f : ∀ q, (A.s q).V n → (A.s q).V n) (x : A.Box n) : A.Box n :=
  (A.outputs h n).symm fun q => f q (A.out q x)

lemma out_put (f : ∀ q, (A.s q).V n → (A.s q).V n) (x : A.Box n) (q) :
    A.out q (A.put h f x) = f q (A.out q x) :=
  congrFun ((A.outputs h n).apply_symm_apply (fun q => f q (A.out q x))) q

def wheel (n : ℕ) (g : AbsGal F) : Equiv.Perm (A.Box n) where
  toFun := A.put h fun q => (A.s q).R.roll _ g
  invFun := A.put h fun q => (A.s q).R.roll _ g⁻¹
  left_inv _ := A.box_ext h fun q => by
    rw [out_put, out_put, ← Rows.roll_mul, mul_inv_cancel, Rows.roll_one]
  right_inv _ := A.box_ext h fun q => by
    rw [out_put, out_put, ← Rows.roll_mul, inv_mul_cancel, Rows.roll_one]

def roll (n : ℕ) (g : AbsGal F) : Equiv.Perm (A.Ω n) :=
  (A.wheel h n g).prodCongr (Equiv.refl _)

def spin (n : ℕ) (g : AbsGal F) : Equiv.Perm (A.Ω n) :=
  (A.wheel h n g).prodCongr (A.wheel h n g)

lemma out_wheel (g : AbsGal F) (x : A.Box n) (q) :
    A.out q (A.wheel h n g x) = (A.s q).R.roll _ g (A.out q x) :=
  A.out_put h (fun q => (A.s q).R.roll _ g) x q

def slide (f : A.Box n → A.Box n) : Equiv.Perm (A.Ω n) where
  toFun x := (x.1, x.2 + f x.1)
  invFun x := (x.1, x.2 - f x.1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right ..)
  right_inv _ := Prod.ext rfl (sub_add_cancel ..)

def through (g : AbsGal F) (p : Polynomial (𝓞 E)) (x : A.Box n) : A.Box n :=
  A.put h (fun q => (A.s q).R.wave _ g (p.map (A.s q).put)) x

def shear (n : ℕ) (g : AbsGal F) (p : Polynomial (𝓞 E)) : Equiv.Perm (A.Ω n) :=
  A.slide (A.through h g p)

def dip (n : ℕ) : 𝓞 E →+* A.Γ n :=
  RingHom.pi fun q => (Word.mk _).comp (A.s q).put

def scalar (n : ℕ) (z : 𝓞 E) : Equiv.Perm (A.Ω n) :=
  A.slide fun x => A.dip n z • x

open Polynomial

lemma shear_snd (g : AbsGal F) (p : Polynomial (𝓞 E)) (x : A.Ω n) (q) :
    A.out q (A.shear h n g p x).2 =
      A.out q x.2 + (A.s q).R.wave _ g (p.map (A.s q).put) (A.out q x.1) := by
  change A.out q x.2 + A.out q (A.through h g p x.1) = _
  rw [through, out_put]

lemma shear_C (n : ℕ) (g : AbsGal F) (z : 𝓞 E) :
    A.shear h n g (C z) = A.scalar n z := by
  apply Equiv.ext; intro x
  refine Prod.ext rfl (A.box_ext h fun q => ?_)
  rw [shear_snd, map_C, Rows.wave_C]
  rfl

lemma shear_fst (g : AbsGal F) (p) (x : A.Ω n) : (A.shear h n g p x).1 = x.1 := rfl

lemma shear_add (n : ℕ) (g : AbsGal F) (p p' : Polynomial (𝓞 E)) :
    A.shear h n g (p + p') = A.shear h n g p' * A.shear h n g p := by
  apply Equiv.ext; intro x
  rw [Equiv.Perm.mul_apply]
  refine Prod.ext ?_ (A.box_ext h fun q => ?_)
  · rw [shear_fst, shear_fst, shear_fst]
  rw [shear_snd, shear_snd, shear_fst, shear_snd, Polynomial.map_add, Rows.wave_add, ← add_assoc]

lemma roll_fst (g) (x : A.Ω n) : (A.roll h n g x).1 = A.wheel h n g x.1 := rfl
lemma roll_snd (g) (x : A.Ω n) : (A.roll h n g x).2 = x.2 := rfl

lemma shear_X_mul (n : ℕ) (g : AbsGal F) (p : Polynomial (𝓞 E)) :
    A.roll h n g * A.shear h n g (X*p) = A.shear h n g p * A.roll h n g := by
  apply Equiv.ext; intro x
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  refine Prod.ext ?_ (A.box_ext h fun q => ?_)
  · rw [roll_fst, shear_fst, shear_fst, roll_fst]
  rw [roll_snd, shear_snd, shear_snd, roll_fst, roll_snd, A.out_wheel, Polynomial.map_mul,
    map_X, Rows.wave_X_mul]

def solid (q : Bool) (n : ℕ) (W : (A.s q).L) : Reading (A.Ω n) :=
  (A.pal h q n).whole ((A.s q).R.splay W)

lemma solid_rear (q : Bool) (x y : A.Ω n) :
    (A.solid h q n (A.s q).rear).part.same x y ↔ A.out q x.2 = A.out q y.2 := by
  rw [solid, Palette.same_whole, pal_col, pal_col]
  exact (A.s q).R.same_rear ..

lemma shear_solid (q : Bool) (n : ℕ) (g : AbsGal F) (p : Polynomial (𝓞 E)) :
    (A.solid h q n (A.s q).rear).comap (A.shear h n g p) =
      A.solid h q n ((A.s q).ray g p) := by
  ext x y
  change (A.solid h q n (A.s q).rear).part.same (A.shear h n g p x) (A.shear h n g p y) ↔ _
  rw [solid_rear, shear_snd, shear_snd, solid, Palette.same_whole, pal_col, pal_col]
  exact ((A.s q).R.same_beam g (p.map (A.s q).put) ..).symm

lemma spin_solid (q : Bool) (n : ℕ) (g : AbsGal F) (W : (A.s q).L) :
    (A.solid h q n W).comap (A.spin h n g) =
      A.solid h q n (Model.spin _ g W) := by
  ext x y
  change (A.solid h q n W).part.same (A.spin h n g x) (A.spin h n g y) ↔ _
  rw [solid, solid, Palette.same_whole, Palette.same_whole, pal_col, pal_col, pal_col, pal_col,
    Rows.spin_same]
  simp only [spin, Equiv.prodCongr_apply, Prod.map, out_wheel]

lemma ink_ray (q : Bool) {g g' : AbsGal F} {n : ℕ} (hg : A.Congr n g g') (p : Polynomial (𝓞 E)) :
    ink n ((A.s q).R.splay ((A.s q).ray g p)) =
      ink n ((A.s q).R.splay ((A.s q).ray g' p)) := by
  have hq : (A.s q).R.Congr n g g' := by cases q; exact hg.1; exact hg.2
  exact (A.s q).R.ink_beam_congr hq (p.map (A.s q).put)

lemma shear_colors (q : Bool) (g : AbsGal F) (p : Polynomial (𝓞 E)) (x y : A.Ω n) :
    let xx := A.shear h n g p x
    let yy := A.shear h n g p y
    (A.out q xx.1 = A.out q yy.1 ∧ A.out q xx.2 = A.out q yy.2) ↔
      (A.out q x.1 = A.out q y.1 ∧ A.out q x.2 = A.out q y.2) := by
  dsimp only
  rw [shear_fst, shear_fst, shear_snd, shear_snd]
  apply and_congr_right
  intro e
  rw [e, add_left_inj]

end ArrayPair
end OAI.NumberTheory.Langlands.WeightMonodromy.Twin
