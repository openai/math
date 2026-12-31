module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Switch
public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Axes
import OAI.NumberTheory.Langlands.SessionTurn

/-! Twin sights. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin
namespace Record
open _root_.NumberField Panel

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] {A : ArrayPair F E} (R : Record A) (h : A.Fits)

def solid (q : Bool) (W : (A.s q).L) : R.S.Flag :=
  R.S.book fun i => (A.solid h q (R.n i) W).point

def home (q : Bool) : R.S.Flag := R.solid h q (A.s q).rear

def scalar (z : 𝓞 E) : R.S.Flag → R.S.Flag :=
  R.S.gate fun i => A.scalar (R.n i) z

def Color (q : Bool) (L : R.S.Flag) : Prop :=
  ∃ r : ∀ i, Reading (A.Ω (R.n i)),
    R.S.book (fun i => (r i).point) = L ∧ ∀ i x y,
      (r i).part.same x y ↔ A.out q x.1 = A.out q y.1 ∧ A.out q x.2 = A.out q y.2

structure Lens where
  C : R.S.Flag
  x : R.S.Flag
  L : Bool → R.S.Flag
  color (q) : R.Color q (L q)
  slider (q) : Slider C (L q) x (R.home h q)
  fixed (z : 𝓞 E) : R.scalar z C = C

structure Band (ψ : AbsGal F) where
  J : ℕ → Type
  [fin (i) : Fintype (J i)]
  split (i) : Split (R.S.X i) (J i)
  σ (i) : J i → AbsGal F
  conj (i j) : IsConj ψ (σ i j)
  approx (i j) : A.Congr (Vertical.chunk (R.n i)) (σ i j) ψ

attribute [instance] Band.fin

variable {R} {ψ : AbsGal F}

namespace Band
variable (b : R.Band ψ)

def layout : R.S.Layouts b.J := fun i => (b.split i).layout
lemma clean : R.S.Clean b.layout := R.S.clean_split _

def spool (i : ℕ) (j : b.J i) : Equiv.Perm (A.Ω (R.n i)) :=
  A.roll h _ (b.σ i j)

def roll : R.S.Flag → R.S.Flag := R.S.turn b.layout (b.spool h)

def gate (p : Polynomial (𝓞 E)) (i : ℕ) (j : b.J i) : Equiv.Perm (A.Ω (R.n i)) :=
  A.shear h _ (b.σ i j) p

def shear (p : Polynomial (𝓞 E)) : R.S.Flag → R.S.Flag :=
  R.S.turn b.layout (b.gate h p)
end Band

variable {h}
def Lens.Sees (l : R.Lens h) (ψ : AbsGal F) : Prop :=
  ∃ b : R.Band ψ, b.roll h l.C = l.C

variable [Session.Moves]

open Polynomial

lemma Lens.fixed_shear {b : R.Band ψ} (l : R.Lens h) (hb : b.roll h l.C = l.C)
    (p : Polynomial (𝓞 E)) : b.shear h p l.C = l.C := by
  unfold Band.roll at hb
  unfold Band.shear
  induction p using Polynomial.induction_on with
  | C z =>
    have e : b.gate h (Polynomial.C z) = fun i _ => A.scalar (R.n i) z :=
      funext fun _ => funext fun _ => A.shear_C ..
    rw [e, R.S.ops.turn_const b.clean (fun i => A.scalar _ z)]
    exact l.fixed z
  | add p q hp hq =>
    have e : b.gate h (p+q) = b.gate h q * b.gate h p :=
      funext fun _ => funext fun _ => A.shear_add ..
    rw [e, R.S.ops.turn_mul b.clean, hq, hp]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, mul_comm]
    let p := Polynomial.C a * X ^ n
    have e : b.spool h * b.gate h (X * p) = b.gate h p * b.spool h :=
      funext fun _ => funext fun _ => A.shear_X_mul ..
    calc
      _ = R.S.turn b.layout (b.spool h * b.gate h (X*p)) l.C := by
        rw [R.S.ops.turn_mul b.clean, hb]
      _ = l.C := by
        rw [e, R.S.ops.turn_mul b.clean, ih, hb]

variable [Session.API]

lemma Color.fixed {q : Bool} {L : R.S.Flag} (hc : R.Color q L)
    (b : R.Band ψ) (p : Polynomial (𝓞 E)) : b.shear h p L = L := by
  obtain ⟨r,rfl,hr⟩ := hc
  have e : (fun i j => (r i).point.comap (b.gate h p i j)) = fun i _ => (r i).point := by
    refine funext fun i => funext fun j => ?_
    rw [← Reading.point_comap]
    congr 1
    ext x y
    change (r i).part.same (b.gate h p i j x) (b.gate h p i j y) ↔ _
    rw [hr, hr]
    exact A.shear_colors h q _ p x y
  rw [Band.shear, R.S.turn_book b.clean R.mild, e, R.S.spec.eval_book b.clean R.mild]

lemma Lens.sheared {b : R.Band ψ} (l : R.Lens h) (hb : b.roll h l.C = l.C)
    (q : Bool) (p : Polynomial (𝓞 E)) :
    Slider l.C (l.L q) (b.shear h p l.x) (b.shear h p (R.home h q)) :=
  let r := R.S.ops.turn b.clean (b.gate h p)
  (l.slider q).fixed r.isometry r.zero (l.fixed_shear hb p) ((l.color q).fixed b p)

namespace Band

variable (h) (b : R.Band ψ)

def paint (q : Bool) (W : ∀ i, b.J i → (A.s q).L) : R.S.Flag :=
  R.S.eval b.layout fun i j => (A.solid h q (R.n i) (W i j)).point

omit [Session.Moves] in
lemma paint_const (q) (W : (A.s q).L) :
    b.paint h q (fun _ _ => W) = R.solid h q W :=
  R.S.spec.eval_book b.clean (R.mild (x := fun i => A.solid h q (R.n i) W))

lemma shear_home (q) (p : Polynomial (𝓞 E)) :
    b.shear h p (R.home h q) = b.paint h q (fun i j => (A.s q).ray (b.σ i j) p) := by
  rw [shear, home, solid, R.S.turn_book b.clean R.mild]
  apply congrArg (R.S.eval b.layout)
  refine funext fun i => funext fun j => ?_
  rw [← Reading.point_comap, gate, A.shear_solid]

lemma correction (q) (p : Polynomial (𝓞 E)) :
    ∃ f : R.S.Flag → R.S.Flag, Isometry f ∧ f 0 = 0 ∧
      (∀ W : (A.s q).L, (∀ g, Model.spin _ g W = W) → f (R.solid h q W) = R.solid h q W) ∧
      f (R.home h q) = R.home h q ∧
      f (R.solid h q ((A.s q).ray ψ p)) = b.shear h p (R.home h q) := by
  choose g hg using fun i j => isConj_iff.mp (b.conj i j)
  let ρ := R.S.turn b.layout (fun i j => A.spin h (R.n i) (g i j))
  have turn W : ρ (R.solid h q W) = b.paint h q (fun i j => Model.spin _ (g i j) W) := by
    unfold ρ
    rw [solid, R.S.turn_book b.clean R.mild]
    apply congrArg (R.S.eval b.layout)
    refine funext fun i => funext fun j => ?_
    rw [← Reading.point_comap, A.spin_solid]
  have stable (W) (hw : ∀ g, Model.spin _ g W = W) :
      ρ (R.solid h q W) = R.solid h q W := by
    simp_rw [turn, hw]
    exact b.paint_const h q W
  have hr : ρ.Rigid := R.S.ops.turn b.clean _
  refine ⟨_, hr.isometry, hr.zero, stable, stable _ (Model.spin_rear _), ?_⟩
  rw [turn, shear_home]
  apply congrArg (b.paint h q)
  refine funext fun i => funext fun j => ?_
  rw [Side.ray, Model.spin_ray, hg]
  rfl

end Band
end Record
end OAI.NumberTheory.Langlands.WeightMonodromy.Twin
