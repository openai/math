module

public import OAI.Probability.Langlands.Amal.WordAPI
public import OAI.Probability.Langlands.Amal.Clean
public import OAI.NumberTheory.Langlands.QLinear.QLinear
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Realizing clean environments
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

theorem qLinear_via {C D : Ac.{0}} [Tensor C] [Tensor D] [QLinear C]
    (j : TFun C D) : QLinear D where
  isIso_nsmul_aid X n hn := by
    let F := j.toAF.seq (tRight X)
    let e : IsoA (F (tUnit C)) X := ((tRight X).iso j.unit.symm).trans (tLUnit X)
    let h := QLinear.isIso_nsmul_aid (tUnit C) n hn
    have hi := e.inv_isIso.seq ((F.map_isIso h).seq e.hom_isIso)
    let p := (Mor.preHom e.inv).comp
      ((Mor.postHom e.hom).comp (F.mapHom (tUnit C) (tUnit C)))
    change (p (n • aid _)).IsIso at hi
    have he : p (aid (tUnit C)) = aid X := by
      change e.inv ≫ₐ F.map _ ≫ₐ e.hom = _
      rw [F.map_aid, Mor.aid_seq, e.inv_hom]
    rwa [map_nsmul, he] at hi

open Alg Words
variable {Λ κ : Type} {A : Ac.{0}} [Tensor A]
local notation "C" => Words Λ κ A
local notation "S" => Slots Λ κ

instance [QLinear A] : QLinear C := qLinear_via includeBase

namespace Words

@[instance_reducible] def forget : AF C A :=
  flat.seq (Alg.functor id (fun _ a => a)
    (by intros; rfl) (by intros; rfl) (by intros; rfl))

variable [Abel A] [Measured A]

def width (X : C) := len A (bar X).b

@[simp] theorem width_base (X : A) : width (includeBase X : C) = len A X := rfl

omit [Tensor A] in
@[simp] theorem width_atDeg (d) (X : A) : width (atDeg Λ d X : C) = len A X := rfl

omit [Tensor A] in
theorem width_iso {X Y : C} (e : IsoA X Y) : width X = width Y :=
  (len A).iso (forget.iso e)

omit [Tensor A] in
theorem width_nonneg (X : C) : 0 ≤ width X := (len A).nonneg _

theorem width_all [AllLengths A] (r : ℝ) (hr : 0 ≤ r) : ∃ X : C, width X = r :=
  by obtain ⟨X,h⟩ := AllLengths.exists_len («C» := A) _ hr; exact ⟨includeBase X,h⟩

variable [TensorMeasured A]

@[simp] theorem width_mul (X Y : C) :
    width (X ⊗ₒ Y) = width X * width Y := len_tObj _ _

@[simp] theorem width_unit : width (tUnit C) = 1 := len_tUnit A

end Words

variable [Abel A] [Measured A]

/-- An actual tensor realization at the standard word level. -/
structure Venue (Λ κ : Type) (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] where
  D : Ac.{0}
  [tensor : Tensor D]
  [abel : Abel D]
  [measured : Measured D]
  [tensorMeasured : TensorMeasured D]
  i : TFun (Words Λ κ A) D
  size (X) : len D (i X) = width X
  scales : (includeBase.seq i).toAF.Scales 1

attribute [instance] Venue.tensor Venue.abel Venue.measured Venue.tensorMeasured

instance [QLinear A] (V : Venue Λ κ A) : QLinear V.D := qLinear_via V.i

namespace Env

variable (W : World A) (T : Env (Slots Λ κ) W.B)

@[instance_reducible] def reading : AF C W.B := flat.seq (T.evalAF W.j)

theorem len_reading (X : C) : len W.B (T.reading W X) = T.mass * width X :=
  T.len_eval W _

theorem rk_reading {X Y : C} (f : Mor X Y) :
    (len W.B).rk ((T.reading W).map f) = T.rk W (strip f) := rfl

theorem rk_strip_tensor {X X' Y Y' : C} (f : Mor X X') (g : Mor Y Y') :
    T.rk W (strip (f ⊗ₐ g)) = T.rk W (zip (strip f) (strip g)) :=
  (T.rk_sq W _ _ (flatMul.natural f g)).symm

theorem rk_strip_right {X X' : C} (f : Mor X X') (Y : C) :
    T.rk W (strip (f ▷ₐ Y)) = T.rk W (strip f) * width Y := by
  rw [rk_strip_tensor, strip_aid, rk_zip_aid]; rfl

variable [TensorMeasured A] {W T}

theorem Clean.pure_reading (h : T.Clean W) :
    PureTensor (T.reading W) where
  unit := by rw [len_reading, width_unit, mul_one, h.norm]
  toPure := h.pure.via flat (.refl (T.reading W))
    ((flatMul.post (T.evalAF W.j)).symm)

theorem Clean.venue [TensorLawAPI] (h : T.Clean W) :
    ∃ V : Venue Λ κ A,
      ∀ ⦃X Y : C⦄ (f : Mor X Y), (len V.D).rk (V.i.map f) = T.rk W (strip f) := by
  obtain ⟨D,ab,te,m,tm,i,_,hi⟩ := TensorLawAPI.realize (T.reading W) h.pure_reading
  have size (X : C) : len D (i X) = width X := by
    rw [← Length.rk_aid, ← i.map_aid, hi, AF.map_aid, Length.rk_aid,
      len_reading, h.norm, one_mul]
  have scales : (includeBase.seq i).toAF.Scales 1 := by
    apply AF.scales_one_iff_rk.mpr
    intro X Y f
    change (len D).rk (i.map (includeBase.map f)) = _
    rw [hi, rk_reading, strip_base, rk_coeff, h.norm, one_mul]
  exact ⟨{ D, i, size, scales }, hi⟩

end Env

end OAI.Probability.Langlands.Amal
