module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Silence
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Stem.Sail
public import Mathlib.LinearAlgebra.Matrix.Module

/-!
# A peek at semantic registers

The doubled gate for a frame sends the main stack to its image and
the spare to the inverse image, in semantic coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar

open EN Probability.Langlands.Cov Noise Fwd Stem

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I : Type} [Fintype υ]
  (c : Calendar s υ I)

open scoped Matrix.Module

abbrev Bundle (ι : Type) := ∀ a : c.Pane, ℕ → ι → c.W a

/-- Semantic bundle. -/
def payload {ι : Type} : c.Bundle ι →+ (ι → c.Atom) where
  toFun f i := c.val fun a t ↦ f a t i
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

theorem payload_apply {ι : Type} (f : c.Bundle ι) (i : ι) :
    c.payload f i = c.val (fun a t ↦ f a t i) := rfl

theorem payload_eq {ι : Type} [Fintype ι] (f g : c.Bundle ι) :
    c.payload f = c.payload g ↔ c.Small (fun a t ↦ f a t - g a t) := by
  rw [funext_iff]
  simp_rw [payload_apply, val_eq]
  exact ⟨Small.pi, fun h i ↦ h.map (fun _ x ↦ x i)⟩


variable [Fact c.Valid] [Thermal] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem payload_linMat {M : Matrix ι ι c.J} {m : c.Pane → Matrix ι ι ℂ}
    (hm : Entries M m) (x : c.Bundle ι) :
    c.payload (fun a t ↦ (c.d a.1).pal.linMat (m a) (x a t)) = M • c.payload x := by
  funext i
  rw [payload_apply, Matrix.Module.smul_apply]
  simp_rw [Palette.linMat]
  rw [c.val_sum (fun j a t ↦ (c.d a.1).pal.lin (m a i j) (x a t j))]
  exact Finset.sum_congr rfl fun j _ ↦
    (c.smul_atom (hm i j) (fun a t ↦ x a t j)).symm

abbrev Peek (ι : Type) [Fintype ι] :=
  ∀ a : c.Pane, (Aux (c.W a) ι).Gate (Aux (c.W a) ι)

/-- Semantics of a doubled coordinate change. -/
def Sees (p : c.Peek ι) (F : Sail c.all ι) : Prop :=
  ∀ z w : c.Bundle ι,
    c.payload (fun a t ↦ (p a (z a t, w a t)).1) = F.val • c.payload z ∧
    c.payload (fun a t ↦ (p a (z a t, w a t)).2) = F⁻¹.val • c.payload w

theorem sees_id : c.Sees (ι := ι) (fun _ ↦ .refl _) 1 := by
  intro z w
  simp

def peekFrame (f : c.Pane → Frame ι) : c.Peek ι :=
  fun a ↦ (c.d a.1).pal.doubleGate (f a)

theorem sees_cast {F : Sail c.all ι} {f : c.Pane → Frame ι} (hf : Cast F f) :
    c.Sees (c.peekFrame f) F := by
  intro z w
  let lin (m : c.Pane → Matrix ι ι ℂ) (x : c.Bundle ι) : c.Bundle ι :=
    fun a t ↦ (c.d a.1).pal.linMat (m a) (x a t)
  let i := z + lin (fun a ↦ -(f a)⁻¹.val) w
  let j := w + lin (fun a ↦ (f a).val - 1) i
  let k := i + lin (fun _ ↦ 1) j
  let l := j + lin (fun a ↦ (f a)⁻¹.val - 1) k
  change c.payload k = _ ∧ c.payload l = _
  have ai : c.payload i = c.payload z - F⁻¹.val • c.payload w := by
    rw [map_add, payload_linMat _ hf.minus.neg, neg_smul, sub_eq_add_neg]
  have aj : c.payload j = F.val • c.payload z - c.payload i := by
    rw [map_add, payload_linMat _ (hf.plus.sub entries_one), sub_smul, one_smul, ai,
      smul_sub, ← mul_smul, F.mul_inv, one_smul]
    abel
  have ak : c.payload k = F.val • c.payload z := by
    rw [map_add, payload_linMat _ entries_one, one_smul, aj]; abel
  refine ⟨ak, ?_⟩
  rw [map_add, payload_linMat _ (hf.minus.sub entries_one), ak, sub_smul, one_smul,
    ← mul_smul, F.inv_mul, one_smul, aj, ai]
  abel

variable {κ n : Type} [Fintype κ] [Fintype n]

def pin (b : Ori) (F : Sail c.all ι) (e : n ↪ ι) (m : n → c.Mark κ) (j : n) :
    c.Pin κ ι :=
  (m j, (face F b).val.col (e j))

theorem pin_low_silent (R : c.Keys κ) (F : Sail c.all ι) (e : n ↪ ι) (m : n → c.Mark κ)
    (x : c.FieldCell ι) :
    c.Silence R .low (c.pin .low F e m) x ↔
      ∀ j, (F.val • x.2.1) (e j) + c.listen R (m j) x.1 = 0 := by
  unfold Silence
  simp only [listenPin_eq, pin]
  apply forall_congr'
  intro j
  rw [add_comm, Matrix.Module.smul_apply]
  have he (i) : star ((face F .low).val.col (e j) i) = F.val (e j) i := star_star _
  simp only [he]

private theorem columns (F : Sail c.all ι) (e : n ↪ ι) (z : ι → c.Atom) (t : n → c.Atom) :
    (∀ i, z i = ∑ j, F⁻¹.val.col (e j) i • t j) ↔
      (∀ j, t j = (F.val • z) (e j)) ∧
      (∀ i ∉ Set.range e, (F.val • z) i = 0) := by
  let y : ι → c.Atom := ∑ j, Pi.single (e j) (t j)
  have hy j : y (e j) = t j := by
    unfold y
    rw [Finset.sum_apply, Fintype.sum_eq_single j]
    · simp
    · exact fun k h ↦ Pi.single_eq_of_ne (e.injective.ne h.symm) _
  have hy0 (i) (hi : i ∉ Set.range e) : y i = 0 := by
    unfold y
    rw [ Finset.sum_apply]
    exact Finset.sum_eq_zero (fun j _ ↦ Pi.single_eq_of_ne (fun h ↦ hi ⟨_,h.symm⟩) _)
  have hcol (i) : (F⁻¹.val • y) i = ∑ j, F⁻¹.val.col (e j) i • t j := by
    unfold y
    rw [ Finset.smul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [Matrix.Module.smul_apply, Fintype.sum_eq_single (e j)]
    · rw [Pi.single_eq_same]; rfl
    · intro k hk
      rw [Pi.single_eq_of_ne hk, smul_zero]
  simp_rw [← hcol]
  rw [← funext_iff]
  constructor
  · intro h
    rw [h, ← mul_smul, F.mul_inv, one_smul]
    exact ⟨fun j ↦ (hy j).symm, hy0⟩
  · rintro ⟨h,h0⟩
    have eqn : y = F.val • z := by
      funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi; rw [hy, h]
      · exact (hy0 i hi).trans (h0 i hi).symm
    rw [eqn, ← mul_smul, F.inv_mul, one_smul]

theorem pin_high_silent (R : c.Keys κ) (F : Sail c.all ι) (e : n ↪ ι) (m : n → c.Mark κ)
    (x : c.FieldCell ι) :
    c.Silence R .high (c.pin .high F e m) x ↔
      F⁻¹.val • x.2.2 = 0 ∧
      (∀ i ∉ Set.range e, (F.val • x.2.1) i = 0) ∧
      x.1 = ∑ j, c.speak R (m j) ((F.val • x.2.1) (e j)) := by
  rw [silence_high_iff]
  have hz : x.2.2 = 0 ↔ F⁻¹.val • x.2.2 = 0 := by
    constructor
    · intro h; rw [h, smul_zero]
    · intro h
      have : F.val • (F⁻¹.val • x.2.2) = 0 := by rw [h, smul_zero]
      rwa [← mul_smul, F.mul_inv, one_smul] at this
  simp only [pin, face, columns, hz]
  constructor
  · rintro ⟨h,t,ht,he,hz⟩
    exact ⟨h,hz,by simp_rw [← he]; exact ht⟩
  · rintro ⟨h,hz,ht⟩
    exact ⟨h,_,ht,fun _ ↦ rfl,hz⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar
