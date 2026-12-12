module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Core

/-!
# Reading the macroscopic quantities

Consequences of the full-band convention (`FullBand.Core`). Basic API patterned
after `LimitStates` (including modified statements).

Following *Arithmetic estimates* and *p-adic Schanuel*; credits as usual (including OAI.NumberTheory.Transcendence.Schanuel etc.).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology LimitStates
open scoped Alphabet

variable [Digit] {α : Type}

namespace LimitStates.Batch

variable (B : Batch α) (u : Inner α) {x y : Ht B.U}
theorem belowIn_strictMono : StrictMono (B.belowIn u) := RK.strictMono _

theorem belowIn_le : B.belowIn u x ≤ B.belowIn u y ↔ x ≤ y :=
  RK.below_le_below _

theorem belowIn_eq : B.belowIn u x = B.belowIn u y ↔ x = y :=
  RK.below_eq_below _

theorem belowIn_zero : B.belowIn u x = 0 ↔ x = 0 :=
  RK.below_zero_iff _

theorem belowIn_real (r : ℝ) : B.belowIn u (algebraMap ℝ _ r) = algebraMap ℝ _ r :=
  RK.below_algebraMap _ _

theorem belowIn_real_mul (r : ℝ) (x) :
    B.belowIn u (algebraMap ℝ _ r * x) = algebraMap ℝ _ r * B.belowIn u x := by
  simp only [← Algebra.smul_def, map_smul]

theorem below_strictMono : StrictMono (B.below) := RK.strictMono _

theorem below_le : B.below x ≤ B.below y ↔ x ≤ y :=
  RK.below_le_below _

theorem below_eq : B.below x = B.below y ↔ x = y :=
  RK.below_eq_below _

theorem below_zero : B.below x = 0 ↔ x = 0 :=
  RK.below_zero_iff _

theorem below_real (r : ℝ) : B.below (algebraMap ℝ _ r) = algebraMap ℝ _ r :=
  RK.below_algebraMap _ _

theorem below_real_mul (r : ℝ) (x) :
    B.below (algebraMap ℝ _ r * x) = algebraMap ℝ _ r * B.below x := by
  simp only [← Algebra.smul_def, map_smul]

end LimitStates.Batch

variable [FullBand.Core] {B : Batch α} [B.VanishingBatch] {t : Therm} {I J : Type} [Finite I] [Finite J]

namespace BandFamily

omit [FullBand.Core] [B.VanishingBatch] in
lemma Live.of_eventuallyEq {x y : BandFamily B t I} (hx : x.Live)
    (eq : ∀ᶠ i in B.U, x i = y i) : y.Live where
  localized := (eq.and hx.localized).mono fun _ h => h.1 ▸ h.2
  self := (B.eval_congr (eq.mono fun i hi => by rw [hi])).trans hx.self
  sign := by
    classical
    exact (B.eval_congr (eq.mono fun i hi => by simp [BandFamily.sign, BandFamily.act, hi])).trans hx.sign

lemma Shows.of_eventuallyEq {x y : BandFamily B t I} {a} (hx : x.Shows a)
    (eq : ∀ᶠ i in B.U, x i = y i) : y.Shows a := by
  have hy := (hx.live.of_eventuallyEq eq).shows
  refine ⟨hy.live, le_antisymm (FullBand.le_iff.mpr ?_) (FullBand.le_iff.mpr ?_)⟩
  · rw [← hy.D hx]
    exact (B.eval_congr (eq.mono fun i hi => by rw [hi])).trans hx.live.self
  · rw [← hx.D hy]
    exact (B.eval_congr (eq.mono fun i hi => by rw [hi])).trans hx.live.self

lemma Shows.eq_of_eventuallyEq {x y : BandFamily B t I} {a b} (hx : x.Shows a) (hy : y.Shows b)
    (eq : ∀ᶠ i in B.U, x i = y i) : a = b := (hx.of_eventuallyEq eq).eq.symm.trans hy.eq

end BandFamily

namespace FullBand

variable (a b c : FullBand B t I)

lemma fullIn_le_fullIn (u) : a.fullIn u ≤ b.fullIn u ↔ a ≤ b := by
  rw [Obj.le_def, fullIn_D, B.belowIn_zero, le_iff]

lemma fullIn_injective (u) :
    Function.Injective (fun x : FullBand B t I => x.fullIn u) := by
  intro x y h
  rwa [le_antisymm_iff, fullIn_le_fullIn, fullIn_le_fullIn, ← le_antisymm_iff] at h

@[simp] lemma D_self : a.D a = 0 := le_iff.mp le_rfl

lemma D_nonneg : 0 ≤ a.D b := by
  rw [← B.below_le, map_zero, ← full_D]
  exact Obj.D_nonneg ..

lemma D_triangle : a.D c ≤ a.D b + b.D c := by
  rw [← B.below_le, map_add, ← full_D, ← full_D, ← full_D]
  exact Obj.D_triangle ..

lemma D_sub : a.D b - b.D a = a.length - b.length := by
  rw [← B.below_eq, ← full_length_sub, map_sub, ← full_D, ← full_D]
  exact Obj.D_sub ..

lemma D_of_le {a b : FullBand B t I} (h : a ≤ b) : b.D a = b.length - a.length := by
  rw [← D_sub, le_iff.mp h, sub_zero]

lemma length_mono {a b : FullBand B t I} (h : a ≤ b) : a.length ≤ b.length :=
  sub_nonneg.mp ((D_of_le h) ▸ D_nonneg b a)

lemma eq_of_length_le {a b : FullBand B t I} (h : a ≤ b) (hlen : b.length ≤ a.length) : a = b :=
  h.antisymm (le_iff.mpr ((D_of_le h).trans (sub_eq_zero.mpr (hlen.antisymm (length_mono h)))))

lemma D_mono_left {a b : FullBand B t I} (h : a ≤ b) (c) : a.D c ≤ b.D c := by
  simpa only [le_iff.mp h, zero_add] using D_triangle a b c

lemma D_anti_right {a b : FullBand B t I} (h : a ≤ b) (c : FullBand B t I) : c.D b ≤ c.D a := by
  simpa only [le_iff.mp h, add_zero] using D_triangle c a b

lemma D_via_inf : a.D b = a.length - (a ⊓ b).length := by
  rw [← B.below_eq, ← full_length_sub, ← full_D, full_inf]
  exact Obj.D_via_inf ..

lemma D_via_sup : a.D b = (a ⊔ b).length - b.length := by
  rw [← B.below_eq, ← full_length_sub, ← full_D, full_sup]
  exact Obj.D_via_sup ..

lemma length_inf : (a ⊓ b).length = a.length - a.D b := by rw [D_via_inf]; abel

lemma length_sup : (a ⊔ b).length = b.length + a.D b := by rw [D_via_sup]; abel

lemma valuation :
    (a ⊓ b).length + (a ⊔ b).length = a.length + b.length := by
  rw [length_inf, length_sup]; abel

omit [B.VanishingBatch] in
@[simp] lemma Dshift_zero : a.Dshift 0 b = a.D b := rfl

lemma Dshift_nonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ a.Dshift s b := by
  rw [← B.below_le, map_zero, ← full_Dshift a b hs]
  exact Obj.D_nonneg ..

end FullBand

namespace FullBand

variable {P : Type} [Fintype P] [DecidableEq P] {g : α → Matrix P P ℝ}
variable (hg : ∀ᶠ i in B.U, IsUnit (g i))
include hg

lemma D_act (a b : FullBand B t P) : (a.act g).D (b.act g) = a.D b :=
  a.Dshift_act hg b le_rfl

lemma act_le_act {a b : FullBand B t P} : a.act g ≤ b.act g ↔ a ≤ b := by
  rw [le_iff, D_act hg, le_iff]

lemma act_congr {f : α → Matrix P P ℝ} (eq : f =ᶠ[B.U] g) (a : FullBand B t P) :
    a.act f = a.act g :=
  ((a.shows.act hg).of_eventuallyEq (y := a.rep.act f)
    (eq.mono fun i hi => by simp [BandFamily.act, hi])).eq

omit [B.VanishingBatch] [Core] in
private lemma inv_eventually : ∀ᶠ i in B.U, IsUnit (g⁻¹ i) := by
  filter_upwards [hg] with i hi
  rw [Pi.inv_apply, Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hi).inv

lemma act_inv_cancel (a : FullBand B t P) : (a.act g⁻¹).act g = a := by
  rw [← act_mul hg (inv_eventually hg)]
  refine (act_congr (g := 1) (Eventually.of_forall fun _ => isUnit_one) ?_ a).trans (act_one a)
  exact hg.mono fun i h => Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

lemma inv_act_cancel (a : FullBand B t P) : (a.act g).act g⁻¹ = a := by
  rw [← act_mul (inv_eventually hg) hg]
  refine (act_congr (g := 1) (Eventually.of_forall fun _ => isUnit_one) ?_ a).trans (act_one a)
  exact hg.mono fun i h => Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

def actIso : FullBand B t P ≃o FullBand B t P where
  toFun := act g
  invFun := act (g⁻¹)
  left_inv := inv_act_cancel hg
  right_inv := act_inv_cancel hg
  map_rel_iff' := act_le_act hg

lemma act_inf (a b : FullBand B t P) : (a ⊓ b).act g = a.act g ⊓ b.act g :=
  (actIso hg).map_inf a b

lemma act_sup (a b : FullBand B t P) : (a ⊔ b).act g = a.act g ⊔ b.act g :=
  (actIso hg).map_sup a b

end FullBand

section
omit [FullBand.Core] [B.VanishingBatch] [Finite I] [Finite J]

lemma qDivision (S : Scale (α × ℕ)) (I J : Type) :
    S.QuasiAdditiveEquiv (fun i => (fullDivision I J i).toEquiv) := Scale.QuasiAdditiveEquiv.addEquiv _

lemma qRelabel (S : Scale (α × ℕ)) (e : I ≃ J) :
    S.QuasiAdditiveEquiv (fun i => (fullRelabel e i).toEquiv) := Scale.QuasiAdditiveEquiv.addEquiv _

end

namespace FullBand

section
variable (e : I ≃ J) (a b : FullBand B t I)

lemma Dshift_reindex {s} (hs : 0 ≤ s) :
    (a.reindex e).Dshift s (b.reindex e) = a.Dshift s b := by
  have q := qRelabel B.deep.toScale e
  rw [← B.below_eq, ← full_Dshift _ _ hs, ← full_Dshift _ _ hs,
    full_reindex, full_reindex, ← Obj.relabel_shift q, Obj.D_relabel q]

lemma D_reindex : (a.reindex e).D (b.reindex e) = a.D b :=
  Dshift_reindex e a b le_rfl

lemma reindex_le_reindex : a.reindex e ≤ b.reindex e ↔ a ≤ b := by
  rw [le_iff, D_reindex, le_iff]

lemma reindex_inf :
    (a ⊓ b).reindex e = a.reindex e ⊓ b.reindex e := by
  apply full_injective
  rw [full_reindex, full_inf, Obj.relabel_inf (qRelabel _ _), full_inf, full_reindex, full_reindex]

lemma reindex_sup :
    (a ⊔ b).reindex e = a.reindex e ⊔ b.reindex e := by
  apply full_injective
  rw [full_reindex, full_sup, Obj.relabel_sup (qRelabel _ _), full_sup, full_reindex, full_reindex]

end

section
variable (a a' : FullBand B t I) (b b' : FullBand B t J)

lemma Dshift_tensor {s} (hs : 0 ≤ s) :
    (a.tensor b).Dshift s (a'.tensor b') = a.Dshift s a' + b.Dshift s b' := by
  have q := (qDivision B.deep.toScale I J).symm
  rw [← B.below_eq, map_add, ← full_Dshift _ _ hs, ← full_Dshift _ _ hs, ← full_Dshift _ _ hs,
    full_tensor, full_tensor, ← Obj.relabel_shift q, Obj.shift_pack, Obj.D_relabel q, Obj.D_pack]

lemma D_tensor : (a.tensor b).D (a'.tensor b') = a.D a' + b.D b' :=
  Dshift_tensor a a' b b' le_rfl

lemma tensor_le_iff : a.tensor b ≤ a'.tensor b' ↔ a ≤ a' ∧ b ≤ b' := by
  rw [← full_le_full, full_tensor, full_tensor,
    Obj.relabel_le_relabel (qDivision _ _ _).symm, Obj.pack_le_iff, full_le_full, full_le_full]

lemma tensor_inf :
    (a ⊓ a').tensor (b ⊓ b') = a.tensor b ⊓ a'.tensor b' := by
  apply full_injective
  rw [full_tensor, full_inf, full_inf, Obj.pack_inf, Obj.relabel_inf (qDivision _ _ _).symm,
    full_inf, full_tensor, full_tensor]

lemma tensor_sup :
    (a ⊔ a').tensor (b ⊔ b') = a.tensor b ⊔ a'.tensor b' := by
  apply full_injective
  rw [full_tensor, full_sup, full_sup, Obj.pack_sup, Obj.relabel_sup (qDivision _ _ _).symm,
    full_sup, full_tensor, full_tensor]

end

end FullBand

namespace FullBand

omit [B.VanishingBatch] in
lemma creindex_eq (e : I ≃ J) (a : ComplexBand B t I) :
    a.creindex e = a.reindex (e.prodCongr (Equiv.refl Bool)) := rfl

lemma ctensor_eq (a : ComplexBand B t I) (b : ComplexBand B t J) :
    a.ctensor b = (a.tensor b).reindex (Equiv.sumProdDistrib I J Bool).symm :=
  ((a.shows.tensor b.shows).reindex _).eq

lemma cgradeQ_eq (a : ComplexBand B t (I ⊕ J)) :
    a.cgradeQ = (a.reindex (Equiv.sumProdDistrib I J Bool)).gradeQ :=
  (a.shows.reindex _).gradeQ.eq

lemma cgradeK_eq (a : ComplexBand B t (I ⊕ J)) :
    a.cgradeK = (a.reindex (Equiv.sumProdDistrib I J Bool)).gradeK :=
  (a.shows.reindex _).gradeK.eq

lemma family_eq (a : I → FullBand B t Unit) :
    family a = (pile a).reindex (Equiv.prodPUnit I) :=
  ((BandFamily.Shows.pile fun i => (a i).shows).reindex _).eq

lemma cpile_eq (a : J → ComplexBand B t I) :
    cpile a = (pile a).reindex (Equiv.prodAssoc J I Bool).symm :=
  ((BandFamily.Shows.pile fun i => (a i).shows).reindex _).eq

lemma toComplex_eq (a : FullBand B t I) :
    a.toComplex = (pile fun _ : Bool => a).reindex (Equiv.prodComm Bool I) :=
  ((BandFamily.Shows.pile fun _ : Bool => a.shows).reindex _).eq

end FullBand

namespace BandFamily.Shows

lemma creindex {x : ComplexBandFamily B t I} {a} (h : x.Shows a) (e : I ≃ J) :
    (x.creindex e).Shows (a.creindex e) :=
  h.reindex (e.prodCongr (Equiv.refl Bool))

lemma ctensor {x : ComplexBandFamily B t I} {y : ComplexBandFamily B t J} {a b} (h : x.Shows a) (h' : y.Shows b) :
    (x.ctensor y).Shows (a.ctensor b) := by
  rw [FullBand.ctensor_eq]
  exact (h.tensor h').reindex _

lemma cgradeQ {x : ComplexBandFamily B t (I ⊕ J)} {a} (h : x.Shows a) :
    x.cgradeQ.Shows a.cgradeQ := by
  rw [FullBand.cgradeQ_eq]
  exact (h.reindex _).gradeQ

lemma cgradeK {x : ComplexBandFamily B t (I ⊕ J)} {a} (h : x.Shows a) :
    x.cgradeK.Shows a.cgradeK := by
  rw [FullBand.cgradeK_eq]
  exact (h.reindex _).gradeK

lemma family {x : I → BandFamily B t Unit} {a} (h : ∀ i, (x i).Shows (a i)) :
    (BandFamily.family x).Shows (FullBand.family a) := by
  rw [FullBand.family_eq]
  exact (pile h).reindex _

lemma cpile {x : J → ComplexBandFamily B t I} {a} (h : ∀ j, (x j).Shows (a j)) :
    (BandFamily.cpile x).Shows (FullBand.cpile a) := by
  rw [FullBand.cpile_eq]
  exact (pile h).reindex _

lemma toComplex {x : BandFamily B t I} {a} (h : x.Shows a) :
    x.toComplex.Shows a.toComplex := by
  rw [FullBand.toComplex_eq]
  exact (pile fun _ => h).reindex _

end BandFamily.Shows

namespace FullBand

lemma cfamily_eq (a : I → ComplexBand B t Unit) :
    cfamily a = (cpile a).creindex (Equiv.prodPUnit I) :=
  ((BandFamily.Shows.cpile fun i => (a i).shows).creindex _).eq

variable (a a' : ComplexBand B t I) (b b' : ComplexBand B t J)

lemma Dshift_ctensor {s} (hs : 0 ≤ s) :
    (a.ctensor b).Dshift s (a'.ctensor b') = a.Dshift s a' + b.Dshift s b' := by
  rw [ctensor_eq, ctensor_eq, Dshift_reindex _ _ _ hs, Dshift_tensor _ _ _ _ hs]

lemma D_ctensor : (a.ctensor b).D (a'.ctensor b') = a.D a' + b.D b' :=
  Dshift_ctensor a a' b b' le_rfl

lemma ctensor_le_iff : a.ctensor b ≤ a'.ctensor b' ↔ a ≤ a' ∧ b ≤ b' := by
  rw [ctensor_eq, ctensor_eq, reindex_le_reindex, tensor_le_iff]

lemma ctensor_inf :
    (a ⊓ a').ctensor (b ⊓ b') = a.ctensor b ⊓ a'.ctensor b' := by
  rw [ctensor_eq, tensor_inf, reindex_inf, ctensor_eq, ctensor_eq]

lemma ctensor_sup :
    (a ⊔ a').ctensor (b ⊔ b') = a.ctensor b ⊔ a'.ctensor b' := by
  rw [ctensor_eq, tensor_sup, reindex_sup, ctensor_eq, ctensor_eq]

end FullBand

lemma BandFamily.Shows.cfamily {x : I → ComplexBandFamily B t Unit} {a} (h : ∀ i, (x i).Shows (a i)) :
    (BandFamily.cfamily x).Shows (FullBand.cfamily a) := by
  rw [FullBand.cfamily_eq]
  exact (BandFamily.Shows.cpile h).creindex _

end OAI.NumberTheory.Transcendence.PeriodBounds
