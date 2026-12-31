module

public import OAI.NumberTheory.Langlands.LatticeModifications.SplitGate
public import OAI.NumberTheory.Langlands.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous

import OAI.NumberTheory.Langlands.LatticeModifications.Quota

/-!
# Stock billing and physical gate action
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open scoped Ac SG
open Filter Lab

namespace Rates.Stock

lemma target_le_bill {m : Micro} (w : Stock m) : w.target ≤ w.bill :=
  pow_le_pow_left₀ (by positivity) (by simpa using m.leafTail_le 0) _

lemma target_close :
    ∀ᶠ m : Micro in comap Micro.M atTop, ∀ w : Stock m,
      Fintype.card w.Leaf ≤ m.lg ^ 10 → (1-m.M⁻¹)*w.bill ≤ w.target := by
  filter_upwards [Micro.mills 0, tendsto_comap.eventually (eventually_ge_atTop (1:ℝ))]
    with m mills hm w h
  have hd : 1 + -(m.peak⁻¹) ≤ m.leafTail 0 / m.tail := by
    have h := neg_le_of_abs_le (mills 0 (by simp))
    rw [neg_zero,Real.exp_zero,mul_one] at h
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hu := one_le_pow₀ (n := 30) m.lg_gt.le
  have hl : m.peak⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hm hu)
  rw [← le_div_iff₀ (by positivity), target, bill, ← div_pow]
  apply le_trans _ (pow_le_pow_left₀ (by linarith) hd _)
  apply le_trans _ (one_add_mul_le_pow (by linarith) _)
  suffices Fintype.card w.Leaf * m.peak⁻¹ ≤ m.M⁻¹ by linarith
  rw [← div_eq_mul_inv, Micro.peak, mul_comm, div_mul_eq_div_div, inv_eq_one_div]
  gcongr
  exact (div_le_one (by positivity)).mpr
    (h.trans (pow_le_pow_right₀ m.lg_gt.le (by decide)))

end Rates.Stock

lemma Take.few (T : Take) :
    ∀ᶠ m in comap Micro.M atTop, ∀ x, Fintype.card (T.stock x m).Leaf ≤ m.lg ^ 10 := by
  have h : Tendsto Micro.lg (comap Micro.M atTop) atTop :=
    Real.tendsto_log_atTop.comp tendsto_comap
  filter_upwards [h.eventually (eventually_ge_atTop (T.badges.card*2:ℝ))] with m hm x
  apply (Nat.cast_le (α := ℝ) |>.mpr (T.card x m)).trans
  push_cast
  apply le_trans _ (pow_le_pow_right₀ m.lg_gt.le (show 2 ≤ 10 by decide))
  rw [mul_comm (m.trunc:ℝ), ← mul_assoc, sq]
  exact mul_le_mul hm m.trunc_le_lg (by positivity) (by positivity)

namespace Take.Splits

variable {T : Take} {A P Q} {m : Micro}
variable (sp : T.Splits A P Q)
include sp

lemma mass (x : Badge → Chip) {k} (u : T.Uniform k m) :
    P.mass A k.micro = (T.stock x m).bill * Q.mass A k.micro := by
  have h := sp.prod (fun _ m _ => m.tail) u
  simp only [body, Take.lot, Finset.prod_const, Finset.card_univ] at h
  exact h

lemma unit {Leg : Type} [Fintype Leg] {c : ClockData Leg} (q : Gears) (s : Schedule c)
    (x : Badge → Chip) {k} (u : T.Uniform k m) :
    P.unit A q s x k.micro = (T.stock x m).bill * Q.unit A q s x k.micro := by
  rw [Reserve.unit, Reserve.unit, sp.mass x u]; ring

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes} {S : FieldSetup F}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type*} (r : Station I l y) (i : I)

lemma quota (u : T.Uniform (r.lens i) m) :
    r.quota P A i = (T.stock r.x m).bill * r.quota Q A i := by
  rw [Station.quota_eq, Station.quota_eq, sp.mass r.x u, mul_assoc]

lemma lot (u : T.Uniform (r.lens i) m) :
    r.lot P A i = (T.stock r.x m).target * r.lot Q A i := by
  have h := sp.prod (fun b m j => m.leafTail (m.fee ((r.s i).score b) j)) u
  unfold body Take.lot at h
  rw [← Finset.prod_attach A, ← Finset.prod_attach A] at h
  change r.lot _ _ _ = (∏ _ : T.Leaf m, m.leafTail 0) * r.lot _ _ _ at h
  rw [Finset.prod_const, Finset.card_univ] at h
  exact h

end Take.Splits

variable {K : LabelKit}

namespace KitRep
variable {A B D : Lab K}

section
variable {N M : Ac} [Tensor N] [Tensor M] (R : KitRep K N)

/-- Physical merger via a gate. -/
def solder (g : Gate (A.prod B) D) :
    IsoA (R.wire A ⊗ₒ R.wire B) (R.wire D) :=
  (R.tensIso A B).trans (R.gate g)

lemma solder_map (g : Gate (A.prod B) D) (F : TFun N M) :
    (solder (R.seq F.core) g).hom =
      (F.mul _ _).hom ≫ₐ F.map (R.solder g).hom := by
  let v := (F.mul (R.wire A) (R.wire B)).hom
  let t := (R.tensIso A B).hom
  let h := (R.gate g).hom
  change (v ≫ₐ F.map t) ≫ₐ F.map h = v ≫ₐ F.map (t ≫ₐ h)
  rw [F.map_seq, Mor.seq_assoc]

lemma solder_push [Abel N] [TensorRightExact N] (g : Gate (A.prod B) D) (x y) :
    (R.solder g).hom.push (x.tensor y) = R.sub.act g (R.sub.mul x y) :=
  Mor.seq_push _ _ _

end
end KitRep

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

lemma KitRep.solder_fiber {A B D : Lab K} (R : KitRep K (FB C)) (g : Gate (A.prod B) D) :
    (R.fiber.solder g).hom = (gen C).map (R.solder g).hom := by
  exact (R.solder_map g (genT C)).trans (Mor.aid_seq _)

variable [VelocityKit.{0}] {R : RateAtlas K} {p : Nat.Primes}
lemma Vocalist.solder {A B D : Lab K} (q : Vocalist R p C) (g : Gate (A.prod B) D)
    (x : q.vox.cuts A) (y : q.vox.cuts B) :
    ((gen C).map (q.rep.solder g).hom).push (x.tensor y) =
      q.vox.weave.act g (q.vox.weave.mul x y) := by
  rw [← q.rep.solder_fiber]
  exact q.rep.fiber.solder_push g x y

namespace Take.Splits

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {T : Take} {A P Q} {m : Micro}
variable {I : Type*} (q : Vocalist R p C) (r : Station I l y) (i : I) (sp : T.Splits A P Q)

lemma solder (u : T.Uniform (r.lens i) m) (X : r.poses A i) :
    ((gen C).map (q.rep.solder (sp.gate R S.chassis r.x u)).hom).push
      (((T.stock r.x m).coupon q.vox (sp.tracks r i m X)).tensor (r.cut q.vox Q A i X)) =
    r.cut q.vox P A i X :=
  (q.solder ..).trans (sp.cut _ _ _ u X)

lemma solder_flip (u : T.Uniform (r.lens i) m) (X : r.poses A i) :
    ((gen C).map (q.rep.solder (sp.flip R S.chassis r.x u)).hom).push
      ((r.cut q.vox Q A i X).tensor ((T.stock r.x m).coupon q.vox (sp.tracks r i m X))) =
    r.cut q.vox P A i X :=
  (q.solder ..).trans (sp.cut_flip _ _ _ u X)

end Take.Splits
end OAI.NumberTheory.Langlands.LatticeModifications
