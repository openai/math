module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Price
public import OAI.NumberTheory.Langlands.AG.WeakCone
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameMul
public import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Functions

/-! # Invariant line sections with pricing -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse
open AG _root_.CategoryTheory
open scoped TensorProduct

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
    {A : CommAlgCat.{0} k}

/-- An actual invariant section and line bundle. -/
structure Ink (G : GD X) where
  line : ELine G
  sec : line.sheaf.val.Sec
  inv : line.sheaf.InvariantSec sec

namespace Ink
variable (m n : Ink G)

def one (G : GD X) : Ink G where
  line := .one G
  sec := (1 : (QC.unit X).Sec)
  inv := fun _ _ _ _ _ => rfl

def mul : Ink G where
  line := m.line.mul n.line
  sec := m.sec.tensor n.sec
  inv := fun _ x _ _ h =>
    show (m.line.sheaf.act h (m.sec.eval x)) ⊗ₜ[_] _ = _ from
      (congrArg₂ (fun a b => a ⊗ₜ[_] b) (m.inv h) (n.inv h))

def live (x : X A) : Prop := m.sec.eval x ≠ 0

def fee [IsLocalRing A] (x : X A) (v : A → ℝ) :=
  v ((QC.Line.Frame.nonempty m.line.val x).some.coeff (m.sec.eval x))

section
variable [IsLocalRing A] (x : X A)

lemma live_one : (one G).live x := (one_ne_zero : (1 : A) ≠ 0)

omit [IsLocalRing A] in
lemma live_iff (e : m.line.val.Frame x) :
    m.live x ↔ e.coeff (m.sec.eval x) ≠ 0 := (map_ne_zero_iff e.coeffL e.coeffL.injective).symm

omit [IsLocalRing A] in
lemma coeff_product (e : m.line.val.Frame x) (d : n.line.val.Frame x) :
    (show (m.mul n).line.val.Frame x from e.mul d).coeff ((m.mul n).sec.eval x) =
      e.coeff (m.sec.eval x) * d.coeff (n.sec.eval x) :=
  e.coeff_mul d _ _

lemma live_mul [IsDomain A] : (m.mul n).live x ↔ m.live x ∧ n.live x := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty m.line.val x
  obtain ⟨d⟩ := QC.Line.Frame.nonempty n.line.val x
  rw [live_iff _ _ (e.mul d), coeff_product,mul_ne_zero_iff,
    ← live_iff, ← live_iff]

variable {v : A → ℝ}

lemma cost_one (hv : Cost v) : v 1 = 0 :=
  add_left_cancel ((add_zero _).trans ((congrArg v (one_mul 1)).symm.trans
    (hv.mul one_ne_zero one_ne_zero))).symm

lemma cost_unit (hv : Cost v) (a : Aˣ) : v a = 0 :=
  (add_eq_zero_iff_of_nonneg (hv.nonneg a.ne_zero) (hv.nonneg (a⁻¹).ne_zero)).mp
    (by rw [← hv.mul a.ne_zero (a⁻¹).ne_zero,Units.mul_inv,cost_one hv]) |>.1

lemma fee_eq (hv : Cost v) (e : m.line.val.Frame x) :
    m.fee x v = v (e.coeff (m.sec.eval x)) := by
  unfold fee
  rw [← e.scale_ratio ((QC.Line.Frame.nonempty ..).some),QC.Line.Frame.coeff_scale]
  by_cases h : e.coeff (m.sec.eval x) = 0
  · rw [h,mul_zero]
  · rw [hv.mul (Units.ne_zero _) h,cost_unit hv,zero_add]

lemma fee_nonneg (hv : Cost v) (h : m.live x) : 0 ≤ m.fee x v :=
  hv.nonneg ((m.live_iff x _).mp h)

lemma fee_one (hv : Cost v) : (one G).fee x v = 0 := by
  rw [fee_eq _ _ hv (QC.Line.Frame.one x)]
  exact cost_one hv

lemma fee_mul (hv : Cost v) (hm : m.live x) (hn : n.live x) :
    (m.mul n).fee x v = m.fee x v + n.fee x v := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty m.line.val x
  obtain ⟨d⟩ := QC.Line.Frame.nonempty n.line.val x
  rw [fee_eq _ _ hv (e.mul d), coeff_product, m.fee_eq x hv e,n.fee_eq x hv d]
  exact hv.mul ((m.live_iff x e).mp hm) ((n.live_iff x d).mp hn)

end

structure Matches {I : Type} (f : I → Ink G) (t : Finset I) (m : Ink G) : Prop where
  cls : m.line.cls = ∑ i ∈ t, (f i).line.cls
  live {A : CommAlgCat.{0} k} [IsDomain A] [IsLocalRing A] (x : X A) :
    m.live x ↔ ∀ i ∈ t, (f i).live x
  fee {A : CommAlgCat.{0} k} [IsDomain A] [IsLocalRing A] (x : X A) {v : A → ℝ}
    (hv : Cost v) (h : m.live x) : m.fee x v = ∑ i ∈ t, (f i).fee x v

lemma matches_sum {I : Type} (f : I → Ink G) (t : Finset I) :
    ∃ m, Matches f t m := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨one G, ?_,fun x => by simp [live_one],fun x v hv _ => ?_⟩
    · rw [Finset.sum_empty]; rfl
    · rw [fee_one x hv, Finset.sum_empty]
  | @insert i t h ih =>
    obtain ⟨m,M⟩ := ih
    refine ⟨(f i).mul m, ?_,fun x => ?_,fun x v hv hx => ?_⟩
    · rw [Finset.sum_insert h, ← M.cls]; rfl
    · simp [live_mul,M.live]
    · obtain ⟨a,b⟩ := (live_mul ..).mp hx
      rw [Finset.sum_insert h,fee_mul _ _ x hv a b,M.fee x hv b]

structure Built (m : Ink G) (L : ELine G) (r : ℕ) (s : L.sheaf.val.Sec) : Prop where
  inv : L.sheaf.InvariantSec s
  live {A : CommAlgCat.{0} k} [IsDomain A] [IsLocalRing A] (x : X A) :
    s.eval x ≠ 0 ↔ m.live x
  fee {A : CommAlgCat.{0} k} [IsDomain A] [IsLocalRing A] (x : X A) {v : A → ℝ}
    (hv : Cost v) (h : m.live x) (e : L.val.Frame x) :
    v (e.coeff (s.eval x)) = r * m.fee x v

lemma built_power (L : ELine G) {r : ℕ} (hr : 0 < r) (h : L.cls = r • m.line.cls) :
    ∃ s, Built m L r s := by
  obtain ⟨n,N⟩ := matches_sum (fun _ : Fin r => m) Finset.univ
  obtain ⟨e⟩ := (ELine.cls_eq_iff n.line L).mp (by simp [N.cls,h])
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let i := (EQC.forget G).mapIso e
  refine ⟨n.sec.map i.hom,?_,fun x => ?_,fun x v hv hx d => ?_⟩
  · intro A x y a h
    exact (e.hom.app_act h _).symm.trans (congrArg _ (n.inv h))
  · have hi : Function.Injective (i.hom.appL x) :=
      Function.LeftInverse.injective (g := i.inv.app x) (QC.inv_hom_app i x)
    exact (map_ne_zero_iff _ hi).trans (by change n.live _ ↔ _; simp [N.live])
  · let d' : n.line.val.Frame x := d.transport i.symm
    have hn : n.live x := (N.live x).mpr fun _ _ => hx
    calc
      _ = n.fee x v := (n.fee_eq x hv d').symm
      _ = _ := by simp [N.fee x hv hn]

lemma clear_scalar {M : Type*} [AddCommGroup M] (x y : M) (c : ℚ) (hc : 0 < c)
    (e : (1 : ℚ) ⊗ₜ[ℤ] x = c • ((1 : ℚ) ⊗ₜ[ℤ] y)) :
    ∃ d n : ℕ, 0 < d ∧ 0 < n ∧ d * c = n ∧ d • x = n • y := by
  let a := c.num.toNat
  have hca : (c.den : ℚ) * c = a := by
    rw [Rat.den_mul_eq_num, ← Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr hc.le)]
  have h : (TensorProduct.mk ℤ ℚ M 1) (c.den • x) = (TensorProduct.mk ℤ ℚ M 1) (a • y) := by
    rw [map_nsmul,map_nsmul,TensorProduct.mk_apply,e, ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul,hca,
      Nat.cast_smul_eq_nsmul]
    rfl
  obtain ⟨⟨k,hk⟩,hk'⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors ℤ) h
  have pos := Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hk)
  have pa : (0 : ℚ) < a := by rw [← hca]; exact mul_pos (by exact_mod_cast c.den_pos) hc
  refine ⟨k.natAbs*c.den,k.natAbs*a,mul_pos pos c.den_pos,mul_pos pos (by exact_mod_cast pa),?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,hca]
  · rw [mul_smul,mul_smul, ← natCast_zsmul,← natCast_zsmul (a • y) _,
      Int.natCast_natAbs]
    cases abs_cases k with
    | inl h => rw [h.1]; exact hk'
    | inr h => rw [h.1,neg_smul,neg_smul]; exact congrArg _ hk'

lemma realize (L : ELine G) (c : ℚ) (hc : 0 < c)
    (e : (1 : ℚ) ⊗ₜ[ℤ] L.cls = c • ((1 : ℚ) ⊗ₜ[ℤ] m.line.cls)) :
    ∃ d r : ℕ, 0 < d ∧ d*c = r ∧ ∃ s, Built m (L.pow d) r s := by
  obtain ⟨d,r,hd,hr,e,e'⟩ := clear_scalar _ _ c hc e
  exact ⟨d,r,hd,e,m.built_power _ hr (by rw [ELine.cls_pow,natCast_zsmul,e'])⟩

end Ink
end OAI.NumberTheory.Langlands.LatticeModifications.Hasse
