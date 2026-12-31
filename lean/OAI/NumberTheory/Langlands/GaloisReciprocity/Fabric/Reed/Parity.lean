module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Thermal
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kin
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.KinMap
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.RedExact

/-!
# Balance of paired colengths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  (r s : Reed A) {X : B.R.N}

open Arith.Bundle.Panel
open Filter Topology

def balance (x : r.Pan X) : ℝ :=
  if r.y = s.y then x.colen else r.thermal x

/-- Transposition of colength. For comparison of a Reed to itself,
this says nothing about leakage; only a corollary. -/
class Parity : Prop where
  eq {X : B.R.N} {q G p} {x : r.Pan X} {y : s.Pan X} (h : r.Paired s q G p x y) :
    y.colen = r.balance s x

theorem continuousOn_balance (p : Profile T.K) :
    ContinuousOn (r.balance s) (Set.Ici (r.slot p X)) := by
  unfold balance
  split
  · exact (continuous_const.sub continuous_rk).continuousOn
  · exact r.continuousOn_thermal p

theorem balance_modular [r.DL] [HaveDiagLength] [B.Valid] [T.Valid]
    [SecondCountableTopology T.K] [r.M.R.IsDense]
    {p x y} (hx : r.Fits (X := X) p x) (hy : r.Fits p y) :
    r.balance s (x ⊔ y) + r.balance s (x ⊓ y) = r.balance s x + r.balance s y := by
  unfold balance
  split
  · unfold colen; linear_combination -rk_sup_add_rk_inf x y
  · exact r.thermal_modular hx hy

section
variable [r.M.R.IsDense] [s.M.R.IsDense]
  [r.M.R.FormComplete] [s.M.R.FormComplete]

theorem balance_red (p : Profile T.K) (x : (duo T).pred X) :
    (s.red (r.turn s p) x).colen = r.balance s (r.red p x) := by
  rw [colen_red, turn, balance]
  split
  · rw [colen_red]
  · rw [Profile.mass_dual, thermal_red]

variable [r.DL] [HaveDiagLength] [B.Valid] [T.Valid]
  [SecondCountableTopology T.K]

theorem parity_of_le
    (le : ∀ {X} {q p} {x : r.Pan X} {y : s.Pan X} (_ : r.Paired s q ⊤ p x y),
      y.colen ≤ r.balance s x) :
    r.Parity s where
  eq {X q G p x y} h := by
    let D (m : Motif T X) := r.balance s (r.pan m) - (s.pan (r.flip s m)).colen
    have modl (m n : Motif T X) : D (m.join n) + D (m.meet n) = D m + D n := by
      have e := r.balance_modular s ((r.fits_pan m).mono le_sup_left)
        ((r.fits_pan n).mono le_sup_right)
      dsimp only [D]
      rw [flip_join, flip_meet, pan_join, pan_join, pan_meet, pan_meet]
      unfold colen
      linear_combination e + rk_sup_add_rk_inf (s.pan (r.flip s m)) (s.pan (r.flip s n))
    have pos {m} (a : Permitted q G m) : 0 ≤ D m :=
      sub_nonneg.mpr (le (((a.paired r s).mono le_rfl le_top)))
    have zero {m} (a : Permitted q G m) : D m = 0 := by
      induction m with
      | red f d => exact sub_eq_zero.mpr (r.balance_red s f d).symm
      | join m n i j =>
        have k := pos (m := m.meet n) ⟨a.1,a.2⟩
        linarith only [k, pos a, modl m n, i a.1, j a.2]
      | meet m n i j =>
        have k := pos (m := m.join n) ⟨a.1,a.2⟩
        linarith only [k, pos a, modl m n, i a.1, j a.2]
    obtain ⟨a,ha,hp,l,r'⟩ := h.approx
    have l' := (r.continuousOn_balance s p x h.left).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨l, .of_forall fun n => (hp n).left⟩)
    have c : Continuous (fun y : s.Pan X => y.colen) :=
      continuous_const.sub continuous_rk
    exact tendsto_nhds_unique ((c.tendsto y).comp r')
      (l'.congr (fun n => sub_eq_zero.mp (zero (ha n))))

end

namespace Paired

variable {r s} [r.Parity s] {q : LieQuotient T.K} {G : (duo T).Sub}
  {p : Profile T.K} {x u : r.Pan X} {y v : s.Pan X}

theorem parity_gap (h : r.Paired s q G p x y) (k : r.Paired s q G p u v) :
    gap y v = r.balance s u - r.balance s (x ⊔ u) := by
  rw [gap_colen, Parity.eq k, Parity.eq (h.sup k.kin)]

theorem le (h : r.Paired s q G p x y) (k : r.Paired s q G p u v)
    (hx : x ≤ u) : y ≤ v := by
  rw [← gap_eq_zero, parity_gap h k, sup_eq_right.mpr hx, sub_self]

theorem limit [CompleteSpace (s.Pan X)]
    {a : ℕ → r.Pan X} {b : ℕ → s.Pan X}
    (h : ∀ n, r.Paired s q G p (a n) (b n)) (l : Tendsto a atTop (𝓝 x)) :
    ∃ y, r.Paired s q G p x y ∧ Tendsto b atTop (𝓝 y) := by
  have hx := ge_of_tendsto l (.of_forall (fun n => (h n).left))
  have c := (r.continuousOn_balance s p x hx).tendsto
  have hp {i j : ℕ × ℕ → ℕ} (hi : Tendsto i atTop atTop) (hj : Tendsto j atTop atTop) :
      Tendsto (fun n => gap (b (i n)) (b (j n))) atTop (𝓝 0) := by
    have l₁ := (l.comp hi).sup_nhds (l.comp hj)
    rw [sup_idem] at l₁
    have l₂ := c.comp (tendsto_nhdsWithin_iff.mpr
      ⟨l₁,.of_forall fun n => (h _).left.trans le_sup_left⟩)
    have l₃ := c.comp (tendsto_nhdsWithin_iff.mpr ⟨l.comp hj,.of_forall fun n => (h _).left⟩)
    have l₄ := l₃.sub l₂
    rw [sub_self] at l₄
    exact l₄.congr (fun n => (parity_gap (h _) (h _)).symm)
  have cau : CauchySeq b := by
    have f : Tendsto (Prod.fst (α := ℕ) (β := ℕ)) atTop atTop :=
      by rw [← prod_atTop_atTop_eq]; exact tendsto_fst
    have g : Tendsto (Prod.snd (α := ℕ) (β := ℕ)) atTop atTop :=
      by rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp only [dist_eq_rdist, rdist]
    simpa using (hp f g).add (hp g f)
  obtain ⟨y,k⟩ := cauchySeq_tendsto_of_complete cau
  exact ⟨y,isClosed_paired.mem_of_tendsto (l.prodMk_nhds k) (.of_forall h),k⟩

end Paired

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
