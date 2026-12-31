module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Pitch
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.WaveOps
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Turntable

Fourier transfer under restriction to a rose action.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open scoped RealInnerProductSpace Analysis.Langlands.Frobenius
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [Group A] [TopologicalSpace A]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

variable [IsCompactLie A] {J : Wheel A V}

lemma sandwich [RowPW A] {Y : UDual A} {X B : Y.Mat} (hx : X ≠ 0)
    (h : ∀ a, X * Y.ρ a * B = 0) : B = 0 := by
  refine tr_ext Y (fun M => ?_)
  rw [zero_mul,map_zero]
  suffices tr Y (B*M) • X = 0 from (smul_eq_zero.mp this).resolve_right hx
  calc
    _ = X * (tr Y (B*M) • 1) := by rw [mul_smul_comm,mul_one]
    _ = 0 := by
      rw [← schur_avg, ← Mean.cen_const_mul]
      refine Eq.trans ?_ ((Haar A).cen_const _)
      exact Mean.cen_congr _ (fun a => by rw [← mul_assoc,← mul_assoc,← mul_assoc,
        h,zero_mul,zero_mul])

lemma Carries.transfer [RowPW A] {ρ : A →* Box n} {d} {T : Box n}
    (c : Carries J ρ d T)
    (Y : UDual A) (F : Box n →ₗ[ℝ] Y.Mat)
    (shift : ∀ m a, F (m * ρ a) = F m * Y.ρ a)
    (h : F T ≠ 0) :
    SquareLaw J Y d := by
  obtain ⟨D,s,k⟩ := c
  have ys : Spins Y.ρ Y.diff := Y.urep.ρ_exp
  have df m x : F (m * D x) = F m * Y.diff x := by
    have g := F.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((s.deriv x).const_mul m)
    change HasDerivAt (fun t : ℝ => F (m * ρ (LieAlg.exp (t • x)))) (F (m * D x)) 0 at g
    simp_rw [shift] at g
    exact g.unique ((ys.deriv x).const_mul (F m))
  rw [squareLaw_iff]
  intro v
  have pv m : F (m * pulse J D v) = F m * pulse J Y.diff v := by
    obtain ⟨_,_,p⟩ := exists_packet J v
    rw [p.energy,p.energy, Finset.mul_sum, Finset.mul_sum,map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [← mul_assoc, df,df,mul_assoc])
  refine sub_eq_zero.mp (sandwich (Y:=Y) h (fun a => ?_))
  rw [← shift,mul_sub,← pv,k,map_smul,mul_smul_comm,mul_one,sub_self]

/-- Haar intertwiner. -/
def switcher (ρ : A →* Box n) (Y : UDual A) (L : Box n →ₗ[ℝ] ℝ) :
    Box n →ₗ[ℝ] Y.Mat where
  toFun T := (Haar A).cen fun a => L (T * ρ a⁻¹) • Y.ρ a
  map_add' _ _ := by simp only [add_mul,map_add,add_smul,Mean.cen_add]
  map_smul' _ _ := by simp only [smul_mul_assoc,map_smul,smul_eq_mul,
    mul_smul,Mean.cen_smul,RingHom.id_apply]

lemma switcher_shift {ρ : A →* Box n} (cp : Continuous ρ)
    (Y : UDual A) (L : Box n →ₗ[ℝ] ℝ) (m : Box n) (b : A) :
    switcher ρ Y L (m * ρ b) = switcher ρ Y L m * Y.ρ b := by
  simp only [switcher,LinearMap.coe_mk,AddHom.coe_mk]
  rw [← haar_cen_right b,← Mean.cen_mul_const]
  · refine Mean.cen_congr _ (fun a => ?_)
    rw [mul_assoc, ← map_mul, mul_inv_rev,mul_inv_cancel_left,map_mul Y.ρ,smul_mul_assoc]
  exact (L.continuous_of_finiteDimensional.comp (continuous_const.mul
    (cp.comp continuous_inv))).smul (continuous_ρ Y)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

variable (a : A →ₜ* G) (Y : UDual A)

omit [T2Space G] in
def scan (f : G → ℝ) (y : G) : Y.Mat :=
  row Y (fun b => f (y * a b))

omit [T2Space G] [CompactSpace G] in
lemma continuous_scan {f : G → ℝ} (cf : Continuous f) : Continuous (scan a Y f) :=
  continuous_row Y (cf.comp (continuous_fst.mul (a.continuous.comp continuous_snd)))

private abbrev subrep (X : UDual G) := X.ρ.comp a.toMonoidHom

lemma scan_switch {f : G → ℝ} (cf : Continuous f)
    (l : Y.Mat →ₗ[ℝ] ℝ) (X : UDual G) (L : X.Mat →ₗ[ℝ] ℝ) :
    L (row X (fun y => l (scan a Y f y))) =
      l (switcher (X.ρ.comp a.toMonoidHom) Y L (row X f)) := by
  let k (b : A) (y : G) := l (Y.ρ b) * f (y * a b)
  have c : Continuous (Function.uncurry k) :=
    (l.continuous_of_finiteDimensional.comp ((continuous_ρ Y).comp continuous_fst)).mul
      (cf.comp (continuous_snd.mul (a.continuous.comp continuous_fst)))
  have e : (fun y => l (scan a Y f y)) = (fun y => (Haar A).expect fun b => k b y) := by
    funext y
    rw [scan,row, Mean.dual_cen]
    exact Mean.congr _ (fun b => by rw [map_smul,smul_eq_mul,mul_comm])
  rw [e, row_expect X (Haar A) c]
  simp only [switcher,LinearMap.coe_mk,AddHom.coe_mk, Mean.dual_cen]
  refine Mean.congr _ (fun b => ?_)
  unfold k
  rw [row_smul,row_right X cf, ← map_inv a,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,mul_comm]
  rfl

variable [RowPW G]

private lemma scan_compare {f g : G → ℝ} (cf : Continuous f) (cg : Continuous g)
    (r : ℝ) (h : ∀ X L, switcher (subrep a X) Y L (row X f) =
      r • switcher (subrep a X) Y L (row X g)) (y : G) :
    scan a Y f y = r • scan a Y g y := by
  refine dual_ext (fun l => ?_)
  rw [map_smul,smul_eq_mul]
  refine congrFun (RowPW.ext (l.continuous_of_finiteDimensional.comp (continuous_scan a Y cf))
    (continuous_const.mul (l.continuous_of_finiteDimensional.comp (continuous_scan a Y cg)))
    (fun X => ?_)) y
  change row X (fun y => l (scan a Y f y)) = row X (fun y => r * l (scan a Y g y))
  rw [row_smul]
  refine dual_ext (fun L => ?_)
  rw [map_smul,scan_switch a Y cf,scan_switch a Y cg, ← map_smul]
  exact congrArg l (h X L)

variable [RowPW A]

lemma spectrum_transfer {d : UDual G → ℝ} {e : UDual A → ℝ} {f : ℝ → G → ℝ}
    (hf : Spectrum d f) (pos : ∀ X, 0 ≤ d X)
    (rate : ScaleLaw J e)
    (c : ∀ X t, 0 < t → row X (f t) ≠ 0 →
      Carries J (X.ρ.comp a.toMonoidHom) (d X) (row X (f t)))
    (y) :
    Spectrum e (fun t b => f t (y * a b)) ∧
    ∀ Y t, 0 < t → row Y (fun b => f t (y * a b)) ≠ 0 → SquareLaw J Y (e Y) := by
  have k Y t (ht : 0 < t) (X : UDual G) L
      (ne : switcher (subrep a X) Y L (row X (f t)) ≠ 0) :
      e Y = d X ∧ SquareLaw J Y (e Y) := by
    have n : row X (f t) ≠ 0 := fun z => ne (by rw [z,map_zero])
    have sq : SquareLaw J Y (d X) := (c X t ht n).transfer Y _
      (switcher_shift (ρ:=subrep a X) ((continuous_ρ X).comp a.continuous) Y L) ne
    rw [rate.unique Y _ (pos _) sq]
    exact ⟨rfl,sq⟩
  constructor
  · refine ⟨fun ht => (hf.continuous ht).comp (continuous_const.mul a.continuous),
      fun Y s t hs ht =>
        scan_compare a Y (hf.continuous (hs.trans_le ht)) (hf.continuous hs)
          _ (fun X L => ?_) y⟩
    rw [hf.decay X hs ht,map_smul]
    by_cases n : switcher (subrep a X) Y L (row X (f s)) = 0
    · rw [n,smul_zero,smul_zero]
    rw [(k Y s hs X L n).1]
  · intro Y t ht ne
    by_contra n
    apply ne
    refine (scan_compare a Y (hf.continuous ht) (hf.continuous ht) 0 (fun X L => ?_) y).trans
      (zero_smul ..)
    rw [zero_smul]
    by_contra nz
    exact n (k Y t ht X L nz).2

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
