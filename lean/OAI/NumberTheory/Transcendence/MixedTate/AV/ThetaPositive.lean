module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.ThetaBound
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine

/-!
# Theta and Riemann form

Theta data on dual of a very ample bundle yield a positive definite
Hermitian form and thus a Riemann form.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {k : Type} [Field k] {s : (Sp k).pt ℂ} {A : AGp (Sp k)}
    {L : A.alg.X.Line}

namespace Theta

variable [ExpTheory] (T : A.Theta s L)

lemma exp_zero (h : A.AbVar) (hL : L.IsVeryAmple A.alg.π)
    (v : A.Lie s) (hv : 0 ≤ T.g v) :
    A.exp s v = 0 := by
  obtain ⟨ι,_,f,hf,i⟩ := LineBundle.isVeryAmple_iff.mp hL
  have rep (w) : PSpace.Rep (hf.hom.pt (A.exp s w).val)
      (fun j => T.ratio (f j) w) := by
    convert (hf.hasCoords.rep (A.exp s w).val).unit_smul (T.p w)⁻¹ using 1
    ext1
    simp [ratio,Units.smul_def,div_eq_mul_inv,mul_comm]
  have eq : hf.hom.pt (A.exp s v).val = hf.hom.pt (A.exp s 0).val :=
    (rep v).unique (by
      convert rep 0 using 1
      exact funext (fun j => T.ratio_constant h (hf.reg j) v hv))
  rw [map_zero] at eq
  apply pt.ext
  apply (prod.lift A.alg.π hf.hom).pt_injective
  refine Scheme.pt.ext (Limits.prod.hom_ext ?_ ?_)
  · change (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _
    simp only [Category.assoc,prod.lift_fst]
    exact congrArg Scheme.pt.hom ((A.exp s v).property.trans (0 : A.pt s).property.symm)
  · change (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _
    simp only [Category.assoc,prod.lift_snd]
    exact congrArg Scheme.pt.hom eq

lemma negative (h : A.AbVar) (hL : L.IsVeryAmple A.alg.π)
    (v : A.Lie s) (hv : v ≠ 0) :
    (T.H v v).re < 0 := by
  by_contra! hn
  let f (z : ℂ) : A.lattice s :=
    ⟨z • v,mem_lattice.mpr (T.exp_zero h hL _ (by rw [g_smul,g]; positivity))⟩
  have e : f 1 = f 0 :=
    (isPreconnected_range (f := f) (continuous_induced_rng.mpr (by
      change Continuous fun z : ℂ => z • v
      fun_prop))).subsingleton (Set.mem_range_self _) (Set.mem_range_self _)
  exact hv (by simpa [f] using congrArg Subtype.val e)

def Positive : Prop := ∀ v : A.Lie s, v ≠ 0 → 0 < (T.H v v).re

lemma positive (h : A.AbVar) (hL : L⁻¹.IsVeryAmple A.alg.π) : T.Positive := by
  intro v hv
  simpa using T.inv.negative h hL v hv

def riemann (h : A.AbVar) (p : T.Positive) : A.Riemann s where
  form := A.curv s L
  alt := curv_alt L
  compat := curv_I L
  integral := curv_integral L
  pos v hv := by
    have hv := p v hv
    rw [T.H_eq h,herm_re] at hv
    exact pos_of_mul_pos_right hv Real.pi_pos.le

lemma pair (h : A.AbVar) (p : T.Positive) (v w : A.Lie s) :
    T.H v w - T.H w v = tatePeriod * (T.riemann h p).form v w := by
  rw [T.H_eq h]
  exact herm_sub ..

end Theta
end OAI.NumberTheory.Transcendence.AGp
