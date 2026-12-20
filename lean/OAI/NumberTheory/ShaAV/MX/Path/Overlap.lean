module

public import OAI.NumberTheory.ShaAV.MX.Draw
import OAI.NumberTheory.ShaAV.MX.Path.Forward
import OAI.NumberTheory.ShaAV.MX.Path.Shear
import OAI.NumberTheory.ShaAV.MX.Path.Center

/-!
# Coarse packet overlap along paths
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Jets.Raw Filter MvPowerSeries

namespace SAV.MX.Path

variable [NNData] {X : AV} {A : DynData X} {l : ℕ}

local notation "Grid" => A.u.Grid (2^l)
local notation "σ" => Fin X.g

variable [NNTheory] [PathKit] [SmoothKit]

omit [SmoothKit] in
private lemma sum_adm (l : ℕ) (a : A.Path) :
    (pathPoint X l a.1).Adm A.K :=
  (a.2.2.rename _).add ((X.param.adm_inc A.defined
    (X.param_defined A.defined) l).rename _) A.defined

/-- Choose packet variables to insert the moving path. -/
private lemma patch (l : ℕ) (a : A.Path) :
    ∃ s : Shear A.K σ, (X.param.inc l).subst s.dst = pathPoint X l a.1 := by
  let z := pathPoint X l a.1
  have hz : z.base = 0 := by simp [z, a.2.1]
  let t := (2^l : ℕ) • z
  have ht : t.base = 0 := by simp [t, hz]
  let r : Unit ⊕ σ → MvPowerSeries σ ℂ := Sum.elim (fun _ => 0) MvPowerSeries.X
  have hr : HasSubst r :=
    hasSubst_of_constantCoeff_zero (by rintro (_|_) <;> simp [r])
  have he : z.subst r = X.param.inc l := by
    unfold z
    rw [pathPoint, PV.Inf.add_subst,
      PV.Inf.subst_rename _ _ hr, PV.Inf.subst_rename _ _ hr]
    change a.1.subst 0 + (X.param.inc l).subst MvPowerSeries.X = _
    simp [a.2.1]

  have hi (i) : subst r (X.param.evalInf t i) = MvPowerSeries.X i := by
    unfold t
    rw [← X.param.evalInf_subst _ hr, PV.Inf.nsmul_subst, he, X.param.nsmul_inc,
      X.param.evalInf_arc_zero]
  refine ⟨⟨X.param.evalInf t, X.param.cc_center ht,
    X.param.adm_evalInf (X.param_defined A.defined)
      ((sum_adm l a).nsmul _ A.defined), hi⟩, ?_⟩
  apply X.param.nsmul_inj l (by simp) hz
  rw [← PV.Inf.nsmul_subst, X.param.nsmul_inc]
  exact X.param.arc_center ht


variable [ArchTorusKit] [X.Algebraic]

lemma overlap (W : Draw A l) (z : X) (a : A.Path) :
    ∃ c, ∀ j, Overlap (W.pack j) z a j c := by
  obtain ⟨s,hs⟩ := patch l a
  have he (g : Grid) :
      (spot A l z A.still g).subst s.var = spot A l z a g := by
    simp only [spot, DynData.still, add_zero, pathPoint, PV.Inf.add_subst, PV.Inf.add_rename,
      PV.Inf.rename_lift, PV.Inf.subst_lift, PV.Inf.subst_rename _ _ s.hs, add_assoc]
    exact congrArg (X.lift (A.point l g + z) + ·) hs
  obtain ⟨c,hc⟩ := price (s.side Grid)
  refine ⟨c, fun j k => ⟨_, (s.side Grid).mem _ _ _ _, hc c le_rfl j k 0 (Nat.zero_le _),
    s.support X.e_pos X.wt_le, fun x y h => ?_⟩⟩
  refine s.overflow X.e_pos X.wt_le ((W.pack j).forward z A.still k) x y
    (signal W j z A.still y x.1.1) (dvd_mul_left _ _) (fun i hi => ?_) ?_
  · rw [forward,hi]
  rw [Matrix.sub_apply, sub_ne_zero, forward] at h
  rw [signal, subst_mul s.hs, subst_pow s.hs, subst_X s.hs,
    ← frameEval_subst _ _ _ _ _ _ s.hs, he]
  exact h

end SAV.MX.Path
