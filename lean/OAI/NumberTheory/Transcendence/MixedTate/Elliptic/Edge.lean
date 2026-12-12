module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.FamilyCoords
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveTimes

/-!
# Dlog edges: units and regularization

The basic edge (hinge) is the difference of x-coordinates from the mark.
Its translates have zeros and poles only at multiples of the mark.

For weight two we also use the regularized values at zero. We normalize
with a tangent parameter: in our scaled coordinates, use w(z)t. In
particular the derivative at a shifted simple zero has a factor of w(z);
after dividing by w(z)t we get the y-coordinate as regularized value.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory PeriodPair UpperHalfPlane Filter Topology

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {M : ℕ} {z : ℍ} {t : ℂ}

/-- Edge order at zero, for the translate indexed by b. -/
def eorder (b : ZMod M) : ℤ :=
  if b = 0 then -2 else if b = 1 ∨ b = -1 then 1 else 0

section lat

variable (hM : 5 ≤ M)
include hM

lemma mlat_le (z : ℍ) : mlat M z ≤ lat z := by
  intro t ht
  obtain ⟨a,b,rfl⟩ := (mem_mlat hM).mp ht
  exact mem_lat.mpr ⟨a*M,b,by push_cast; ring⟩

lemma lat_iff : t ∈ lat z ↔ ∃ n : ℤ, t - n*z ∈ mlat M z := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨n,a,rfl⟩ := mem_lat.mp h
    exact ⟨n,(mem_mlat hM).mpr ⟨0,a,by push_cast; ring⟩⟩
  · rintro ⟨n,h⟩
    have : n * (z:ℂ) ∈ lat z := mem_lat.mpr ⟨n,0,by simp⟩
    simpa using add_mem (mlat_le hM z h) this

lemma one_ne_neg_one' : (1 : ZMod M) ≠ -1 := by
  have : ((2 : ℕ) : ZMod M) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact fun h => this (by simpa [one_add_one_eq_two] using (add_eq_zero_iff_eq_neg.mpr h))

lemma level_nontrivial : Nontrivial (ZMod M) := ⟨_,_,one_ne_neg_one' hM⟩

end lat

namespace CurvePackage

variable (S : CurvePackage M) (d : S.C.Law)

def H (b : ZMod M) (p : ℂ × ℂ) :=
  let z := ofComplex p.1
  S.wx z (p.2 + b.val*z) - S.wx z z

lemma H_int (n : ℤ) (z : ℍ) (t : ℂ) :
    S.H n (z,t) = S.wx z (t+n*z) - S.wx z z := by
  simp only [H,ofComplex_apply]
  congr 1
  apply S.wx_eq_of_mem
  have := S.neZero
  simpa [sub_mul] using
    (zmul_mlat S.hM z (((n:ZMod M).val:ℤ)-n)).mpr (by simp)


lemma H_one (b : ZMod M) (z : ℍ) (t) :
    S.H b (z,t+1) = S.H b (z,t) := by
  simp only [H, ofComplex_apply]
  congr 1
  apply S.wx_eq_of_mem
  simpa using one_lat (times M z)

lemma H_tau (b : ZMod M) (z : ℍ) (t) :
    S.H b (z,t+z) = S.H (b+1) (z,t) := by
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective b
  simpa only [Int.cast_add,Int.cast_one,S.H_int, add_mul,one_mul,
    add_assoc t, add_comm (z:ℂ) (_ * _)] using (S.H_int (n+1) z t).symm

open Analytic in
lemma wx_joint (h : t ∉ mlat M z) : Joint (fun v => S.wx (ofComplex v)) z t := by
  have g : HolAt (fun p : ℂ × ℂ => S.e (ofComplex p.1) p.2) ((z:ℂ),t) :=
    regAt_subtype_val.comp (S.chart_total z t).regAt
  exact RegAt.analyticAt (RegAt.comp
    (g := fun x : S.E.pt ℂ => x.eval S.C.x)
    (by simpa using (S.C.reg_x _ (S.aff_e.mpr h)).holAt_eval) g)

lemma analytic_a (z : ℍ) :
    AnalyticAt ℂ (fun t => S.wx (ofComplex t) (ofComplex t)) (z : ℂ) := by
  have hz : AnalyticAt ℂ (fun t => (ofComplex t : ℂ)) (z : ℂ) :=
    analyticAt_id.congr (eventuallyEq_coe_comp_ofComplex z.im_pos).symm
  exact Joint.comp (g := id) (by simpa using S.wx_joint (mark_off S.hM z)) analyticAt_id hz

lemma H_analytic (b : ZMod M) (ht : t+b.val*z ∉ mlat M z) :
    AnalyticAt ℂ (S.H b) ((z:ℂ),t) := by
  have hz : AnalyticAt ℂ (fun p : ℂ × ℂ => (ofComplex p.1 : ℂ)) ((z:ℂ),t) :=
    (analyticAt_id.congr (eventuallyEq_coe_comp_ofComplex z.im_pos).symm).comp
      (f := Prod.fst) (x := ((z:ℂ),t)) analyticAt_fst
  exact (Joint.comp (f := fun v => S.wx (ofComplex v)) (by simpa using S.wx_joint ht) analyticAt_fst
    (analyticAt_snd.add (analyticAt_const.mul hz))).sub
    ((S.analytic_a z).comp (f := Prod.fst) (x := ((z:ℂ),t)) analyticAt_fst)

include S in
lemma shift_off (ht : t ∉ lat z) (n : ℕ) : t+n*z ∉ mlat M z :=
  fun e => off_add ht (by exact mem_lat.mpr ⟨n,0,by simp⟩) (mlat_le S.hM z e)

lemma H_ana (b : ZMod M) (ht : t ∉ lat z) :
    AnalyticAt ℂ (S.H b) ((z:ℂ),t) :=
  S.H_analytic b (S.shift_off ht _)

lemma H_ne (b : ZMod M) (ht : t ∉ lat z) : S.H b (z,t) ≠ 0 := by
  have hn : t + b.val*z ∉ lat z := off_add ht (mem_lat.mpr ⟨b.val,0,by simp⟩)
  rw [H, ofComplex_apply, sub_ne_zero, Ne,
    S.wx_iff (S.shift_off ht _) (mark_off S.hM z),not_or]
  exact ⟨fun e => off_add hn (neg_mem (tau_mem z)) (mlat_le S.hM z e),
    fun e => off_add hn (tau_mem z) (mlat_le S.hM z e)⟩

def unitEdge (b : ZMod M) : S.E.Raw :=
  (S.move d b.val).rawMap S.hinge

lemma eval_unitEdge (b : ZMod M) (z : ℍ) (t : ℂ) :
    (S.e z t).eval (S.unitEdge d b) = S.H b (z,t) := by
  simp [unitEdge,← Scheme.pt.eval_pt,S.move_e,S.hinge_eval,H]

lemma unitEdge_unit (b : ZMod M) (x : S.E) (hx : ∀ c, x ∉ Set.range (S.P d c)) :
    S.E.RegAt x (S.unitEdge d b) ∧ IsUnit (S.unitEdge d b x) := by
  have := S.neZero
  have cl (c : ZMod M) : IsClosed (Set.range (S.P d c)) := by
    have : IsClosedImmersion (S.P d c ≫ S.C.space.π) := by rw [S.P_π]; infer_instance
    have := IsClosedImmersion.of_comp (S.P d c) S.C.space.π
    exact (S.P d c).isClosedEmbedding.isClosed_range
  let U : S.E.Opens := ⟨_,(isClosed_iUnion_of_finite cl).isOpen_compl⟩
  refine unit_test S.flatπ (U := U) (fun p hp => ?_) x
    (fun e => (Set.mem_iUnion.mp e).elim fun c => hx c)
  obtain ⟨z,t,rfl⟩ := S.e_surj p
  have ht : t ∉ lat z := by
    intro e
    obtain ⟨n,en⟩ := (lat_iff S.hM).mp e
    apply hp
    refine Set.mem_iUnion.mpr ⟨n,(S.base z).support,?_⟩
    rw [← Scheme.pt.support_pt,S.P_base,(S.e_eq ..).mpr en]
  refine ⟨Scheme.RegAt.map _ _ (S.reg_hinge _ ?_), by rw [eval_unitEdge]; exact S.H_ne b ht⟩
  rw [← Scheme.pt.support_pt,S.move_e,Int.cast_natCast]
  exact S.aff_e.mpr (S.shift_off ht _)


/-- A regularized unit on the base, with interpolating function. -/
structure Regularize (b : ZMod M) where
  val : S.Y.X.Raw
  reg : S.Y.X.RegOn Set.univ val
  G : ℂ × ℂ → ℂ
  analytic (z : ℍ) : AnalyticAt ℂ G ((z:ℂ),0)
  G_base (z : ℍ) : G (z,0) = (S.base z).eval val
  ne_zero (z : ℍ) : G (z,0) ≠ 0
  eq {z : ℍ} {t : ℂ} (ht : t ∉ lat z) :
    S.H b (z,t) = (S.w z * t) ^ (eorder b) * G (z,t)

lemma Regularize.unit {S : CurvePackage M} {b} (R : S.Regularize b) (x : S.Y.X) :
    IsUnit (R.val x) := by
  refine (unit_test S.Y.π (U := ⊤) (r := R.val) (fun p _ => ⟨R.reg _ trivial,?_⟩) x trivial).2
  obtain ⟨z,rfl⟩ := S.surj_base p
  rw [← R.G_base]; exact R.ne_zero z

include d in
lemma regularize_other {b : ZMod M} (ne : b ≠ 0) (np : b ≠ 1) (nm : b ≠ -1) :
    Nonempty (S.Regularize b) := by
  have := S.neZero
  have bn (z : ℍ) : b.val * (z:ℂ) ∉ mlat M z := by
    simpa using (zmul_mlat S.hM z (b.val : ℤ)).not.mpr (by simp [ne])
  exact .intro {
    val := (S.P d b).rawMap S.hinge
    reg := by
      change S.Y.X.RegOn ↑(⊤ : S.Y.X.Opens) _
      refine reg_test S.Y.π fun p _ => Scheme.RegAt.map _ _ (S.reg_hinge _ ?_)
      obtain ⟨z,rfl⟩ := S.surj_base p
      have e : (S.P d b).pt (S.base z) = S.e z (b.val*z) := (S.model d).P_u b z
      rw [← Scheme.pt.support_pt,e]
      exact S.aff_e.mpr (bn z)
    G := S.H b
    analytic z := S.H_analytic b (by simpa using bn z)
    G_base z := by
      have e : (S.P d b).pt (S.base z) = S.e z (b.val*z) := (S.model d).P_u b z
      rw [← Scheme.pt.eval_pt,e,S.hinge_eval,H,ofComplex_apply,zero_add]
    ne_zero z := by
      rw [H,ofComplex_apply,zero_add,sub_ne_zero,Ne,S.wx_iff (bn z) (mark_off S.hM z),not_or]
      constructor
      · simpa [sub_mul] using
          (zmul_mlat S.hM z ((b.val:ℤ)-1)).not.mpr (by simpa using sub_ne_zero.mpr np)
      · simpa [add_mul] using
          (zmul_mlat S.hM z ((b.val:ℤ)+1)).not.mpr (by simp [add_eq_zero_iff_eq_neg,nm])
    eq _ := by rw [eorder,ite_eq_right ne, ite_eq_right (not_or.mpr ⟨np,nm⟩),zpow_zero, one_mul]
  }

lemma regularize_zero : Nonempty (S.Regularize 0) := by
  have := S.neZero
  let τ (p : ℂ × ℂ) : ℂ := times M (ofComplex p.1)
  let X₀ (q t : ℂ) := (stdPair (ofComplex q)).weierstrassPExcept 0 t
  exact .intro {
    val := 1
    reg := one_mem (S.Y.X.regOnSubring _)
    G p := 1 + p.2^2 * (X₀ (τ p) p.2 -
      S.w (ofComplex p.1)^2 * S.wx (ofComplex p.1) (ofComplex p.1))
    analytic z := by
      have hx : Joint X₀ (τ (z,0)) 0 := X0_joint _
      exact analyticAt_const.add ((analyticAt_snd.pow 2).mul
        ((Joint.comp (g := τ) (x := ((z:ℂ),0)) hx
          ((analytic_times (N := M) z).comp (x := ((z:ℂ),0)) (f := Prod.fst) analyticAt_fst) analyticAt_snd).sub
          ((((S.analytic_w z).pow 2).mul (S.analytic_a z)).comp
            (x := ((z:ℂ),0)) (f := Prod.fst) analyticAt_fst)))
    G_base z := by simp
    ne_zero z := by simp
    eq {z t} ht := by
      dsimp only [τ,X₀]
      have hn : t ∉ mlat M z := fun e => ht (mlat_le S.hM z e)
      rw [H,ofComplex_apply,ZMod.val_zero,Nat.cast_zero,zero_mul,add_zero,S.wx_eq hn,expand_X,
        eorder,ite_eq_left rfl,ofComplex_apply]
      have := S.w_ne z
      have := ne_of_off ht
      norm_num
      field_simp; ring
  }

lemma regularize_one : Nonempty (S.Regularize 1) := by
  have := S.neZero
  have := level_nontrivial S.hM
  let τ (p : ℂ × ℂ) : ℂ := times M (ofComplex p.1)
  let G (p : ℂ × ℂ) :=
    theta (τ p) (p.1 + (p.2 + p.1)) / (theta (τ p) p.1 * theta (τ p) (p.2+p.1)) *
    (thetaUnit (τ p) p.2 / (theta (τ p) (-p.1) * theta (τ p) (p.2+p.1))) /
    S.w (ofComplex p.1)^3
  have ana (z : ℍ) : AnalyticAt ℂ G ((z:ℂ),0) := by
    let p : ℂ × ℂ := (z,0)
    have ha : AnalyticAt ℂ τ p :=
      (analytic_times (N := M) z).comp (x := p) (f := Prod.fst) analyticAt_fst
    have ht {f : ℂ × ℂ → ℂ} (h : AnalyticAt ℂ f p) :
        AnalyticAt ℂ (fun q => theta (τ q) (f q)) p := Joint.comp (joint_theta _ _) ha h
    have s : AnalyticAt ℂ (fun q => q.2+q.1) p := analyticAt_snd.add analyticAt_fst
    have n : theta (τ p) p.1 ≠ 0 := by simpa [τ,p] using theta_ne (mark_off S.hM z)
    have n' : theta (τ p) (p.2+p.1) ≠ 0 := by simpa [p] using n
    have n'' : theta (τ p) (-p.1) ≠ 0 := by simpa [τ,p,theta_neg] using n
    have w := (S.analytic_w z).comp (x := p) (f := Prod.fst) analyticAt_fst
    exact (((ht (analyticAt_fst.add s)).div ((ht analyticAt_fst).mul (ht s))
      (mul_ne_zero n n')).mul
        ((Joint.comp (joint_thetaUnit _) ha analyticAt_snd).div
          ((ht analyticAt_fst.neg).mul (ht s)) (mul_ne_zero n'' n'))).div (w.pow 3)
          (pow_ne_zero _ (S.w_ne _))
  have eq (z : ℍ) (t : ℂ) (ht : t+z ∉ mlat M z) :
      S.wx z (t+z) - S.wx z z = (S.w z * t) * G (z,t) := by
    simp only [G,τ,ofComplex_apply]
    rw [S.wx_eq ht,S.wx_eq (mark_off S.hM z), ← sub_div, ← Kron.prod_neg (mark_off S.hM z) ht,
      kron,kron,show -(z:ℂ)+(t+z)=t by ring, theta_factor (times M z) t]
    conv_rhs =>
      rw [show S.w z ^ 3 = S.w z * S.w z ^ 2 by ring, mul_assoc,
        ← mul_div_assoc t, ← mul_div_assoc, mul_div_mul_left _ _ (S.w_ne z)]
    ring

  have v (z : ℍ) : G (z,0) = S.wy z z := by
    have g : AnalyticAt ℂ (fun t => G (z,t)) 0 :=
      (ana z).comp (f := ((z:ℂ),·)) (x := 0) (analyticAt_const.prod analyticAt_id)
    have ht : (0:ℂ)+z ∉ mlat M z := by simpa using mark_off S.hM z
    have d := (((hasDerivAt_id' (0:ℂ)).const_mul (S.w z)).mul
      g.differentiableAt.hasDerivAt).unique
      ((((S.deriv_w ht).comp_add_const (0:ℂ) z).sub_const (S.wx z z)).congr_of_eventuallyEq (by
        filter_upwards [(continuousAt_id.add continuousAt_const).eventually (off_lat ht)] with t ht'
        exact (eq z t ht').symm))
    simpa using mul_left_cancel₀ (S.w_ne z)
      (show S.w z * G (z,0) = S.w z * S.wy z z by simpa using d)
  exact .intro {
    val := S.b
    reg := S.rb
    G := G
    analytic := ana
    G_base z := (v z).trans (S.eval_b z).symm
    ne_zero z := by rw [v]; exact S.wy_mark z
    eq {z t} ht := by
      have h := S.H_int 1 z t
      rw [Int.cast_one,Int.cast_one,one_mul] at h
      rw [h, eorder,ite_eq_right one_ne_zero,ite_eq_left (Or.inl rfl),zpow_one]
      exact eq z t (by simpa using S.shift_off ht 1)
  }

include d in
lemma regularize (b : ZMod M) : Nonempty (S.Regularize b) := by
  by_cases h : b = 0
  · exact h ▸ S.regularize_zero
  by_cases hp : b = 1
  · exact hp ▸ S.regularize_one
  by_cases hm : b = -1
  · subst b
    have := level_nontrivial S.hM
    obtain ⟨R⟩ := S.regularize_one
    exact .intro {
      val := -R.val
      reg := R.reg.neg
      G p := -R.G (p.1,-p.2)
      analytic z := by
        refine (AnalyticAt.comp (g := R.G) (f := fun p : ℂ × ℂ => (p.1,-p.2)) ?_
          (analyticAt_fst.prod analyticAt_snd.neg)).neg
        simpa using R.analytic z
      G_base z := by simp [R.G_base]
      ne_zero z := by simp [R.ne_zero z]
      eq {z t} ht := by
        have a := S.H_int (-1) z t
        have b := S.H_int 1 z (-t)
        push_cast at a b
        rw [R.eq (off_neg ht),eorder, ite_eq_right one_ne_zero,ite_eq_left (Or.inl rfl),zpow_one] at b
        rw [a,eorder,ite_eq_right h,ite_eq_left (Or.inr rfl),zpow_one,
          show t + -1*z = -(-t+1*z) by ring, S.wx_neg, ← b]
        ring
    }
  · exact S.regularize_other d h hp hm

end CurvePackage

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
