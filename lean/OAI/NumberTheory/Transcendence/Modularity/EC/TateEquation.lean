module

public import OAI.NumberTheory.Transcendence.Modularity.EC.TateRing
public import OAI.NumberTheory.Transcendence.Modularity.EC.TateCurve
public import OAI.NumberTheory.Transcendence.Modularity.EC.Short
import OAI.NumberTheory.Transcendence.Modularity.EC.Torsion
import OAI.NumberTheory.Transcendence.Exponential.ME.Ramanujan

/-!
# Tate equation through the expansion ring

We do analytic continuation only in the upper half-plane; the
specialization arguments are algebraic. Here we use a ring of pairs
consisting of functions and their expansions (in D), so additive
identities can be checked on complex fibers and specialized via
the projections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC.TateCurve.Level

open LaurentSeries PowerSeries ArithmeticFunction WeierstrassCurve
open UpperHalfPlane ModularForm MixedTate.Elliptic MCurve

variable (n : ℕ) [NeZero n]

def R : Subalgebra ℚ ((ℍ → ℂ) × D n) where
  carrier := {p | HasExpansion n p.1 p.2.val}
  add_mem' ha hb := HasExpansion.add ha hb
  mul_mem' ha hb := HasExpansion.mul ha hb
  algebraMap_mem' a := by
    change HasExpansion n (fun _ => algebraMap ℚ ℂ a) (algebraMap ℚ _ a)
    rw [show (algebraMap ℚ Cf) = HahnSeries.C.comp (algebraMap ℚ ℂ) from Subsingleton.elim ..]
    exact .C _


def valAt (τ : ℍ) : R n →+* ℂ :=
  (Pi.evalRingHom _ τ).comp ((RingHom.fst _ _).comp (R n).val.toRingHom)

def series : R n →+* D n :=
  (RingHom.snd _ _).comp (R n).val.toRingHom

lemma ext_valAt {x y : R n} (h : ∀ τ, valAt n τ x = valAt n τ y) : x = y := by
  have he : x.val.1 = y.val.1 := funext h
  exact Subtype.ext (Prod.ext he (Subtype.ext
    (HasExpansion.unique x.property (by rw [he]; exact y.property))))

lemma isUnit_pair (x : R n) (h : ∀ τ, IsUnit (valAt n τ x)) (u : IsUnit (series n x)) :
    IsUnit x := by
  let d := u.unit⁻¹.val
  have eq : d.val = x.val.2.val⁻¹ :=
    eq_inv_of_mul_eq_one_right (congrArg Subtype.val (Units.mul_inv u.unit))
  let y : R n := ⟨(x.val.1⁻¹,d),show HasExpansion _ _ _ from
    eq.symm ▸ HasExpansion.inv x.property⟩
  refine .of_mul_eq_one y (ext_valAt n (fun τ => ?_))
  rw [map_mul,map_one]
  exact mul_inv_cancel₀ (h τ).ne_zero

/-! ### Coefficients -/

-- Also in QOver.sigma_div privately
private lemma sigma_dvd (j : ℕ) :
    (12:ℤ) ∣ 5 * sigma 3 j + 7 * sigma 5 j := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp
  rw [sigma_apply,sigma_apply]
  push_cast
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun _ _ =>
    (by decide : ∀ d : ZMod 12, 5*d^3+7*d^5=0) _

private lemma coeff_num (i) (m : ℕ) [m.AtLeastTwo] (x : ℤ⟦X⟧) :
    coeff i ((ofNat(m) : ℤ⟦X⟧) * x) = (ofNat(m) : ℤ) * coeff i x := by
  rw [← map_ofNat (C (R:=ℤ)) m,coeff_C_mul]

open Exponential.ME Exponential.ME.Modular in
private lemma c4_coeff :
    PowerSeries.map (algebraMap ℤ ℂ) W.c₄ = qExpansion 1 E₄ := by
  ext j
  rw [coeff_map,qexp_E4,algebraMap_int_eq, Int.coe_castRingHom]
  congr 1
  rw [c4,map_sub,coeff_num,A,coeff_mk,coeff_one,eisCoeff]
  split
  · subst j; simp
  ring


open Exponential.ME Exponential.ME.Modular in
private lemma c6_coeff :
    PowerSeries.map (algebraMap ℤ ℂ) (-W.c₆) = qExpansion 1 E₆ := by
  ext j
  rw [coeff_map,qexp_E6,algebraMap_int_eq,Int.coe_castRingHom]
  congr 1
  rw [c6,map_neg,map_sub,map_add,map_neg,coeff_num,coeff_num,A,B,coeff_mk,coeff_mk,coeff_one,eisCoeff]
  split
  · subst j; simp
  linear_combination -72 * Int.mul_ediv_cancel' (sigma_dvd j)

private lemma has_raw {f : ℍ → ℂ} (x : Ps)
    (h : HasExpansion 1 f ((PowerSeries.map (algebraMap ℤ ℂ) x : PowerSeries ℂ) : ℂ⸨X⸩)) :
    HasExpansion n f (raw n x).val := by
  change HasExpansion n f (expand _ (mapHom _ (x : ℤ⸨X⸩)))
  rw [mapHom_coe]
  exact h.expand_one n

def wt4 : R n :=
  ⟨(E₄,raw n W.c₄), by exact has_raw n _ (by rw [c4_coeff]; exact has_level_one E₄)⟩

def wt6 : R n :=
  ⟨(E₆,raw n (-W.c₆)), by exact has_raw n _ (by rw [c6_coeff]; exact has_level_one E₆)⟩


def rat (a : ℚ) : R n := algebraMap ℚ _ a

lemma cast_rat {K : Type} [Field K] [CharZero K] (i : R n →+* K) (a : ℚ) :
    i (rat n a) = (a : K) :=
  DFunLike.congr_fun (show i.comp (algebraMap ℚ _) = Rat.castHom K from Subsingleton.elim ..) a

def coefA : R n := (1 - wt4 n) * rat n (1/48)
def coefB : R n := (-1 + 72 * coefA n + wt6 n) * rat n (1/864)

def pairW : WeierstrassCurve (R n) := ⟨1,0,0,coefA n,coefB n⟩

lemma seriesA : series n (coefA n) = raw n A := by
  apply Subtype.ext
  let f := (D n).val.toRingHom
  change f (series n (coefA n)) = f (raw n A)
  have h := cast_rat n (f.comp (series n)) (1/48)
  rw [RingHom.comp_apply] at h
  rw [coefA,map_mul,map_mul,h,map_sub,map_sub,map_one,map_one,
      show series n (wt4 n) = raw n W.c₄ from rfl,c4]
  simp only [map_sub,map_one,map_mul,map_ofNat]
  push_cast
  ring

lemma seriesB : series n (coefB n) = raw n B := by
  apply Subtype.ext
  let f := (D n).val.toRingHom
  change f (series n (coefB n)) = f (raw n B)
  have h := cast_rat n (f.comp (series n)) (1/864)
  rw [RingHom.comp_apply] at h
  rw [coefB,map_mul,map_mul,h,map_add,map_add (series n),map_mul,seriesA,
      show series n (wt6 n) = raw n (-W.c₆) from rfl,c6]
  simp only [map_sub,map_one,map_mul,map_ofNat,map_add,map_neg]
  push_cast
  ring

lemma seriesW : (pairW n).map (series n) = W.map (raw n) := by
  ext <;> simp [pairW,W,seriesA,seriesB]

def shift : VariableChange ℂ :=
  ⟨(Units.mk0 _ tatePeriod_ne_zero)⁻¹,-1/12,-1/2,1/24⟩

lemma valW (τ : ℍ) :
    shift • (pairW n).map (valAt n τ) = shortW τ := by
  have h4 : valAt n τ (wt4 n) = E₄ τ := rfl
  have h6 : valAt n τ (wt6 n) = E₆ τ := rfl
  ext1 <;>
    simp [variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆,shift,pairW,coefA,coefB,cast_rat,h4,h6,
      map_ofNat,shortW,std_g₂,std_g₃] <;> ring


instance : (pairW n).IsElliptic := by
  rw [isElliptic_iff]
  apply isUnit_pair
  · intro τ
    have : (shortW τ).IsElliptic := (Short τ).elliptic
    rw [← map_Δ, ← inv_smul_smul shift ((pairW n).map _),valW,← isElliptic_iff]
    infer_instance
  · rw [← map_Δ, seriesW, ← isElliptic_iff]
    exact elliptic _ (raw_unit n)

def pairCurve : EC (R n) := ⟨pairW n⟩

def cmp (τ : ℍ) : (Short τ).Iso ((pairCurve n).map (valAt n τ)) :=
  ⟨shift,coe_injective (valW n τ)⟩

def pointVal (τ : ℍ) : Row n →+ ((pairCurve n).map (valAt n τ)).Pt where
  toFun v := (cmp n τ).pt (unif τ (arg v τ))
  map_zero' := by simp [arg]
  map_add' v w := by
    rw [← map_add,← map_add]
    apply congrArg
    symm
    rw [unif_eq]
    have h := diff_arg (w := v+w) τ ((v 0).val + (w 0).val) ((v 1).val + (w 1).val)
    push_cast at h
    rw [arg,arg,← add_div,add_add_add_comm,← add_mul,h]
    simp


variable [Weighted] {v : Row n} (hv : v ≠ 0)

def term {k : ℕ} (hk : k = 2 ∨ k = 3) (hv : v ≠ 0) : R n :=
  ⟨(MCurve.torsion k v,entry n hk hv),(weak_torsion hk hv).has⟩

def vx : R n := term n (.inl rfl) hv - rat n (1/12)
def vy : R n := (term n (.inr rfl) hv - vx n hv) * rat n (1/2)

lemma coord (τ : ℍ) :
    (pointVal n τ v).IsAff ∧
    (pointVal n τ v).x = valAt n τ (vx n hv) ∧
    (pointVal n τ v).y = valAt n τ (vy n hv) := by
  have hn := arg_not_mem hv τ
  have ha := Pt.isAff_iff.mpr (mt unif_zero.mp hn)
  refine ⟨(cmp n τ).isAff ha, ((cmp n τ).x_pt ha).trans ?_, ((cmp n τ).y_pt ha).trans ?_⟩
  all_goals
    have eval {k} (hk : k = 2 ∨ k = 3) :
        valAt n τ (term n hk hv) = MCurve.torsion k v τ := rfl
    simp [vy,vx,eval,cast_rat,MCurve.torsion,MCurve.coord,weierX,weierY,cmp,shift,unif_aff hn]
  all_goals ring

lemma eqn : (pairCurve n).toAffine.Equation (vx n hv) (vy n hv) := by
  rw [Affine.equation_iff]
  apply ext_valAt
  intro τ
  obtain ⟨ha,hx,hy⟩ := coord n hv τ
  simp only [map_add,map_pow,map_mul,← hx,← hy]
  exact (Affine.equation_iff ..).mp ha.eqn

open Classical in
def point (v : Row n) : (pairCurve n).Pt :=
  if hv : v ≠ 0 then (pairCurve n).aff _ _ (eqn n hv) else 0

lemma affine : (point n v).IsAff ∧ (point n v).x = vx n hv ∧ (point n v).y = vy n hv := by
  simp [point,hv]

lemma val_point (v : Row n) (τ : ℍ) : (point n v).map (valAt n τ) = pointVal n τ v := by
  by_cases hv : v = 0
  · simp [hv,point]
  obtain ⟨ha,hx,hy⟩ := affine n hv
  obtain ⟨hb,hx',hy'⟩ := coord n hv τ
  exact (ha.map _).ext hb (by rw [ha.x_map,hx,hx']) (by rw [ha.y_map,hy,hy'])

section
open CategoryTheory Limits AlgebraicGeometry


omit [Weighted] in
private lemma ext_values {X : Scheme} [X.IsSeparated] (f g : Sp (R n) ⟶ X)
    (he : ∀ τ, Sp.map (valAt n τ) ≫ f = Sp.map (valAt n τ) ≫ g) : f = g := by
  -- appTop criterion (as in LocalYoneda.dense_specMap).
  have hi : Function.Injective (equalizer.ι f g).appTop := by
    intro x y e
    apply Sp.global.symm.injective
    apply ext_valAt
    intro τ
    have eval (z) : valAt n τ (Sp.global.symm z) =
        Sp.global.symm ((Sp.map (valAt n τ)).appTop z) :=
      ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (valAt n τ))).symm z
    rw [eval,eval,← equalizer.lift_ι _ (he τ),Scheme.Hom.comp_appTop,CommRingCat.comp_apply,
      CommRingCat.comp_apply,e]
  have : IsSchemeTheoreticallyDominant (equalizer.ι f g) := by
    refine ⟨Scheme.IdealSheafData.ext_of_isAffine ?_⟩
    rw [Scheme.Hom.ker_apply]
    exact (RingHom.injective_iff_ker_eq_bot _).mp hi
  exact ext_of_dense (terminal.from _) (by simp) _ (equalizer.condition f g)


lemma point_add (v w : Row n) : point n (v+w) = point n v + point n w := by
  apply Pt.ext
  apply Scheme.pt.ext
  have : Plane.IsSeparated := ⟨inferInstance⟩
  apply ext_values
  intro τ
  have e : (point n (v+w)).map (valAt n τ) =
      (point n v + point n w).map (valAt n τ) := by
    rw [val_point,Pt.map_add,val_point,val_point,map_add]
  exact congrArg (fun p => p.val.hom) e

end


/-! ### Specialization -/

variable {K : Type} [Field K] [CharZero K] (i : Ps →+* K) (hi : IsUnit (i X))
    (j : D n →+* K) (hj : j.comp (raw n) = i)

omit [Weighted] [CharZero K] in
lemma match_curve (hj : j.comp (raw n) = i) :
    (pairCurve n).map (j.comp (series n)) = curve i hi := by
  apply coe_injective
  change ((pairW n).map (series n)).map j = W.map i
  rw [seriesW,← hj]
  rfl

def level (hj : j.comp (raw n) = i) : Row n →+ (curve i hi).Pt where
  toFun v := (point n v).mapTo _ (match_curve n i hi j hj)
  map_zero' := by simp [point,Pt.mapTo_zero]
  map_add' v w := by rw [point_add,Pt.mapTo_add]

omit [CharZero K] in
lemma level_aff :
    (level n i hi j hj v).IsAff ∧
    (level n i hi j hj v).x = (j.comp (series n)) (vx n hv) ∧
    (level n i hi j hj v).y = (j.comp (series n)) (vy n hv) := by
  obtain ⟨ha,hx,hy⟩ := affine n hv
  rw [← hx,← hy]
  exact ⟨ha.map (j.comp (series n)),ha.x_map _,ha.y_map _⟩


omit [CharZero K] in
lemma level_injective : Function.Injective (level n i hi j hj) := by
  rw [injective_iff_map_eq_zero]
  intro v he
  exact Decidable.byContradiction fun hv =>
    Pt.isAff_iff.mp (level_aff n hv i hi j hj).1 he

lemma conjugate (g : K →+* K) (hg : g.comp i = i) (a c : ℕ)
    (hz : g (j (Z n)) = j (Z n) ^ a)
    (hs : g (j (S n)) = j (Z n) ^ c * j (S n))
    (v : Row n) :
    (level n i hi j hj v).mapTo g (map_curve_eq i hi g hg) =
      level n i hi j hj (index n a c v) := by
  by_cases hv : v = 0
  · subst v
    rw [show index n a c 0 = 0 by apply row_ext <;> simp [index],
      _root_.map_zero,Pt.mapTo_zero]
  obtain ⟨hw,e⟩ := conjugate_entry n a c j g (by rw [RingHom.comp_assoc,hj,hg]) hz hs hv
  let ψ := j.comp (series n)
  have et {k} (hk : k = 2 ∨ k = 3) :
      g (ψ (term n hk hv)) = ψ (term n hk hw) := e hk
  have er (r) : g (ψ (rat n r)) = ψ (rat n r) := by
    rw [cast_rat,map_ratCast]
  have ex : g (ψ (vx n hv)) = ψ (vx n hw) := by
    simp only [vx,map_sub,et,er]
  have ey : g (ψ (vy n hv)) = ψ (vy n hw) := by
    simp only [vy,map_mul,map_sub,et,er,ex]
  obtain ⟨ha,hx,hy⟩ := level_aff n hv i hi j hj
  obtain ⟨hb,hx',hy'⟩ := level_aff n hw i hi j hj
  apply Pt.IsAff.ext _ hb
  · rw [hx']
    exact (ha.x_map g).trans ((congrArg g hx).trans ex)
  · rw [hy']
    exact (ha.y_map g).trans ((congrArg g hy).trans ey)
  exact ha.map g

end OAI.NumberTheory.Transcendence.Modularity.EC.TateCurve.Level

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open MixedTate.Elliptic MCurve TateCurve Level


theorem TateCurveTheory.assemblyStep [Weighted] : TateCurveTheory where
  basis {K} _ _ _ i hi n _ {ζ r} hz hr := by
    obtain ⟨j,hj,rfl,rfl⟩ := specialize n i hi hz hr
    let f : Row n →+ (curve i hi).torsion n :=
      (level n i hi j hj).codRestrict _ (fun v =>
        (TateModule.mem_torsion ..).mpr (by
          rw [← map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self,zero_smul,map_zero]))
    have hin : Function.Injective f :=
      fun _ _ e => level_injective n i hi j hj (congrArg Subtype.val e)
    have h : Function.Bijective f :=
      (Nat.bijective_iff_injective_and_card f).mpr
        ⟨hin,by rw [card_torsion _ (NeZero.ne _)]
                simp [Row]⟩
    let e := LinearEquiv.ofBijective (f.toZModLinearMap n) h
    refine ⟨((Pi.basisFun _ _).map e).reindex (Equiv.swap 0 1), ?_⟩
    intro g hg a c hz hs
    simp only [Module.Basis.reindex_apply,Module.Basis.map_apply,Pi.basisFun_apply,
      Equiv.symm_swap,Equiv.swap_apply_left,Equiv.swap_apply_right]
    have val (v) : (e v).val = level n i hi j hj v := rfl
    simp only [val,conjugate n i hi j hj g hg a c hz hs,← map_nsmul,← map_add]
    constructor <;> congr 1
    all_goals apply row_ext <;> simp [index]

end OAI.NumberTheory.Transcendence.Modularity.EC
