module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurvePackage
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Group
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KugaOps
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Scale
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveTimes

/-!
# The elliptic family on the modular curve

Given the package on Y (base curve and regular functions required),
construct the cubic family as well as the marking and operations.
Assemble `KSModels`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry UpperHalfPlane MatrixGroups CongruenceSubgroup
open Filter Topology OAI.NumberTheory.Transcendence.Analytic PeriodPair
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {M : ℕ}

local notation "ω" => tatePeriod

section Conjugation

lemma lat_J (z : ℍ) (v : ℂ) : conj v ∈ lat (J • z) ↔ v ∈ lat z := by
  rw [mem_lat, mem_lat]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨-a,b, by simpa [coe_J_smul] using congrArg conj h⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨-a,b,by simp [coe_J_smul]⟩

def latConj (z : ℍ) : lat z ≃ lat (J • z) :=
  (Equiv.subtypeEquiv (starRingAut (R := ℂ)).toEquiv (fun v => (lat_J z v).symm))


lemma latConj_apply (z : ℍ) (v) : (latConj z v : ℂ) = conj (v : ℂ) := rfl

lemma X_J (z : ℍ) (v : ℂ) : ℘[stdPair (J • z)] (conj v) = conj (℘[stdPair z] v) := by
  rw [weierstrassP, ← (latConj z).tsum_eq, weierstrassP, Complex.conj_tsum]
  simp [latConj_apply]

lemma Y_J (z : ℍ) (v : ℂ) : ℘'[stdPair (J • z)] (conj v) = conj (℘'[stdPair z] v) := by
  rw [derivWeierstrassP, ← (latConj z).tsum_eq, derivWeierstrassP, map_neg, Complex.conj_tsum]
  simp [latConj_apply,map_ofNat]

lemma weierX_J (z : ℍ) (v : ℂ) :
    weierX (J • z) (-conj v) = conj (weierX z v) := by
  simp [weierX,weierstrassP_neg,X_J]

lemma weierY_J (z : ℍ) (v : ℂ) :
    weierY (J • z) (-conj v) = conj (weierY z v) := by
  simp [weierY,derivWeierstrassP_neg,Y_J]
  rw [show (-ω)^3 = -(ω^3) by ring,div_neg,neg_div]

end Conjugation

/-- Lattice of the family. -/
abbrev mlat (M : ℕ) (z : ℍ) := lat (times M z)

section Lattice

variable (hM : 5 ≤ M)
include hM

lemma mem_mlat {z : ℍ} {v : ℂ} :
    v ∈ mlat M z ↔ ∃ a b : ℤ, a*(M*(z:ℂ)) + b = v := by
  rw [mem_lat,coe_times (by omega)]

lemma zmul_mlat (z : ℍ) (k : ℤ) : (k : ℂ) * z ∈ mlat M z ↔ (k : ZMod M) = 0 := by
  rw [mem_mlat hM,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨a,b,e⟩
    refine ⟨a, (indep_int z (b := 0) (d := b) ?_).1⟩
    push_cast
    rw [add_zero,←e]
    ring
  · rintro ⟨a,rfl⟩
    exact ⟨a,0,by push_cast; ring⟩

lemma nmul_off_mlat (z : ℍ) (k : ℕ) (h : 0 < k) (h' : k < M) :
    k * (z : ℂ) ∉ mlat M z := by
  simpa using
    (zmul_mlat hM z (k:ℤ)).not.mpr (by simpa [ZMod.natCast_eq_zero_iff] using Nat.not_dvd_of_pos_of_lt h h')

lemma mark_off (z : ℍ) : (z : ℂ) ∉ mlat M z := by
  simpa using nmul_off_mlat hM z 1 (by omega) (by omega)

lemma twice_off (z : ℍ) : 2 * (z : ℂ) ∉ mlat M z := by
  simpa using nmul_off_mlat hM z 2 (by omega) (by omega)

lemma mark_y (z : ℍ) : weierY (times M z) z ≠ 0 :=
  div_ne_zero ((Y_zero _ _).not.mpr (twice_off hM z)) (pow_ne_zero _ tatePeriod_ne_zero)

lemma mark_x (z : ℍ) :
    weierX (times M z) (2*z) ≠ weierX (times M z) z := by
  rw [weierX,weierX,Ne,div_left_inj' (pow_ne_zero _ tatePeriod_ne_zero),
    X_eq_iff (twice_off hM z) (mark_off hM z),not_or]
  rw [show 2*(z:ℂ)-z=z by ring, show 2*(z:ℂ)+z=3*z by ring]
  exact ⟨mark_off hM z,by simpa using nmul_off_mlat hM z 3 (by omega) (by omega)⟩

end Lattice

namespace CurvePackage

variable (S : CurvePackage M)

/-- Cubic family. -/
def C : Cubic S.Y.X where
  p := S.p
  q := S.q
  rp := S.reg_p
  rq := S.reg_q
  disc := S.disc
  six x := by
    simpa [map_ofNat] using
      (show IsUnit (6:ℚ) by norm_num).map (S.Y.π.pt (S.Y.X.ptOs x)).toRingHom

abbrev base (z : ℍ) := (S.u z).val

lemma surj_base : Function.Surjective S.base := by
  intro y
  obtain ⟨z,hz⟩ := S.surj_u ⟨y,(Sp.pt_toRingHom _).symm.trans (congrArg Sp.pt (Subsingleton.elim _ _))⟩
  exact ⟨z,congrArg Subtype.val hz⟩

def w (z : ℍ) : ℂ := ω * S.s z

lemma w_ne (z) : S.w z ≠ 0 := mul_ne_zero tatePeriod_ne_zero (S.ne_s z)

lemma analytic_w (z : ℍ) : AnalyticAt ℂ (S.w ∘ ofComplex) (z : ℂ) :=
  analyticAt_const.mul (S.analytic_s z)

lemma weave_eq (z : ℍ) :
    weave (times M z) (S.w z) = ((S.u z).val.eval S.p, (S.u z).val.eval S.q) := by
  rw [S.eval_p,S.eval_q,weave_apply,w,std_g₂,std_g₃]
  have := S.ne_s z
  congr 1 <;> field_simp

lemma pattern (z) : S.C.Pattern (S.base z) (times M z) (S.w z) :=
  S.C.pattern_iff.mpr ⟨S.w_ne z,S.weave_eq z⟩

def e (z : ℍ) (v : ℂ) := S.C.e (S.base z) (S.w z * v)

variable {z : ℍ} {t : ℂ}

@[simp] lemma e_base (z : ℍ) (t) : S.C.space.π.pt (S.e z t) = S.base z := S.C.π_e _ _

lemma e_inf (ht : t ∈ mlat M z) : S.e z t = S.C.inf.pt (S.base z) :=
  S.C.e_inf (((S.pattern z).mem t).mpr ht)

lemma e_eq (z : ℍ) (t t') : S.e z t = S.e z t' ↔ t - t' ∈ mlat M z := by
  rw [e,e,S.C.e_eq,← mul_sub]
  exact (S.pattern z).mem _

lemma aff_e : (S.e z t).support ∈ S.C.aff ↔ t ∉ mlat M z :=
  S.C.aff_e.trans ((S.pattern z).mem t).not

lemma e_rep (ht : t ∉ mlat M z) :
    PSpace.Rep (S.C.emb.pt (S.e z t))
      ![weierX (times M z) t / S.s z^2, weierY (times M z) t / S.s z^3, 1] := by
  rw [weierX, weierY, div_div, div_div, ← mul_pow, ← mul_pow]
  exact S.C.rep_scaled (S.pattern z) ht

lemma e_x (ht : t ∉ mlat M z) : (S.e z t).eval S.C.x = weierX (times M z) t / S.s z^2 :=
  (S.C.aff_local_iff.mp (S.e_rep ht)).2.1

lemma e_y (ht : t ∉ mlat M z) : (S.e z t).eval S.C.y = weierY (times M z) t / S.s z^3 :=
  (S.C.aff_local_iff.mp (S.e_rep ht)).2.2

lemma Γ1 {γ : SL(2, ℤ)} (h : γ ∈ Gamma1 M) (z) (t) :
    S.e (γ • z) (t / denom γ z) = S.e z t := by
  have hb := congrArg Subtype.val ((S.u_eq_iff (z := z)).mpr ⟨γ,h,rfl⟩)
  unfold e w base
  rw [← hb, S.smul_s ⟨γ,h⟩ z]
  field_simp

lemma chart_total (z : ℍ) (t : ℂ) :
    ChartAt (fun p : ℂ × ℂ =>
      S.C.anE S.Y.π (s := Qc)
        (S.u (ofComplex p.1), S.w (ofComplex p.1) * p.2)) ((z : ℂ),t) := by
  let w' := S.w ∘ ofComplex
  have g (t : ℂ) : HolAt (w' ∘ Prod.fst) ((z : ℂ),t) :=
    RegAt.comp (f := Prod.fst) (x := ((z : ℂ),t))
      (holAt_of_analyticAt (S.analytic_w z)) regAt_fst
  have a : ChartAt (fun p : ℂ × ℂ => (p.1,w' p.1 * p.2)) ((z : ℂ),t) :=
    ChartAt.of_inverse (fun p => (p.1,p.2 / w' p.1))
      (regAt_fst.prodMk ((g t).mul regAt_snd))
      (regAt_fst.prodMk (regAt_snd.div (g _) (S.w_ne _)))
      (.of_forall fun p => Prod.ext rfl (mul_div_cancel_left₀ _ (S.w_ne _)))
      (.of_forall fun p => Prod.ext rfl (mul_div_cancel₀ _ (S.w_ne _)))
  have c (q) : ChartAt (S.C.anE S.Y.π (s := Qc)) q := by
    have := LocallyOfFiniteType.isLocallyNoetherian S.Y.π
    obtain ⟨h,_,hi,l,r⟩ := S.C.iso_anE S.Y.π q
    exact ChartAt.of_inverse _ h hi l r
  exact (c _).comp (ChartAt.comp (f := fun p : ℂ × ℂ => (p.1,w' p.1 * p.2))
    (x := ((z : ℂ),t)) ((S.chart_u z).prod ChartAt.id) a)

lemma mark_exists :
    ∃ P : S.Y.X ⟶ S.C.space.X,
      P ≫ S.C.space.π = 𝟙 _ ∧ ∀ z, P.pt (S.base z) = S.e z z := by
  obtain ⟨x,y,hx,hy,h⟩ := S.torsion
  have b (z : ℍ) :
      PSpace.Rep (S.C.emb.pt (S.e z z)) ![(S.base z).eval x,(S.base z).eval y,1] := by
    rw [base, (h z).1,(h z).2]
    exact S.e_rep (mark_off S.hM z)
  choose t ht using S.surj_base
  let g (a) := S.e (t a) (t a)
  have gp (a) : S.C.space.π.pt (g a) = a := (S.e_base _ _).trans (ht a)
  have gb (a) : PSpace.Rep (S.C.emb.pt (g a)) ![a.eval x,a.eval y,1] := by
    simpa only [ht] using b (t a)
  obtain ⟨P,hP,hg⟩ := S.C.interp S.Y.π Qc (𝟙 _) g (by simpa) hx hy
    (fun a => S.C.aff_local_iff.mp (gb a))
  exact ⟨P,hP,fun z => (hg _).trans (S.C.unique_point ((gp _).trans (S.e_base z z).symm) (gb _) (b z))⟩

variable (d : S.C.Law)

def exponential (z : ℍ) : ℂ →+ d.group.pt (S.base z) where
  toFun t := d.unif _ (S.w z * t)
  map_zero' := by simp
  map_add' := by intros; rw [mul_add,map_add]

lemma exponential_val (z t) : (S.exponential d z t).val = S.e z t := rfl

lemma ker : S.exponential d z t = 0 ↔ t ∈ mlat M z :=
  d.unif_ker.trans ((S.pattern z).mem t)

lemma exponential_surj (z) : Function.Surjective (S.exponential d z) := by
  intro p
  obtain ⟨t,rfl⟩ := d.unif_surj _ p
  refine ⟨t / S.w z, congrArg (d.unif _) (mul_div_cancel₀ _ (S.w_ne z))⟩

include d in
lemma marked (n : ℕ) :
    ∃ P : S.Y.X ⟶ S.C.space.X,
      P ≫ S.C.space.π = 𝟙 _ ∧ ∀ z, P.pt (S.base z) = S.e z (n*z) := by
  obtain ⟨P,hP,h⟩ := S.mark_exists
  let f : d.group.End := n
  refine ⟨P ≫ f.alg.hom, (Category.assoc ..).trans
    ((congrArg (P ≫ ·) f.alg.over).trans hP), fun z => ?_⟩
  rw [Scheme.pt.pt_comp,h]
  have e := AGp.alg_pt (n : d.group.End) (d.group.rawEquiv _ (S.exponential d z z))
  rw [Equiv.symm_apply_apply, AGp.natCast_pt, AddMonoidHom.smul_apply,
    AddMonoidHom.id_apply, ← map_nsmul, nsmul_eq_mul] at e
  exact congrArg Subtype.val e

include S in
lemma neZero : NeZero M := ⟨by have := S.hM; omega⟩

include S in
lemma latJ (z : ℍ) (t : ℂ) : -conj t ∈ mlat M (J • z) ↔ t ∈ mlat M z := by
  have := S.neZero
  rw [neg_mem_iff,mlat,times_J,lat_J]

section Reality
include d

lemma e_mark_J (n : ℕ) (z : ℍ) :
    (S.e z (n*z)).map conj = S.e (J • z) (-conj (n*(z:ℂ))) := by
  obtain ⟨P,_,h⟩ := S.marked d n
  rw [← h, ← Scheme.pt.pt_map, (show (S.base z).map conj = S.base (J • z) from S.u_conj z),h]
  simp [coe_J_smul]

lemma s_J (z : ℍ) : S.s (J • z) = conj (S.s z) := by
  have := S.neZero
  have e1 := S.e_mark_J d 1 z
  have e2 := S.e_mark_J d 2 z
  rw [Nat.cast_one, one_mul] at e1
  rw [Nat.cast_ofNat] at e2
  have e := congrArg (fun p => p.eval S.C.y) e1
  have e' := congrArg₂ (fun p q => p.eval S.C.x - q.eval S.C.x) e2 e1
  have a := mark_off S.hM z
  have b := twice_off S.hM z
  have dr {a b c : ℂ} (ha : a ≠ 0) : a/b = a/c ↔ b = c := by
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_right_inj' ha,inv_inj]
  rw [Scheme.pt.eval_map,S.e_y a,S.e_y ((S.latJ z _).not.mpr a),
    times_J,weierY_J,map_div₀,map_pow,dr ((map_ne_zero conj).mpr (mark_y S.hM z))] at e
  rw [Scheme.pt.eval_map,Scheme.pt.eval_map,S.e_x a,S.e_x b,
    S.e_x ((S.latJ z _).not.mpr a),S.e_x ((S.latJ z _).not.mpr b),
    times_J,weierX_J,weierX_J,← map_sub,← sub_div,← sub_div,← map_sub,map_div₀,map_pow,
    dr ((map_ne_zero conj).mpr (sub_ne_zero.mpr (mark_x S.hM z)))] at e'

  rw [pow_succ _ 2,pow_succ (S.s _) 2,e'] at e
  exact mul_left_cancel₀ (pow_ne_zero 2 (S.ne_s _)) e.symm

lemma e_J (z : ℍ) (t : ℂ) :
    (S.e z t).map conj = S.e (J • z) (-conj t) := by
  have := S.neZero
  have hb : (S.base z).map conj = S.base (J • z) := S.u_conj z
  by_cases ht : t ∈ mlat M z
  · rw [S.e_inf ht,S.e_inf ((S.latJ _ _).mpr ht),← Scheme.pt.pt_map,hb]
  apply S.C.unique_point _ _ (S.e_rep ((S.latJ _ _).not.mpr ht))
  · rw [Scheme.pt.pt_map,e_base,e_base,hb]
  · rw [Scheme.pt.pt_map,times_J,weierX_J,weierY_J,S.s_J d]
    convert (S.e_rep ht).map conj using 1
    funext i
    fin_cases i <;> simp

end Reality

lemma diamond_exists (γ : Gamma0 M) :
    ∃ f : S.C.space.X ⟶ S.C.space.X,
      f ≫ S.C.space.π = S.C.space.π ≫ (S.diamondY γ).hom ∧
        ∀ z t, f.pt (S.e z t) = S.e (γ.val • z) (t / denom γ.val z) := by
  have := S.neZero
  obtain ⟨r,hr,h⟩ := S.diamond_s γ
  let φ := (S.diamondY γ).hom
  have hb (z) : φ.pt (S.u z).val = S.base (γ.val • z) :=
    congrArg Subtype.val (S.diamond_u γ z)
  have sc (z) : LatticeScale (S.C.pair (S.u z).val)
      (S.C.pair (φ.pt (S.u z).val)) ((S.u z).val.eval r) := by
    rw [hb,h]
    convert (S.pattern z).inv.trans
      ((scale_times γ.property z).inv.trans (S.pattern _)) using 1
    have := S.ne_s z
    unfold w
    field_simp
  have hp : S.C.p = r^4 * φ.rawMap S.C.p := by
    apply Cubic.reg_ext S.Y.π Qc S.C.rp ((Cubic.reg_pow hr _).mul (S.C.rp.map φ))
    intro p
    obtain ⟨z,rfl⟩ := S.surj_u p
    rw [map_mul,map_pow,← Scheme.pt.eval_pt,← S.C.pair₂,← S.C.pair₂,(sc z).g₂]
    exact (mul_div_cancel₀ _ (pow_ne_zero _ (sc z).ne)).symm
  have hq : S.C.q = r^6 * φ.rawMap S.C.q := by
    apply Cubic.reg_ext S.Y.π Qc S.C.rq ((Cubic.reg_pow hr _).mul (S.C.rq.map φ))
    intro p
    obtain ⟨z,rfl⟩ := S.surj_u p
    rw [map_mul,map_pow,← Scheme.pt.eval_pt,← S.C.pair₃,← S.C.pair₃,(sc z).g₃]
    exact (mul_div_cancel₀ _ (pow_ne_zero _ (sc z).ne)).symm
  obtain ⟨f,fo,hf⟩ := S.C.exists_scale S.C φ hp hq hr
  refine ⟨f,fo,fun z t => ?_⟩
  unfold e
  rw [base,hf,hb,h]
  have := S.ne_s z
  congr 1
  unfold w
  field_simp

lemma beta (z : ℍ) :
    let a := (S.u z).val.eval S.p
    let b := (S.u z).val.eval S.q
    let d := fun r => deriv (fun t => (S.u (ofComplex t)).val.eval r) z
    (3 / (2 * M) : ℂ) * (2 * a * d S.q - 3 * b * d S.p) / (a ^ 3 - 27 * b ^ 2) =
      ω * S.s z ^ 2 := by
  have := S.neZero
  let F (t : ℂ) := ((times M (ofComplex t) : ℂ), S.w (ofComplex t))
  let w' := deriv (S.w ∘ ofComplex) z
  have hf : HasDerivAt F ((M:ℂ),w') z := by
    refine HasDerivAt.prodMk ?_ (S.analytic_w z).differentiableAt.hasDerivAt
    simp_rw [coe_times (NeZero.pos M)]
    simpa using ((hasDerivAt_id (z:ℂ)).congr_of_eventuallyEq
      (eventuallyEq_coe_comp_ofComplex z.im_pos)).const_mul (M:ℂ)
  have hd : HasDerivAt (fun t => ((S.u (ofComplex t)).val.eval S.p,(S.u (ofComplex t)).val.eval S.q))
      (weaveD (times M z) (S.w z) (M,w')) z := by
    simp_rw [← S.weave_eq]
    refine HasFDerivAt.comp_hasDerivAt (f := F) (l := fun x => weave x.1 x.2) (z:ℂ) ?_ hf
    simp only [F,ofComplex_apply]
    exact (weave_ana _ (S.w_ne _)).differentiableAt.hasFDerivAt

  have hp := hd.hasFDerivAt.fst.hasDerivAt.deriv
  have hq := hd.hasFDerivAt.snd.hasDerivAt.deriv
  simp at hp hq
  have hh := weaveD_beta (times M z) (S.w_ne z) (M,w')
  have hn := weave_disc_ne (times M z) (S.w_ne z)
  rw [S.weave_eq] at hh hn
  dsimp only [Elliptic.disc] at hh hn ⊢
  rw [hp,hq,hh,w]
  have hm : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  field_simp

/-- Family model. -/
def model : Model M where
  toCurveModel := S.toCurveModel
  E := d.group
  smooth_E := by
    have := LocallyOfFiniteType.isLocallyNoetherian S.Y.π
    exact inferInstanceAs (Smooth S.C.space.π)
  dim_E := by
    have := LocallyOfFiniteType.isLocallyNoetherian S.Y.π
    exact S.C.rdim
  projective_E := inferInstanceAs (IsProjective S.C.space.π)
  exp := S.exponential d
  surj_exp := S.exponential_surj d
  ker_exp := by intros; rw [S.ker,mem_mlat S.hM]; simp only [eq_comm]
  chart_total := S.chart_total
  exp_smul := S.Γ1
  exp_conj := S.e_J d
  P b := (S.marked d b.val).choose
  P_π b := (S.marked d b.val).choose_spec.1
  P_u b := (S.marked d b.val).choose_spec.2
  diamondE γ := (S.diamond_exists γ).choose
  diamond_π γ := (S.diamond_exists γ).choose_spec.1
  diamond_exp γ := (S.diamond_exists γ).choose_spec.2

lemma deriv_x (ht : t ∉ mlat M z) :
    HasDerivAt (fun v => (S.e z v).eval S.C.x) (S.w z * (S.e z t).eval S.C.y) t := by
  have hn := ((S.pattern z).mem t).not.mpr ht
  unfold e
  rw [S.C.y_e hn, mul_comm (S.w z) (℘'[_] _)]
  exact (S.C.deriv_x hn).comp (h := fun v => S.w z * v) t
    (by simpa using (hasDerivAt_id' t).const_mul (S.w z))

def ks [Weighted] : KSModel M where
  toModel := S.model d
  p := S.p
  q := S.q
  reg_p := S.reg_p
  reg_q := S.reg_q
  disc := S.disc
  s := S.s
  ne_s := S.ne_s
  analytic_s := S.analytic_s
  cusp := S.cusp
  qexp := S.qexp
  qexp_s := S.qexp_s
  beta := S.beta
  aff := S.C.aff
  aff_mem := S.aff_e.trans (S.ker d).not.symm
  x := S.C.x
  y := S.C.y
  reg_x := S.C.reg_x
  reg_y := S.C.reg_y
  cubic := S.C.cubic
  deriv_x _ _ h := S.deriv_x ((S.ker d).not.mp h)
  y_zero z t h := by
    refine Iff.trans ?_ (S.ker d).symm
    change (S.e z t).eval S.C.y = 0 ↔ _
    rw [S.e_y ((S.ker d).not.mp h), weierY]
    simp [S.ne_s z,Y_zero,mlat]
  point w x y h := by
    obtain ⟨a,hb,ha,hx,hy⟩ := S.C.exists_aff w x y h
    exact ⟨d.group.mkPt _ hb, ⟨ha,hx,hy⟩, fun b ⟨h',hx',hy'⟩ => AGp.pt.ext
      (S.C.aff_ext _ _ h' ha (b.property.trans hb.symm) (hx'.trans hx.symm) (hy'.trans hy.symm))⟩
  lambert := by
    obtain ⟨L,h⟩ := Weighted.lambert
    refine ⟨L, fun z t q u v hq hu hv un vn => ?_⟩
    have := S.neZero
    have qx : ex (times M z) = q := by
      rw [coe_times (NeZero.pos M),ex_nat,← hq, ← ex_q]
      simp
    have qn : ‖q‖ < 1 := qx ▸ ex_lt _
    obtain ⟨ht,hx,hy⟩ := h (times M z) t q u v qx hu hv
      (lambertDomain_ball qn un) (lambertDomain_ball qn vn)
    rw [← hx, ← hy]
    exact ⟨S.aff_e.mpr ht,S.e_x ht,S.e_y ht⟩

lemma hasLaw [ExtendContinuous] : Nonempty S.C.Law := S.C.hasLaw S.Y.π (algebraMap ℚ ℂ)

end CurvePackage

theorem KSModels.assemblyStep [ExtendContinuous] [CurvePackages] [Weighted] : KSModels := by
  refine ⟨fun M hM => ?_⟩
  obtain ⟨S⟩ := CurvePackages.exists_package M hM
  obtain ⟨d⟩ := S.hasLaw
  exact ⟨S.ks d⟩

theorem Models.assemblyStep [KSModels] : Models :=
  ⟨fun M hM => (KSModels.exists_ks M hM).map KSModel.toModel⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
