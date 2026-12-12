module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.LgPrincipal
import OAI.NumberTheory.Transcendence.Deep.Et.CupMore
import OAI.NumberTheory.Transcendence.Deep.Et.SchPairLES
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmFactor


noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Spec

open Nat (Primes)
open Arith Deep
open scoped CScalar

namespace VolumePf
open CategoryTheory AlgebraicGeometry Et

variable {X Y : Scheme.{0}}

/-! Projectors via clopen partition. -/

lemma cup_lc {R : Type} [CommRing R] (a b : LocallyConstant X R) :
    cupH (zero_add 0) (lcEquiv X R a) (lcEquiv X R b) = lcEquiv X R (a*b) := by
  -- As in `post_lcEquiv`, test points
  obtain ⟨w,h⟩ := (lcEquiv X R).surjective (cupH (zero_add 0) (lcEquiv X R a) (lcEquiv X R b))
  rw [← h]
  refine congrArg _ (LocallyConstant.ext fun x => ?_)
  obtain ⟨p,rfl⟩ := OverPoint.center_surjective x
  apply_fun (pullH R p.hom 0) at h
  rw [pullH_cupH, pullH_lcEquiv, pullH_lcEquiv, pullH_lcEquiv,
    show a.comap ⟨p.hom, p.hom.continuous⟩ = .const _ (a p.center) from
      LocallyConstant.ext fun t => congrArg a (p.hom_apply t),
    lcEquiv_const, constClass_cupH, ← lcEquiv_smul] at h
  exact DFunLike.congr_fun ((lcEquiv _ _).injective h) default

variable (p : Primes) {I : Type} [DecidableEq I] (a : LocallyConstant X I)

def indc (i : I) (R : Type) [CommRing R] : LocallyConstant X R :=
  a.map fun j => if j = i then 1 else 0

lemma indc_apply (i : I) (R : Type) [CommRing R] (x : X) :
    indc a i R x = if a x = i then 1 else 0 := rfl

lemma sum_indc [Fintype I] (R : Type) [CommRing R] :
    ∑ i, indc a i R = .const X 1 := by
  refine LocallyConstant.ext fun x => ?_
  rw [show (∑ i, indc a i R) x = ∑ i, indc a i R x from map_sum
    (show LocallyConstant X R →+ R from ⟨⟨fun f => f x, rfl⟩, fun _ _ => rfl⟩) _ _]
  simp [indc_apply]

def cut (i : I) : (tower X p 1).Hom (tower X p 1) where
  f n := (cupH (zero_add 1) (lcEquiv _ _ (indc a i _))).toAddMonoidHom
  comm {m n} h x := by
    let π := ZMod.castHom (pow_dvd_pow p.val h) (ZMod (p.val^m))
    change (post X π.toAddMonoidHom).H _ (cupH (zero_add 1) _ x) = cupH _ _ _
    rw [post_cupH, post_lcEquiv]
    rw [show (indc a i _).map π.toAddMonoidHom = indc a i _ from
      LocallyConstant.ext fun x => by
        change π (indc a i _ x) = _
        rw [indc_apply, indc_apply, apply_ite π, map_one, map_zero]]

lemma cut_def (i n x) :
    (cut p a i).f n x = cupH (zero_add 1) (lcEquiv X (ZMod (p.val^n)) (indc a i _)) x := rfl

lemma cut_disjoint {i j} (h : i ≠ j) :
    (cut p a i).comp (cut p a j) = 0 := by
  ext n x
  let := (tower X p 1).add n
  change (cut p a i).f n ((cut p a j).f n x) = 0
  rw [cut_def, cut_def, ← cupH_assoc (zero_add 0) _ (zero_add 1), cup_lc]
  have : indc a i (ZMod (p.val^n)) * indc a j _ = 0 := LocallyConstant.ext fun y => by
    change indc a i (ZMod (p.val^n)) y * indc a j (ZMod (p.val^n)) y = 0
    rw [indc_apply, indc_apply]
    split
    · rename_i e; rw [e, ite_eq_right h, mul_zero]
    · rw [zero_mul]
  rw [this, map_zero, map_zero, LinearMap.zero_apply]

lemma cut_sum [Fintype I] : ∑ i, cut p a i = .id _ := by
  ext n x
  let := (tower X p 1).add n
  have h : (∑ i, cut p a i).f n x = ∑ i, (cut p a i).f n x :=
    map_sum (show (tower X p 1).Hom (tower X p 1) →+ tower X p 1 n from
      ⟨⟨fun f => f.f n x, rfl⟩, fun _ _ => rfl⟩) _ _
  rw [h]
  change ∑ i, cupH (zero_add 1) (lcEquiv X (ZMod (p.val^n)) (indc a i _)) x = _
  rw [← LinearMap.sum_apply, ← map_sum, ← map_sum, sum_indc, lcEquiv_const, one_cupH]
  rfl

lemma cx_sum [Fintype I] (x) : ∑ i, (cut p a i).cx x = x := by
  rw [← LinearMap.sum_apply, ← ATower.Hom.sum_cx, cut_sum, ATower.Hom.id_cx, LinearMap.id_apply]

lemma cx_disjoint {i j} (h : i ≠ j) (x) :
    (cut p a i).cx ((cut p a j).cx x) = 0 := by
  rw [← LinearMap.comp_apply, ← ATower.Hom.comp_cx, cut_disjoint _ _ h]
  simp

lemma cx_idem [Fintype I] (i x) :
    (cut p a i).cx ((cut p a i).cx x) = (cut p a i).cx x :=
  (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun _ _ h => cx_disjoint p a h x)).symm.trans
    (cx_sum p a _)

variable [Group I] (b : LocallyConstant Y I)

lemma pull_cut (f : X ⟶ Y) (k : I) (h : ∀ x, b (f x) = k * a x) (i : I) :
    (pullTower p 1 f).comp (cut p b (k * i)) = (cut p a i).comp (pullTower p 1 f) := by
  ext n x
  change pullH (ZMod (p.val^n)) f 1 ((cut p b (k*i)).f n x) = (cut p a i).f n (pullH _ f 1 x)
  rw [cut_def, cut_def, pullH_cupH, pullH_lcEquiv]
  rw [show (indc b (k*i) (ZMod (p.val^n))).comap ⟨f,f.continuous⟩ = indc a i _ from
    LocallyConstant.ext fun y => by
      change indc b _ _ (f y) = _
      simp only [indc_apply, h, mul_right_inj]]

lemma pull_cx (f : X ⟶ Y) (k : I) (h : ∀ x, b (f x) = k * a x) (i : I) (x) :
    (pullTower p 1 f).cx ((cut p b (k*i)).cx x) = (cut p a i).cx ((pullTower p 1 f).cx x) := by
  rw [← LinearMap.comp_apply, ← ATower.Hom.comp_cx, pull_cut p a b f k h i, ATower.Hom.comp_cx,
    LinearMap.comp_apply]

variable [Fintype I] (χ : I →* ℂ)

/-- Multiply by χ of partition label. -/
def weight : (tower X p 1).CX →ₗ[ℂ] (tower X p 1).CX :=
  ∑ i, χ i • (cut p a i).cx

lemma weight_apply (x) :
    weight p a χ x = ∑ i, χ i • (cut p a i).cx x := by
  rw [weight, LinearMap.sum_apply]; rfl

lemma weight_cx (x i) :
    (cut p a i).cx (weight p a χ x) = χ i • (cut p a i).cx x := by
  rw [weight_apply, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [map_smul, cx_idem]
  · intro j _ h
    rw [map_smul, cx_disjoint _ _ h.symm, smul_zero]

lemma weight_injective : Function.Injective (weight p a χ) := by
  intro x y h
  rw [← cx_sum p a x, ← cx_sum p a y]
  refine Finset.sum_congr rfl fun i _ => smul_right_injective _ ((Group.isUnit i).map χ).ne_zero ?_
  beta_reduce
  rw [← weight_cx, ← weight_cx, h]

lemma weight_pull (f : X ⟶ Y) (k : I) (h : ∀ x, b (f x) = k * a x) (x) :
    (pullTower p 1 f).cx (weight p b χ x) =
      χ k • weight p a χ ((pullTower p 1 f).cx x) := by
  rw [weight_apply, weight_apply, map_sum, Finset.smul_sum, eq_comm]
  refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun i => ?_
  rw [map_smul, Equiv.coe_mulLeft, pull_cx p a b f k h, map_mul, mul_smul]

end VolumePf

namespace VolumePf
open _root_.OAI.NumberTheory.Transcendence.Modularity.LLC.Fiber Et

variable (p : Primes) {m n : Lvl}

def logVol {N : ℕ} [NeZero N] : Vol N qbar ≃ (ZMod N)ˣ :=
  (Equiv.ofBijective _ (Vol.bijective_smul
    (Classical.ofNonempty : Vol N qbar))).symm

lemma logVol_smul {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) (x : Vol N qbar) :
    logVol (a • x) = a * logVol x := by
  apply logVol.symm.injective
  rw [Equiv.symm_apply_apply]
  exact (mul_smul a (logVol x) Classical.ofNonempty).trans
    (congrArg _ (logVol.symm_apply_apply x)) |>.symm

def color {N : ℕ} [NeZero N] (hn : N ∣ n.val) :
    LocallyConstant (Fiber (X n) qbar) (ZMod N)ˣ :=
  ⟨fun x => logVol ((geoVol x).reduce hn), geoVol_locallyConstant.comp (fun y => logVol (Vol.reduce hn y))⟩

lemma color_move {N : ℕ} [NeZero N] (hm : N ∣ m.val) {g} (h : Dom m n g) (x) :
    color hm (xmap qbar (move h) x) = angle N g * color (dvd_trans hm h.le) x := by
  change logVol ((geoVol (m := m) (k := qbar) _).reduce hm) = _
  rw [geoVol_move, Vol.reduce_smul, Vol.reduce_reduce, reduce_angle, logVol_smul]
  rfl

variable {N : ℕ} [NeZero N]

lemma map_vol (σ : GQ) (x : Vol N qbar) :
    x.map σ.toRingHom = modCyc N σ • x := by
  apply Vol.ext
  rw [Vol.val_map, Vol.val_smul]
  exact modCyc_spec _ x.pow_order

lemma color_gal (hm : N ∣ m.val) (σ : GQ) (x) :
    color hm (galQ _ σ x) = (modCyc N σ)⁻¹ * color hm x := by
  rw [eq_inv_mul_iff_mul_eq]
  change _ * logVol ((geoVol (bmap _ σ.toRingHom x)).reduce hm) = _
  rw [← logVol_smul, ← map_vol, Vol.map_reduce, geoVol_bmap]
  rfl

abbrev adPull {g} (h : Dom m n g) :=
  (pullTower p 1 (xmap qbar (move h))).cx

lemma push_iH (h : m ≤ n) (x) :
    iH p n (adPull p (.one h) x) = iH p m x :=
  (ad_iH p (.one h) x).symm.trans (by rw [show (1,1) = (1 : GLAd × GQ) from rfl, map_one]; rfl)

variable (χ : (ZMod N)ˣ →* ℂ)

abbrev op (hm : N ∣ m.val) :=
  weight p (color hm) χ

lemma pull_op (hm : N ∣ m.val) {g} (h : Dom m n g) (x) :
    adPull p h (op p χ hm x) =
      χ (angle N g) • op p χ (dvd_trans hm h.le) (adPull p h x) :=
  weight_pull _ _ _ _ _ _ (color_move hm h) x

lemma gal_op (hm : N ∣ m.val) (σ : GQ) (x) :
    galOneC p (X m) σ (op p χ hm x) =
      χ ((modCyc N σ)⁻¹) • op p χ hm (galOneC p (X m) σ x) := by
  rw [galOneC_apply, galOneC_apply, map_smul]
  unfold op
  rw [weight_pull p _ _ χ _ _ (color_gal hm σ), smul_comm]

def patch (m : Lvl) (hm : N ∣ m.val) : Submodule ℂ (H p × H p) :=
  ((iH p m).prod (iH p m ∘ₗ op p χ hm)).range

lemma patch_conn (hm : N ∣ m.val) (hn : N ∣ n.val) (h : m ≤ n) :
    patch p χ m hm ≤ patch p χ n hn := by
  rintro _ ⟨x,rfl⟩
  refine ⟨adPull p (.one h) x, Prod.ext (push_iH p h x) ?_⟩
  change iH p n (op p χ hn _) = iH p m (op p χ hm _)
  rw [← push_iH p h, pull_op, map_one, map_one, one_smul]

def graph : Submodule ℂ (H p × H p) :=
  ⨆ i : {m : Lvl // N ∣ m.val}, patch p χ i.1 i.2

lemma mem_graph (x y) :
    (x,y) ∈ graph p χ ↔
    ∃ m : Lvl, ∃ hm : N ∣ m.val, ∃ z, iH p m z = x ∧ iH p m (op p χ hm z) = y := by
  have : Nonempty {m : Lvl // N ∣ m.val} :=
    ⟨⟨Lvl.twenty.mul N (NeZero.pos _), dvd_mul_left ..⟩⟩
  rw [graph, Submodule.mem_iSup_of_directed]
  · rw [Subtype.exists]
    exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => Prod.ext_iff
  · intro m n
    have hm : m.val ≤ m.val ⊔ n.val := le_sup_left
    exact ⟨⟨_,dvd_trans m.property hm⟩,patch_conn _ _ _ _ hm,patch_conn _ _ _ _ le_sup_right⟩

lemma exists_depth (N : ℕ) [NeZero N] (x : H p) :
    ∃ m : Lvl, N ∣ m.val ∧ ∃ z, iH p m z = x := by
  obtain ⟨m,z,rfl⟩ := exists_iH p x
  exact ⟨m.mul N (NeZero.pos _), dvd_mul_left .., _, push_iH p (m.le_mul ..) z⟩

lemma of_pair (m : Lvl) (hm : N ∣ m.val) (z) :
    (iH p m z,iH p m (op p χ hm z)) ∈ graph p χ :=
  (mem_graph ..).mpr ⟨m,hm,z,rfl,rfl⟩

variable [HLevel]

lemma ker_pair {x y} (h : (x,y) ∈ graph p χ) : x = 0 ↔ y = 0 := by
  obtain ⟨m,hm,z,rfl,rfl⟩ := (mem_graph ..).mp h
  rw [map_eq_zero_iff _ (iH_injective ..), map_eq_zero_iff _ (iH_injective ..),
    map_eq_zero_iff _ (weight_injective ..)]

lemma unique_pair {x y z} (h : (x,y) ∈ graph p χ) (h' : (x,z) ∈ graph p χ) : y = z :=
  sub_eq_zero.mp ((ker_pair p χ (x := x-x) (y := y-z) ((graph p χ).sub_mem h h')).mp (sub_self x))

lemma operator_exists :
    ∃ L : H p →ₗ[ℂ] H p, Function.Injective L ∧
    (∀ g x, (H p).ρ (g,1) (L x) = χ (angle N g) • L ((H p).ρ (g,1) x)) ∧
    (∀ σ x, (H p).ρ (1,σ) (L x) = χ ((modCyc N σ)⁻¹) • L ((H p).ρ (1,σ) x)) := by
  have he (x) : ∃ y, (x,y) ∈ graph p χ := by
    obtain ⟨m,hm,z,rfl⟩ := exists_depth p N x
    exact ⟨_,of_pair p χ m hm z⟩
  choose l hl using he
  let L : H p →ₗ[ℂ] H p := {
    toFun := l
    map_add' x y := unique_pair p χ (hl _) ((graph p χ).add_mem (hl x) (hl y))
    map_smul' c x := unique_pair p χ (hl _) ((graph p χ).smul_mem c (hl x)) }
  have hL (m : Lvl) (hm : N ∣ m.val) (z) : L (iH p m z) = iH p m (op p χ hm z) :=
    unique_pair p χ (hl _) (of_pair _ _ _ _ _)
  refine ⟨L,(injective_iff_map_eq_zero L).mpr fun x => (ker_pair p χ (hl x)).mpr, ?_, ?_⟩
  · intro g x
    obtain ⟨m,hm,z,rfl⟩ := exists_depth p N x
    obtain ⟨n,h⟩ := (eventually_dom m g).exists
    rw [hL m hm, ad_iH p h, ad_iH p h, hL n (dvd_trans hm h.le), ← map_smul]
    exact congrArg _ (pull_op p χ hm h z)
  · intro σ x
    obtain ⟨m,hm,z,rfl⟩ := exists_depth p N x
    rw [hL m hm, gal_iH, gal_iH, hL m hm, gal_op, map_smul]

end VolumePf

namespace Twist

abbrev modUnits (N : ℕ) [NeZero N] :=
  Units.map (ZHat.mod N).toMonoidHom

variable (ψ : SmChar ZHatˣ)

lemma factor : ∃ N : ℕ+, ∃ χ : (ZMod N)ˣ →* ℂ, ∀ x, χ (modUnits N x) = ψ x := by
  have he := (Units.continuous_val (M := ZHat)).isClosedEmbedding Units.val_injective
  have h := (IsLocallyConstant.iff_eventually_eq _).mp ψ.lc 1
  rw [map_one, he.isInducing.nhds_eq_comap] at h
  obtain ⟨N,_,hN⟩ := ((ZHat.hasBasis_mod _).comap Units.val).mem_iff.mp h
  let ψ' := ψ.toMonoidHom.toHomUnits
  have hk : (modUnits N).ker ≤ ψ'.ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at *
    apply Units.ext
    exact hN (show ZHat.mod N x.val = ZHat.mod N 1 from
      (congrArg Units.val hx).trans (map_one _).symm)
  refine ⟨N, (Units.coeHom ℂ).comp ((modUnits N).liftOfSurjective (GLAd.surjective_units_mod N)
    ⟨ψ', hk⟩), fun x => ?_⟩
  rw [MonoidHom.comp_apply, MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply]
  rfl

def twistAd : SmChar GLAd :=
  SmChar.pull (Ifd.unit.comp GLAd.det) (Ifd.continuous_unit.comp GLAd.continuous_det) ψ

lemma operator (p : Primes) [HLevel] :
    ∃ L : H p →ₗ[ℂ] H p, Function.Injective L ∧
    (∀ g x, (H p).ρ (g,1) (L x) = twistAd ψ g • L ((H p).ρ (g,1) x)) ∧
    (∀ σ x, (H p).ρ (1,σ) (L x) = ψ ((cycHat σ)⁻¹) • L ((H p).ρ (1,σ) x)) := by
  obtain ⟨N,χ,hχ⟩ := factor ψ
  obtain ⟨L,hi,ha,hg⟩ := VolumePf.operator_exists p χ
  refine ⟨L,hi,fun g x => ?_,fun σ x => ?_⟩
  · rw [ha, show χ (angle N g) = twistAd ψ g from hχ (Ifd.unit (GLAd.det g))]
  · rw [hg, ← hχ, map_inv (modUnits N), show modUnits N (cycHat σ) = modCyc N σ from Units.ext (mod_cycHat _ _)]

variable {p : Primes} (S : Spec p) [Packets] (f : NF 0)

abbrev tw := f.gl.twist (twistAd ψ).toMonoidHom

lemma global [HLevel] :
    ∃ f' : NF 0, f'.gl.IsEquiv (tw ψ f) ∧
      ∃ e : Pair ≃ₗ[ℂ] Pair, ∀ σ a,
        Matrix.mulVec (S.rho f' σ).val (e a) =
          ψ ((cycHat σ)⁻¹) • e (Matrix.mulVec (S.rho f σ).val a) := by
  obtain ⟨L,hi,ha,hg⟩ := operator ψ p
  let T : mult p f →ₗ[ℂ] (tw ψ f).Hom' (ad p) := {
    toFun v := Rep.hom _ _ (L ∘ₗ v.toLinearMap) (fun g x => by
      change L (v (twistAd ψ g • f.gl.ρ g x)) = (H p).ρ (g,1) (L (v x))
      rw [map_smul, map_smul, ha, Rep.mult_apply_ρ])
    map_add' _ _ := DFunLike.ext _ _ fun _ => map_add L _ _
    map_smul' _ _ := DFunLike.ext _ _ fun _ => map_smul L _ _ }
  have ti : Function.Injective T :=
    fun _ _ h => DFunLike.ext _ _ fun x => hi (DFunLike.congr_fun h x)
  obtain ⟨f',hf'⟩ : ∃ f' : NF 0, (tw ψ f).IsEquiv f'.gl := by
    by_contra! h
    suffices (1 : Pair) = 0 from one_ne_zero this
    apply (S.basis f).injective
    apply ti
    rw [map_zero, map_zero]
    refine DFunLike.ext _ _ fun x => S.proj_ext fun f' i => ?_
    change _ = S.proj f' i 0
    rw [map_zero]
    exact DFunLike.congr_fun ((f.gl_ai.irred.twist _).eq_zero f'.gl_ai.irred (h f')
      ((S.proj f' i).comp' (T (S.basis f 1)))) x
  refine ⟨f',hf'.symm,?_⟩
  obtain ⟨w⟩ := hf'.symm
  let U : mult p f →ₗ[ℂ] mult p f' := {
    toFun v := (T v).comp' w.hom'
    map_add' _ _ := DFunLike.ext _ _ fun _ => map_add L _ _
    map_smul' _ _ := DFunLike.ext _ _ fun _ => map_smul L _ _ }
  have ui : Function.Injective U := by
    intro x y h
    refine ti (DFunLike.ext _ _ fun z => ?_)
    obtain ⟨z,rfl⟩ := w.toLinearEquiv.surjective z
    exact DFunLike.congr_fun h z
  let V := (S.basis f').symm.toLinearMap ∘ₗ U ∘ₗ (S.basis f).toLinearMap
  have vi : Function.Injective V :=
    (S.basis f').symm.injective.comp (ui.comp (S.basis f).injective)
  let e := LinearEquiv.ofBijective V ⟨vi, LinearMap.injective_iff_surjective.mp vi⟩
  have he (a) : S.basis f' (e a) = U (S.basis f a) := (S.basis f').apply_symm_apply _
  refine ⟨e, fun σ a => (S.basis f').injective ?_⟩
  rw [basis_mulVec, map_smul, he, he, basis_mulVec]
  exact DFunLike.ext _ _ fun x => hg σ (S.basis f a (w x))

end Twist

open GLq Matrix Arith.Local

/-- Twist by a unit character at one prime: local compatibility. -/
public lemma twist_local {p q : Primes} (S : Spec p) [Packets] [HLevel]
    (f : NF 0) (μ : XI q) :
    ∃ f' : NF 0, (f'.loc q).IsEquiv (GLq.twist (f.loc q) (byUnit q μ)) ∧
      ∃ e : Pair ≃ₗ[ℂ] Pair, ∀ {x σ}, IsArt q x σ → ∀ a,
        ((S.rho f').loc q σ).val *ᵥ e a =
          byUnit q μ x • e (((S.rho f).loc q σ).val *ᵥ a) := by
  let ψ := SmChar.pull _ (Ifd.continuous_coord q) μ
  obtain ⟨f',hf',e,he⟩ := Twist.global ψ S f
  refine ⟨f', ?_, e, ?_⟩
  · have h := ((f.hasFactor q).twist (Twist.twistAd ψ).toMonoidHom
      ((Twist.twistAd ψ).lc.comp_continuous (R.continuous_single _ q))).congr_left hf'.symm
    have := f'.gl_ai.nontrivial
    have heq : (Twist.twistAd ψ).toMonoidHom.comp (GLAd.single q) =
        (byUnit q μ).toMonoidHom.comp Matrix.GeneralLinearGroup.det := by
      ext g
      change μ (Ifd.coord q (Ifd.unit (GLAd.det (GLAd.single q g)))) = _
      rw [GLAd.det_single, Ifd.coord_unit_single]
      rfl
    rw [heq] at h
    exact (f'.hasFactor q).unique h
  · intro x σ hr a
    specialize he (loc q σ) a
    rw [cyc_art_unit hr] at he
    change _ = μ (Ifd.coord q _) • _ at he
    rw [Ifd.coord_unit_single] at he
    exact he

end OAI.NumberTheory.Transcendence.Modularity.LLC.Spec
