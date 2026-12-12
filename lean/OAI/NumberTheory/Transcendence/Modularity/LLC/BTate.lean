module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.BParameters
public import OAI.NumberTheory.Transcendence.Modularity.LLC.BSpec
public import OAI.NumberTheory.Transcendence.Modularity.EC.TateCurve

import OAI.NumberTheory.Transcendence.Modularity.LLC.BAPI
import Mathlib.RingTheory.PowerSeries.Substitution
import OAI.NumberTheory.Transcendence.Modularity.EC.Galois
import OAI.NumberTheory.Transcendence.Modularity.EC.IsoClassification

/-!
# Tate description of the formal branch

In this file we show how the torsion calculation gives regularity and
smoothness at the cusps. The two parameters are a volume uniformizer
and an m-th root t of the Tate parameter (a power series in j⁻¹
with leading term j⁻¹). We only use the Tate curve at the geometric
generic point of the formal trait; in particular there is no need for
a moduli interpretation at cusps.

At the same time we get an upper bound on cusp stabilizers: the Galois
action on generic markings allows only an upper triangular matrix
with bottom-right diagonal entry one (up to sign).
-/

noncomputable section

open AlgebraicGeometry
open scoped Matrix

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Cusp

open Arith.Local

variable {q : Nat.Primes} {m : Lvl}

open GLAd

private lemma sign (hm : Safe q m) (k : GLAd.K) (hk : ∀ r, r ≠ q → k.val r = 1) :
    GLAd.red m k 1 1 ≠ -1 := by
  have e : GLAd.red hm.away k = 1 := by
    rw [← mem_Kp_red, mem_Kp]
    intro r
    obtain rfl|hne := eq_or_ne r q
    · rw [Nat.factorization_eq_zero_of_not_dvd hm.not_dvd_away, GLq.Kp_zero]
      exact (GLAd.mem_K _).mp k.property _
    · rw [hk r hne]
      exact one_mem _
  intro h
  have ne : GLAd.red hm.away k 1 1 = -1 := by
    rw [red_apply] at h ⊢
    rw [← ZHat.cast_mod hm.away_le, h]
    change (ZMod.castHom hm.away_le (ZMod hm.away)) (-1) = -1
    rw [map_neg,map_one]
  rw [e, Units.val_one, Matrix.one_apply_eq] at ne
  have hd : hm.away.val ∣ 2 := (CharP.cast_eq_zero_iff (ZMod hm.away) hm.away _).mp (by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]; exact eq_neg_iff_add_eq_zero.mp ne)
  rcases hm.away.neat.imp (dvd_trans · hd) (dvd_trans · hd) with h|h <;> contradiction

open EC.TateCurve
open PowerSeries in
private lemma invj (q : Nat.Primes) :
    ∃ s : ℤ⟦X⟧ →+* PS q, s jInv = PowerSeries.X ∧ Associated (s PowerSeries.X) PowerSeries.X := by
  let : Invertible (coeff 1 jInv) := by rw [coeff_one_jInv]; exact invertibleOne
  let s : ℤ⟦X⟧ →+* PS q := (map (Int.castRingHom (UR q))).comp
    (substAlgHom (HasSubst.substInv jInv)).toRingHom
  have hs : s jInv = PowerSeries.X := by
    change map (Int.castRingHom (UR q)) ((substAlgHom (HasSubst.substInv jInv)) jInv) = PowerSeries.X
    rw [coe_substAlgHom, subst_substInv_right _ constant_jInv, map_X]
  refine ⟨s, hs, ?_⟩
  rw [← hs]
  apply Associated.map
  obtain ⟨u,hu⟩ := delta_eq
  rw [jInv,hu,mul_assoc]
  exact (associated_mul_unit_left _ _ (u.isUnit.mul (Units.isUnit _))).symm

variable {L : Type} [Field L]

private lemma expn {ζ t : L} (hz : IsPrimitiveRoot ζ m.val)
    (ht : t ≠ 0) (σ : L →+* L) (he : σ (t ^ m.val) = t ^ m.val) :
    ∃ a c : ℕ, σ ζ = ζ ^ a ∧ σ t = ζ ^ c * t := by
  obtain ⟨a,_,ha⟩ := hz.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow,hz.pow_eq_one,map_one])
  obtain ⟨c,_,hc⟩ := hz.eq_pow_of_pow_eq_one (ξ := σ t / t)
    (by rw [div_pow, ← map_pow, he, div_self (pow_ne_zero _ ht)])
  exact ⟨a,c,ha.symm,(div_eq_iff ht).mp hc.symm⟩

private def Form (α : Mark m L) (σ : L →+* L) (a c : ℕ) : Prop :=
  ∃ f : Vec m →+ α.E.Pt, α.map σ = ⟨α.E,f⟩ ∧
    f (Vec.e 0) = a • α.mark (Vec.e 0) ∧
    f (Vec.e 1) = α.mark (Vec.e 1) + c • α.mark (Vec.e 0)

variable {α : Mark m L} {σ : L →+* L} {x : (X m).pt L}

private lemma fixed (hx : Models x α) (h : Form α σ 1 0) : x.map σ = x := by
  obtain ⟨f,he,h0,h1⟩ := h
  have eq : f = α.mark := Vec.map_ext _ _ (by intro i; fin_cases i <;> simp [h0,h1])
  have hx' := hx.map σ
  rw [he,eq] at hx'
  exact hx'.unique hx

private abbrev dk (m : Lvl) (k : GLAd.K) := deck (le_refl m) (GLAd.red m k)

variable [CharZero L]

private lemma if_deck (hm : Safe q m)
    (hx : Models x α) (hn : α.E.j ≠ 0) (hn' : α.E.j ≠ 1728)
    {a c} (h : Form α σ a c)
    (k : GLAd.K) (hk : ∀ r, r ≠ q → k.val r = 1)
    (he : x.map σ = (dk m k).pt x) :
    k.val q ∈ GLq.K1 q (m.depth q) ∧ GLAd.red m k 0 1 = (c : ZMod m) := by
  obtain ⟨f,hf,h0,h1⟩ := h
  have hx' := hx.map σ
  rw [he,hf] at hx'
  obtain ⟨u,hu⟩ := hx'.toIso (hx.change _)
  let g := GLAd.red m k
  change α.E.Iso α.E at u
  have hu' (j) : α.mark (g.val.col j) = u.pt (f (Vec.e j)) := by
    simpa [Vec.e, Matrix.mulVec_single_one] using (hu (Vec.e j)).symm
  rcases u.refl_or_neg hn hn' with rfl|rfl
  · have s : g.val.col 0 = a • Vec.e 0 :=
      hx.full_rat.injective (by rw [hu', h0, EC.Iso.refl_pt, map_nsmul])
    have t : g.val.col 1 = Vec.e 1 + c • Vec.e 0 :=
      hx.full_rat.injective (by rw [hu', h1, EC.Iso.refl_pt, map_add, map_nsmul])
    have h : k.val ∈ K1 m := (mem_K1_red ..).mpr
      ⟨by simpa [Vec.e] using congrFun s 1,by simpa [Vec.e] using congrFun t 1⟩
    exact ⟨(mem_K1 ..).mp h q,by simpa [Vec.e,nsmul_eq_mul] using congrFun t 0⟩
  · have t : g.val.col 1 = -(Vec.e 1 + c • Vec.e 0) :=
      hx.full_rat.injective (by rw [hu', h1, EC.negIso_pt, map_neg, map_add, map_nsmul])
    exact False.elim (sign hm k hk (by simpa [Vec.e] using congrFun t 1))

variable [IsAlgClosed L] [EC.TateCurveTheory]

open PowerSeries in
private lemma basis (s : ℤ⟦X⟧ →+* L) (hs : IsUnit (s PowerSeries.X))
    {ζ t : L} (hz : IsPrimitiveRoot ζ m.val) (ht : t ^ m.val = s PowerSeries.X) :
    ∃ α : Mark m L, α.E.j * s jInv = 1 ∧ α.Onto ∧
      ∀ σ : L →+* L, σ.comp s = s → ∀ a c : ℕ, σ ζ = ζ ^ a → σ t = ζ ^ c * t → Form α σ a c := by
  obtain ⟨b,hb⟩ := EC.TateCurveTheory.basis s hs m hz ht
  let E := curve s hs
  let α : Mark m L :=
    ⟨E, AddMonoidHom.mk' (fun v => (b.equivFun.symm v).val)
      (by intros; rw [map_add]; rfl)⟩
  have he (j) : α.mark (Vec.e j) = (b j).val := by
    have h : Vec.e j = b.equivFun (b j) :=
      funext fun i => by simp [Vec.e, Pi.single_apply, Module.Basis.equivFun_self, eq_comm]
    exact congrArg Subtype.val (show b.equivFun.symm (Vec.e j) = b j by rw [h, LinearEquiv.symm_apply_apply])
  refine ⟨α, j_mul s hs, fun P hP => ?_, fun σ hσ a c ha hc => ?_⟩
  · exact ⟨_, congrArg Subtype.val (b.equivFun.symm_apply_apply ⟨P,hP⟩)⟩
  · have e : α.E.map σ = α.E := map_curve_eq s hs σ hσ
    refine ⟨(α.E.mapToPt σ e).comp α.mark, Mark.ext e (fun _ => rfl), ?_⟩
    simp only [AddMonoidHom.comp_apply, he, EC.mapToPt_apply]
    exact hb σ hσ a c ha hc

private lemma geom (hm : Safe q m) (y : (X m).pt L) (i : PS q →+* L)
    (hi : Function.Injective i) (hj : (jm m).pt y = POne.inv (i PowerSeries.X)) :
    Kummer y i ∧ ∃ k : GLq.K q, ∀ u : GLAd.K, (∀ r, r ≠ q → u.val r = 1) →
      ∀ σ : L →+* L, σ.comp i = i → y.map σ = (dk m u).pt y →
        k.val⁻¹ * u.val q * k.val ∈ GLq.K1 q (m.depth q) := by
  obtain ⟨s,hsj,hτ⟩ := invj q
  have hs : IsUnit ((i.comp s) PowerSeries.X) := (hτ.map i).isUnit_iff.mpr
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff i hi).mpr PowerSeries.X_ne_zero))
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq ((i.comp s) PowerSeries.X) m.pos
  have ht' : t ≠ 0 := by
    rintro rfl
    exact hs.ne_zero (ht.symm.trans (zero_pow m.ne))
  have hz := (vol y).prim
  obtain ⟨α,hj',ha,h⟩ := basis (i.comp s) hs hz ht
  rw [RingHom.comp_apply, hsj] at hj'
  have hn : α.E.j ≠ 0 := left_ne_zero_of_mul_eq_one hj'
  have hn' : α.E.j ≠ 1728 := by
    intro hbad
    have : 1728 * PowerSeries.X = (1 : PS q) :=
      hi (by rw [map_mul, map_ofNat, ← hbad, hj', map_one])
    simpa using congrArg PowerSeries.constantCoeff this
  rw [← (POne.fin_eq_inv ..).mpr hj'] at hj
  obtain ⟨β,hb⟩ := Models.exists_of_fin (Lvl.good_rat ..) _ hj
  rw [hb.jm_pt, POne.fin_inj] at hj
  obtain ⟨e⟩ := (EC.j_iff ..).mp hj
  obtain ⟨g,⟨eg⟩⟩ := hb.onto.exists_iso_change ha e
  obtain ⟨v,rfl⟩ := GLAd.surjective_red m g
  let x := (dk m v).pt y
  have hx : Models x α := (hb.change _).iso eg
  have coeffs (σ : L →+* L) (hσ : σ.comp i = i) :
      ∃ a c, Form α σ a c ∧ σ t = (vol y).val ^ c * t := by
    obtain ⟨a,c,h1,h2⟩ := expn hz ht' σ
      (by rw [ht]; exact RingHom.congr_fun hσ _)
    exact ⟨a,c,h σ (by rw [← RingHom.comp_assoc,hσ]) _ _ h1 h2,h2⟩
  constructor
  · refine ⟨_,t,hτ,ht,fun σ hσ hv => ?_⟩
    rw [← (dk m v).pt_injective.eq_iff, Scheme.pt.pt_map]
    constructor
    · intro hf
      obtain ⟨a,c,hf',he⟩ := coeffs σ hσ
      have hc := (if_deck hm hx hn hn' hf' 1 (by simp)
        (by simpa [dk] using hf)).2
      have hd : m.val ∣ c := (CharP.cast_eq_zero_iff (ZMod m) m _).mp (by rw [← hc]; simp)
      obtain ⟨d,hd⟩ := hd
      rw [he, hd, pow_mul,hz.pow_eq_one, one_pow, one_mul]
    · intro hf
      exact fixed hx (h σ (by rw [← RingHom.comp_assoc,hσ]) _ _
        (by rwa [pow_one]) (by rwa [pow_zero, one_mul]))
  · refine ⟨GLAd.comp q v, fun u hu σ hσ hy => ?_⟩
    obtain ⟨a,c,hf,_⟩ := coeffs σ hσ
    have he : x.map σ = (dk m (v⁻¹ * u * v)).pt x := by
      unfold x
      rw [← Scheme.pt.pt_map,hy]
      simp only [dk, ← Scheme.pt.pt_comp, deck_comp, GLMark.red_refl, map_mul, map_inv,
        ← mul_assoc, mul_inv_cancel, one_mul]
    simpa using (if_deck hm hx hn hn' hf (v⁻¹ * u * v) (by intro r hr; simp [hu r hr]) he).1

variable [CNL.NormalPowerSeries] [Moves]

public lemma at_cusp (hm : Safe q m) {x : (X m).pt (kBar q)}
    (hx : x.support ∉ Y m) :
    (Fiber.xmap (UR q) (volume m)).SmoothAt (wholePt x) ∧
      ∃ k : GLq.K q, ∀ t : GLq.K q, (move (Dom.single_K m t.property)).pt x = x →
        k.val⁻¹ * t.val * k.val ∈ GLq.K1 q (m.depth q) := by
  obtain ⟨L,_,_,_,i,y,hi,hj,hsm,hσ⟩ := probe hm hx
  obtain ⟨h,k,hk⟩ := geom hm y i hi hj
  refine ⟨hsm h,k,fun t ht => ?_⟩
  let u : GLAd.K := ⟨_,(GLAd.single_mem_K _ _).mpr t.property⟩
  obtain ⟨σ,hσ,eσ⟩ := hσ (dk m u) (deck_jm ..)
    (by rw [dk, ← move_K]; exact ht)
  have h0 : u.val q = t.val := by simp [u, single]
  rw [← h0]
  exact hk u (by intro r hr; simp [u, single, hr]) σ hσ eσ

open CategoryTheory

private abbrev f (q : Nat.Primes) (m : Lvl) := Fiber.xmap (UR q) (volume m)

omit [CNL.NormalPowerSeries] [EC.TateCurveTheory] [Moves] in
private lemma gen (x : Fiber (X m) (UrFrac q)) :
    (f q m).SmoothAt (Fiber.base _ (UR q) (UrFrac q) x) := by
  apply Scheme.Hom.SmoothAt.of_open
  rw [f, ← Fiber.xmap_base]
  refine Scheme.Hom.SmoothAt.comp ?_ (Scheme.Hom.smoothAt _ _)
  have : Etale (Fiber.snd (Sp (Cyclo m)) (UrFrac q)) :=
    Vol.etale (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr m.ne))
  apply Scheme.Hom.SmoothAt.of_comp _ ((Fiber.snd _ _).etaleAt _)
  simpa [Fiber.xmap] using (Fiber.snd (X m) (UrFrac q)).smoothAt x

variable [StrataSpec.StableLaw]

private lemma good (hm : Safe q m) (p : (X m).pt (kBar q))
    (hp : m.depth q = 0 ∨ wholePt p ∉ wholeSS q m) :
    (f q m).SmoothAt (wholePt p) := by
  by_cases h : p.support ∈ Y m
  · obtain ⟨α,hx⟩ := Models.exists_of_interior hm.good_kBar h
    rw [wholePt_eq]
    apply (baseUR q).smooth hm hx
    refine hp.imp_right (fun hn => ?_)
    rw [wholePt_mem, ss_models hx] at hn
    push Not at hn
    exact ⟨_, hn.choose_spec.2, hn.choose_spec.1⟩
  · exact (at_cusp hm h).1

private lemma good_all (hm : Safe q m) {x : whole q m}
    (hx : m.depth q = 0 ∨ x ∉ wholeSS q m) : (f q m).SmoothAt x := by
  by_cases h : x ∈ Set.range (spInc q m)
  · obtain ⟨z,rfl⟩ := h
    let U : Set (whole q m) := {x | m.depth q = 0 ∨ x ∉ wholeSS q m}
    have hu : IsOpen U :=
      isOpen_const.union (isClosed_wholeSS q m).isOpen_compl
    have hc : IsClosed {x | ¬ (f q m).SmoothAt x} :=
      (isOpen_iff_mem_nhds.mpr (fun _ hs => Scheme.Hom.SmoothAt.eventually hs)).isClosed_compl
    by_contra h
    obtain ⟨p,hp,hn⟩ := Fiber.exists_ofPt_mem (Z := spInc q m ⁻¹' (U ∩ {x | ¬ (f q m).SmoothAt x}))
      ⟨z,hx,h⟩ ((hu.isLocallyClosed.inter hc.isLocallyClosed).preimage (spInc q m).continuous)
    exact hn (good hm p hp)
  · obtain ⟨y,rfl⟩ := (Fiber.compl_range_base_UR q _).le h
    exact gen y

private lemma regular_all (hm : Safe q m) (x : whole q m) :
    IsRegularLocalRing ((whole q m).Os x) := by
  by_cases h : x ∈ wholeSS q m
  · obtain ⟨x,rfl⟩ := h
    obtain ⟨α,hα⟩ := x.models hm
    exact hα.regular hm
  · exact (good_all hm (.inr h)).regular

end OAI.NumberTheory.Transcendence.Modularity.LLC.Cusp

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.StrataSpec

public theorem GoodLaw.assemblyStep [Moves] [CNL.NormalPowerSeries] [EC.TateCurveTheory]
    [StableLaw] : GoodLaw where
  regular_whole := Cusp.regular_all
  smooth_whole := Cusp.good_all
  cusp_bound hm _ hx := (Cusp.at_cusp hm hx).2

end OAI.NumberTheory.Transcendence.Modularity.LLC.StrataSpec
