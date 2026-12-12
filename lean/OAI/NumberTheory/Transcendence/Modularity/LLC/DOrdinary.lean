module

import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob
import OAI.NumberTheory.Transcendence.Modularity.LLC.DPairCX
public import OAI.NumberTheory.Transcendence.Modularity.LLC.DSequence


noncomputable section
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Arith Arith.Local Et

namespace Split

variable {q : Nat.Primes} {m n : Lvl}

section
open GLq

private lemma act_vol (σ : GQp q) (ε : Vol m (OBar q)) :
    modCyc m (loc q σ) • ε = ε.map (gMap _ σ) := by
  apply Vol.map_injective (algebraMap _ (Qpbar q))
  rw [Vol.map_smul]
  change _ = (ε.map (algebraMap _ (Qpbar q))).map (gMap _ σ)
  generalize ε.map (algebraMap _ (Qpbar q)) = e
  obtain ⟨z,rfl⟩ := Vol.map_surjective (embed q) e
  apply Vol.ext
  rw [Vol.val_smul, Vol.val_map, Vol.val_map, Vol.val_map, ← map_pow,
    ← modCyc_spec _ z.pow_order, loc, resQ_apply]
  rfl

private abbrev inertUnit (σ : GQp q) : ℚ_[q]ˣ := uq q (cyc q σ)

private lemma unit_inertia {σ : GQp q} (hσ : σ ∈ inertia q) :
    Ifd.unit (Ifd.single q (inertUnit σ)) = cycHat (loc q σ) := by
  apply Units.ext
  funext p
  rw [cycHat_apply]
  by_cases h : p = q
  · subst p
    rw [← Ifd.val_coord, Ifd.coord_unit_single, cycQ_loc, inertUnit, up_uq]
  · rw [loc, cycQ_inertia _ hσ (fun e => h (Subtype.ext e.symm)), ← Ifd.val_coord]
    suffices Ifd.coord p (Ifd.unit (Ifd.single q (inertUnit σ))) = 1 by rw [this]
    apply injective_uq
    rw [Ifd.coord_unit, R.single_ne _ h, Ifd.abs_single, inertUnit, ordq_uq]
    simp

private lemma unit_frob (q : Nat.Primes) :
    Ifd.unit (Ifd.single q ((πq q)⁻¹)) = cycHat (FrobQ q) := by
  apply Units.ext
  funext p
  rw [cycHat_apply]
  by_cases h : p = q
  · subst p
    rw [← Ifd.val_coord, Ifd.coord_unit_single, FrobQ, cycQ_loc, cyc_Frob, map_inv, up_πq, inv_one]
  · rw [cycQ_FrobQ (Ne.symm h), map_inv, map_inv, Ifd.unit_prime_inv _ h]

private lemma angle_vol (x : ℚ_[q]ˣ) (σ : GQp q)
    (he : Ifd.unit (Ifd.single q x) = cycHat (loc q σ))
    (ε : Vol m (OBar q)) :
    angle m (GLAd.single q (a q x)) • ε = ε.map (gMap _ σ) := by
  rw [← act_vol]
  refine congrArg (· • ε) (Units.ext ?_)
  rw [val_angle, GLAd.det_single, G2.det_a, he, mod_cycHat]

end

section

variable [Strata]

/-- The geometric identity on the first label. -/
private lemma aF_points (hm : Safe q m) (e : m ≤ n) (d : m.depth q < n.depth q)
    (x : Zk q n) (hx : lab q n x = 1) (hc : IsClosed {x}) :
    gal m (kBar q) (Frob q) (mv q (kBar q) (Scaled.single_a e d).dom x)
      = mv q (kBar q) (.one e) x := by
  apply points_ext
  · obtain ⟨y,hy⟩ := exists_forget q hc
    have hl : LLC.lab y = 1 := by rw [← label_ofPt, hy]; exact hx
    rw [forget_gal, forget_mv, forget_mv, ← hy, specialMove_ofPt, specialMove_ofPt,
      Fiber.gal_ofPt, frob_move_a hm e d (by rw [hl, OL.reduce_one]),
      ← gMap_frob_kBar (isGeoFrob_Frob q), Scheme.pt.map_map, ← gMap_mul]
    simp
  · rw [eps_gal, eps_mv, eps_mv, angle_vol _ (Frob q) (unit_frob q), Vol.map_map, ← gMap_mul]
    simp

variable [EtIntegralBC.{0}] (p : Nat.Primes) (j : ℤ)

private lemma cut_aF (hm : Safe q m) (e : m ≤ n) (d : m.depth q < n.depth q) (x) :
    cut q p j 1 ((ordinarySys q p j).act (Scaled.single_a e d).dom
      (galAct q p j m (Frob q) x)) =
    cut q p j 1 ((ordinarySys q p j).act (.one e) x) := by
  have hSp := Scheme.natCast_zero_Sp q (CharP.cast_eq_zero (kBar q) q)
  have hπ := (π q m (kBar q)).natCast_zero q hSp
  let f := (mvPair q (Scaled.single_a e d).dom).trans (galPair q m (Frob q))
  let g := (mvPair q (.one e)).trans ((pair q m).frobPair q hπ)
  have ef : f.map ≫ π q m (kBar q) =
      π q n (kBar q) ≫ Sp.map (gMap _ (Frob q)) := by
    change (mv _ _ _ ≫ gal _ _ _) ≫ _ = _
    rw [Category.assoc, gal_π, mv_π_assoc]
  have : LocallyOfFiniteType (f.map ≫ π q m (kBar q)) := by
    have : IsIso (Sp.map (gMap (kBar q) (Frob q))) := by
      refine ⟨Sp.map (gMap _ (Frob q)⁻¹), ?_, ?_⟩ <;>
        rw [← Sp.map_comp, ← gMap_mul] <;> simp
    rw [ef]
    infer_instance
  have w : f.map ≫ π q m (kBar q) = g.map ≫ π q m (kBar q) := by
    rw [ef, gMap_frob_kBar (isGeoFrob_Frob q), ← Scheme.frobenius_Sp]
    change _ = (mv _ _ _ ≫ (Zk q m).frobenius _ _) ≫ _
    rw [Category.assoc, ← Scheme.frobenius_naturality _ _ hSp, mv_π_assoc]
  have h := SchPair.cutCX_pull_congr p j f g (π q m (kBar q)) w (line q n 1)
    (fun y hy hc => aF_points hm e d y hy.2 hc) x
  rw [SchPair.pullCX_trans, SchPair.pullCX_trans, SchPair.pullCX_frob] at h
  exact h

private lemma aF (hm : Safe q m) (d0 : m.depth q ≠ 0) (e : m ≤ n)
    (s : m.depth q + 1 = n.depth q) (x : (ordinarySys q p j).V m)
    (hx : cut q p j 1 x = x) :
    (ordinarySys q p j).act (Scaled.single_a e s.le).dom (galAct q p j m (Frob q) x) =
      cut q p j 1 ((ordinarySys q p j).push e x) := by
  have he (y) : cut q p j 1 ((ordinarySys q p j).act (Scaled.single_a e s.le).dom y)
      = (ordinarySys q p j).act (Scaled.single_a e s.le).dom (cut q p j 1 y) := by
    refine SchPair.cutCX_pull p j (mvPair q (Scaled.single_a e s.le).dom)
      (line q n 1) (line q m 1) ?_ y
    intro z hz
    refine and_congr (iff_of_true ((mv_interior ..).mp hz) hz) ?_
    change lab q n z = 1 ↔ lab q m (mv _ _ _ z) = 1
    rw [lab, lab, forget_mv, label_move_a hm e s.le d0]
    simpa [lab] using ((OL.reduce_bijective (q := q) s).1.eq_iff (a := lab q n z) (b := 1)).symm
  have h := cut_aF p j hm e s.le x
  rw [he, cut_galAct, hx] at h
  exact h

omit [Strata] [EtIntegralBC] in
private lemma existsUnique_aux {q : Nat.Primes} {a b : ℕ} (d0 : a ≠ 0) (s : a + 1 = b)
    (L : OL q b) (h : OL.reduce (Nat.le_of_lt s.le) L = 1) :
    ∃! i, (OL.step (q := q) a i)⁻¹ • L = 1 := by
  subst b; exact OL.existsUnique_step d0 L h

private lemma sum_aF (hm : Safe q m) (d0 : m.depth q ≠ 0) (e : m ≤ n)
    (s : m.depth q + 1 = n.depth q) (x : (ordinarySys q p j).V m)
    (hx : cut q p j 1 x = x) :
    ∑ i, kAct q p j n (OL.step (m.depth q) i)
      ((ordinarySys q p j).act (Scaled.single_a e s.le).dom (galAct q p j m (Frob q) x)) =
      (ordinarySys q p j).push e x := by
  let k := OL.step (q := q) (m.depth q)
  let y := (ordinarySys q p j).push e x
  have hn := hm.mono e
  have hk (i) : kAct q p j m (k i) x = x := by
    rw [← hx, fixed_det q p j hm _ (OL.step_mem_K1 _) (by simp [GLAd.det_single])]
  have hy (i) : kAct q p j n (k i) y = y := calc
    _ = (ordinarySys q p j).push e (kAct q p j m (k i) x) := by
      rw [show y = (ordinarySys q p j).push e x from rfl, kAct, kAct,
        MovSys.act_push, MovSys.push_act]
    _ = y := by rw [hk]
  rw [aF p j hm d0 e s x hx]
  change ∑ i, kAct q p j n (k i) (cut q p j 1 y) = y
  simp_rw [← cut_kAct q p j hn, hy]
  apply cut_ext q p j
  intro L
  rw [map_sum]
  by_cases h : OL.reduce (Nat.le_of_lt s.le) L = 1
  · obtain ⟨i,hi,hu⟩ := existsUnique_aux d0 s L h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [← show L = k i • 1 from inv_smul_eq_iff.mp hi, cut_cut]
    · intro j _ hj
      exact cut_ne _ _ _ (fun h => hj (hu j (inv_smul_eq_iff.mpr h))) _
  · have hz : cut q p j L y = 0 := by
      dsimp only [y]
      rw [← hx]
      refine SchPair.cutCX_pull_disjoint p j (mvPair q (.one e)) (line q n L) (line q m 1) ?_ x
      intro z hz hb
      have t : lab q m (mv q (kBar q) (.one e) z) = 1 := hb.2
      rw [lab, forget_mv, label_move_of_one hm _ rfl,
        show label (forget _ _ _ z) = L from hz.2] at t
      exact h t
    rw [hz]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : L = k i • 1
    · rw [← hi, cut_cut, hz]
    · exact cut_ne _ _ _ hi _

end

section

open GLq
open scoped CScalar

variable (p : Nat.Primes) [EtProperBaseChange.{0}]

/-- Specialization followed by inclusion at infinite level. -/
private def incSpec (q : Nat.Primes) (m : Lvl) :
    (ordinarySys q p 1).V m →ₗ[ℂ] H p :=
  (HSys p).incl m ∘ₗ spec p q m ∘ₗ ordπ q m p 1

private lemma incSpec_apply (x) :
    incSpec p q m x = (HSys p).incl m (spec p q m (ordπ q m p 1 x)) := rfl

private lemma incSpec_act {g} (h : Dom m n (GLAd.single q g)) (x) :
    incSpec p q n ((ordinarySys q p 1).act h x) =
      (Hlocal p q).ρ g (incSpec p q m x) := by
  rw [incSpec_apply, incSpec_apply, ordπ_act, spec_mv]
  change _ = ((HSys p).extended (galExtra p)).ρ (_,1) _
  rw [MovSys.extended_one_right]
  exact ((HSys p).ρ_incl (GLAd.single q g) h _).symm

private lemma incSpec_gal (σ : GQp q) (x) :
    (H p).ρ (1,loc q σ) (incSpec p q m x) =
      algebraMap ℤ_[p] ℂ (cycQ p (loc q σ)).val • incSpec p q m (galAct q p 1 m σ x) := by
  rw [incSpec_apply, incSpec_apply, MovSys.extended_one_left, MovSys.extra_incl,
    ordπ_gal, ← map_smul, ← gal_spec]
  rfl

private lemma incSpec_push (e : m ≤ n) (x) :
    incSpec p q n ((ordinarySys q p 1).push e x) = incSpec p q m x := by
  rw [incSpec_apply, MovSys.push, ordπ_act, spec_mv]
  exact (HSys p).incl_push e _

private lemma incSpec_fixed (x) :
    incSpec p q m x ∈ (Hlocal p q).Fixed (GLq.Kp q (m.depth q)) := by
  refine (Hlocal p q).mem_Fixed.mpr fun g hg => ?_
  let k : GLq.K q := ⟨g, Kp_le _ _ hg⟩
  have hk := (single_mem_K m q g).mpr hg
  rw [← incSpec_act p (.singleK m k), MovSys.act_K _ _ hk]
  rfl

/-- Weyl flip to match upper unipotent convention. -/
private def spw (q : Nat.Primes) (m : Lvl) :
    (ordinarySys q p 1).V m →ₗ[ℂ] H p :=
  (Hlocal p q).ρ (w q) ∘ₗ incSpec p q m

private lemma spw_apply (x) : spw p q m x = (Hlocal p q).ρ (w q) (incSpec p q m x) := rfl

private lemma spw_fixed (x) :
    spw p q m x ∈ (Hlocal p q).Fixed (GLq.Kp q (m.depth q)) := by
  rw [spw_apply, ← incSpec_act p (.singleK m ⟨_, w_mem_K q⟩)]
  exact incSpec_fixed p _

private lemma spw_gal (σ : GQp q) (x) :
    (H p).ρ (1,loc q σ) (spw p q m x) =
      algebraMap ℤ_[p] ℂ (cycQ p (loc q σ)).val • spw p q m (galAct q p 1 m σ x) := by
  rw [spw_apply, spw_apply, ← map_smul, ← incSpec_gal]
  change (H p).ρ _ ((H p).ρ (_,1) _) = (H p).ρ (_,1) _
  rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
  simp

private lemma spw_loc (g) {k} (h : Dom m n (GLAd.single q k))
    (he : w q * k = g * w q) (x) :
    (Hlocal p q).ρ g (spw p q m x) =
      spw p q n ((ordinarySys q p 1).act h x) := by
  rw [spw_apply, spw_apply, incSpec_act, ← Module.End.mul_apply, ← map_mul, ← he,
    map_mul, Module.End.mul_apply]

private lemma spw_push (e : m ≤ n) (x) :
    spw p q n ((ordinarySys q p 1).push e x) = spw p q m x := by
  rw [spw_apply, spw_apply, incSpec_push]

variable [Strata] [EtIntegralBC.{0}]

private lemma spw_inertia (hne : q ≠ p) (hm : Safe q m)
    (x) (hx : cut q p 1 (m := m) 1 x = x)
    {σ : GQp q} (hσ : σ ∈ inertia q) :
    (H p).ρ (1,loc q σ) (spw p q m x) =
      (Hlocal p q).ρ (d q (inertUnit σ⁻¹)) (spw p q m x) := by
  have hk : a q (inertUnit σ⁻¹) ∈ GLq.K1 q (m.depth q) := by simp [inertUnit]
  let k : GLq.K q := ⟨_, K1_le q _ hk⟩
  have hc : cycQ p (loc q σ) = 1 :=
    cycQ_inertia _ hσ (fun e => hne (Subtype.ext e))
  rw [spw_gal, hc, Units.val_one, map_one, one_smul,
    spw_loc p _ (.singleK m k) (G2.w_a _)]
  rw [← hx]
  exact congrArg _ (kAct_eq_gal q p 1 hm k hk σ hσ
    (angle_vol _ _ (unit_inertia (inv_mem hσ))) x).symm

private lemma spw_frob (hne : q ≠ p) (hm : Safe q m) (d0 : m.depth q ≠ 0)
    (e : m ≤ n) (s : m.depth q + 1 = n.depth q)
    (x) (hx : cut q p 1 (m := m) 1 x = x) :
    upInv q (m.depth q) (Hlocal p q) ((H p).ρ (1,FrobQ q) (spw p q m x)) =
      spw p q m x := by
  have hnz : (q : ℂ) ≠ 0 := by exact_mod_cast q.property.ne_zero
  rw [FrobQ, spw_gal, ← FrobQ, cycQ_FrobQ hne, map_natCast, upInv, LinearMap.smul_apply,
    map_smul, inv_smul_smul₀ hnz, ← Fin.sum_univ_eq_sum_range, LinearMap.sum_apply]
  calc
    _ = spw p q n ((ordinarySys q p 1).push e x) := by
      rw [← sum_aF p 1 hm d0 e s x hx, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, Module.End.mul_apply, spw_loc p _ (Scaled.single_a e s.le).dom (G2.w_a _)]
      exact spw_loc p _ (.singleK n (OL.step _ i)) (G2.w_l _) _
    _ = _ := spw_push p e _

private lemma spw_isOrdVec (hne : q ≠ p) (hm : Safe q m) (d0 : m.depth q ≠ 0)
    (x) (hx : cut q p 1 (m := m) 1 x = x) :
    IsOrdVec p q (m.depth q) (spw p q m x) where
  fixed := spw_fixed p _
  frob := by
    let l := hm.setDepth (m.depth q + 1)
    have e : m ≤ m ⊔ l := le_sup_left
    exact (spw_frob p hne hm d0 e (by simp [Lvl.depth_sup, l]) x hx).symm
  inertia {σ} hσ u hu := by
    have he : uq q (cyc q σ) * u = 1 := Units.ext (by rw [Units.val_mul, val_uq]; exact hu)
    have : u = inertUnit σ⁻¹ := by rw [inertUnit, map_inv, map_inv]; exact (inv_eq_of_mul_eq_one_right he).symm
    rw [this]
    exact spw_inertia p hne hm x hx hσ

private lemma spec_mem (hne : q ≠ p) (hm : Safe q m) (d0 : m.depth q ≠ 0)
    (y) : (HSys p).incl m (spec p q m y) ∈ ordSpan p q (m.depth q) := by
  obtain ⟨x,rfl⟩ := ordπ_surjective q m p 1 one_ne_zero y
  refine ord_induction q p 1 hm
    (fun z => incSpec p q m z ∈ ordSpan p q (m.depth q))
    (by rw [map_zero]; exact zero_mem _)
    (fun _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂) ?_ x
  intro k z
  let w' : GLq.K q := ⟨_,w_mem_K q⟩
  refine Submodule.subset_span ⟨_, spw_isOrdVec p hne hm d0 (cut q p 1 1 z) (cut_cut ..),
    k * w'⁻¹, ?_⟩
  rw [kAct, incSpec_act, spw_apply, ← Module.End.mul_apply, ← map_mul]
  rw [show (↑(k * w'⁻¹) : GLq q) * w q = k.val from inv_mul_cancel_right _ _]

end

end Split

public theorem Tube.FiniteNearby.assemblyStep [EtLineLocalSurj] [EtLocalBC.{0}]
    [EtIntegralBC.{0}] [EtIntegralBC.{1}] [Strata] [EtProperBaseChange.{0}] [EtFinite] :
    Tube.FiniteNearby where
  bij hne d i := Split.bijOn hne i fun _ ha x => Split.special_ksup _ _ _ ha i x
  ord {p q} hne {d} hd i x hx := by
    obtain ⟨y,rfl⟩ := (Split.exact_spec hne i.safe x).mp hx
    simpa only [i.depth] using Split.spec_mem p hne i.safe (by rw [i.depth]; exact hd.ne') y

end OAI.NumberTheory.Transcendence.Modularity.LLC
