module

public import OAI.NumberTheory.Langlands.Reel.Shutter
public import OAI.NumberTheory.Langlands.Matched
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.GeoFrobenius
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.PointRestrict

/-!
# Moving unit-length phase displacements into Frobenius slices
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel
open _root_.Filter Multiplicative

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {ℓ : ℕ} [Fact ℓ.Prime] {X : FRep (QpBar ℓ) (AbsGal F)}

lemma above {p : Nat.Primes} {x : PlacePt K}
    (hx : x.rational = (FinPlace.ratEquiv.symm p : Place ℚ)) :
    ∃ v : FinPlace F, v.p = p ∧ x.place e = v := by
  have r := (x.restrict_rational e).trans hx
  cases h : x.place e with
  | infinite _ => rw [h] at r; contradiction
  | finite v =>
    rw [h] at r
    refine ⟨v,?_,rfl⟩
    rw [← v.p_restrict (algebraMap ℚ F), Place.finite.inj r]
    exact FinPlace.ratEquiv.apply_symm_apply p

lemma eventually_above {P : FinPlace F → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ v, v.p = p → P v := by
  rw [eventually_cofinite] at *
  exact (h.image FinPlace.p).subset (by
    intro p hp
    change ¬ ∀ v, v.p = p → P v at hp
    push Not at hp
    obtain ⟨v,rfl,hv⟩ := hp
    exact ⟨v,hv,rfl⟩)

lemma degree_one {z : ZF K e} {v : FinPlace F} {x : PlacePt K}
    (hx : x.place e = v) (hz : z ∈ x.DF e)
    (ht : |z.1.toAdd| = Real.log v.p.val) :
    v.q = v.p.val := by
  have t := (x.place_times _ _).mpr ⟨z,hz,rfl⟩
  rw [hx,Place.finite_times] at t
  obtain ⟨m,r⟩ := t
  have lp := Real.log_pos (show 1 < (v.p.val : ℝ) by exact_mod_cast v.p.property.one_lt)
  have lq := Real.log_pos (show 1 < (v.q : ℝ) by exact_mod_cast v.one_lt_q)
  dsimp only at r
  rw [← r,zsmul_eq_mul,abs_mul,abs_of_pos lq] at ht
  have n : m ≠ 0 := by
    intro hm
    rw [hm] at ht
    simp only [Int.cast_zero,abs_zero,zero_mul] at ht
    exact lp.ne ht
  have mn : 1 ≤ |(m : ℝ)| := by exact_mod_cast (show 1 ≤ |m| by have := abs_pos.mpr n; omega)
  refine le_antisymm (le_of_not_gt fun a => ?_) v.p_le_q
  have j : Real.log v.p.val < Real.log v.q :=
    Real.log_lt_log (by exact_mod_cast v.p.property.pos) (by exact_mod_cast a)
  exact j.not_ge (ht ▸ le_mul_of_one_le_left lq.le mn)

omit [Stabilizers K] in
lemma take_gal (t : ℝ) (k : galMask K (fieldMask e)) :
    ZF.gal K e (ofAdd t,fieldMask.toKF K e k) =
      fieldMask.toAbs e (galMask.gal K _ k) :=
  fieldMask.gal_toKF ..

variable [StabProjection K] {e}

private lemma shoot_unram {v : FinPlace F} (hu : X.UnramifiedAt v)
    {z : ZF K e} {d : ℤ} (h : z ∈ placeSlice K e v ((d : ℝ) * Real.log v.q)) :
    ∃ g, X.ρ (ZF.gal K e z) = X.ρ (g * v.aFrob^d * g⁻¹) := by
  obtain ⟨g,σ,r,u⟩ := shoot h
  let f := AbsGal.aFrob v.Comp ^ d
  let i := σ * f⁻¹
  have a : X.ρ (v.toPlace.loc.galMap i) = 1 := by
    apply hu
    rw [AbsGal.mem_inertia]
    unfold i f
    rw [map_mul,map_inv,map_zpow,AbsGal.degree_aFrob]
    apply Multiplicative.toAdd.injective
    simp [r]
  have b : X.ρ (g * ZF.gal K e z * g⁻¹) = X.ρ (v.aFrob^d) := by
    rw [u,show σ = i*f from (inv_mul_cancel_right ..).symm,
      map_mul,map_mul,a,one_mul]
    exact congrArg X.ρ (map_zpow v.toPlace.loc.galMap _ _)
  refine ⟨g⁻¹, ?_⟩
  rw [inv_inv,map_mul,map_mul,← b,← map_mul,← map_mul]
  congr 1
  group

lemma shoot_charpoly {v : FinPlace F} (hu : X.UnramifiedAt v)
    {z : ZF K e} {d : ℤ} (h : z ∈ placeSlice K e v ((d : ℝ) * Real.log v.q)) :
    X.charpoly (ZF.gal K e z) = X.charpoly (v.aFrob^d) := by
  obtain ⟨g,r⟩ := shoot_unram hu h
  exact (congrArg _ r).trans (X.charpoly_conj g _)

variable [PrimeDistribution K]

lemma eventually_unram (e : ClosureHom ℚ F) (h : X.FinitelyRamified) :
    ∀ᶠ p in cofinite, Unram K (fieldMask.view e X) p := by
  let S := galMask K (fieldMask e)
  have s : KF.rational K (.id ℚ) ⁻¹' (S : Set K) ∈ nhds 1 :=
    (KF.rational K (.id ℚ)).continuous.continuousAt (S.isOpen.mem_nhds S.one_mem)
  have a := PrimeDistribution.small _ s
  filter_upwards [eventually_above h,
    FinPlace.ratEquiv.symm.injective.tendsto_cofinite.eventually a]
    with p hu m x hx k hk
  have q : k ∈ S := m x hx ((KF.rational K (.id ℚ)).symm k) hk
  let k' : S := ⟨k,q⟩
  obtain ⟨v,vp,hv⟩ := above e hx
  let z : ZF K e := (1,fieldMask.toKF K e k')
  have hz : z ∈ placeSlice K e v (((0:ℤ) : ℝ) * Real.log v.q) :=
    ⟨by simp [z], x, hv, hk⟩
  obtain ⟨g,r⟩ := shoot_unram (hu v vp) hz
  have e' : ZF.gal K e z = fieldMask.toAbs e (galMask.gal K _ k') := take_gal e 0 k'
  rw [e',zpow_zero,mul_one,mul_inv_cancel,map_one] at r
  exact ⟨q,r⟩

end OAI.NumberTheory.Langlands.Reel
