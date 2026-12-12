module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ACCell
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.RealGeometry
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GeoSpec
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-! # Uniform integral crystalline periods on geometric systems -/

public section

open Matrix Filter

namespace OAI.NumberTheory.Transcendence

open Groups MumfordTate Deep Arith.Local

variable {K : IntermediateField ℚ ℂ}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : Sys K n} {Y : Sys K m}

namespace Groups.RSys

lemma IsHom.pp_inv_comm {f : Matrix m n ℂ} (hf : X.IsHom Y f) (p ι) :
    ((Y.pp p ι)⁻¹).val * X.dR Y f = f * ((X.pp p ι)⁻¹).val := by
  rw [← Matrix.mul_one (X.dR Y f), ← (X.pp p ι).mul_inv,
    ← Matrix.mul_assoc (X.dR Y f), hf.pp_comm,
    Matrix.mul_assoc _ f, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

lemma Subquotient.exists_pp_inv_sandwich (h : X.Subquotient Y) :
    ∃ L : Matrix n m ℚ, ∃ R : Matrix m n K, ∀ p ι,
      ((X.pp p ι)⁻¹).val =
      L.map (algebraMap ℚ ℂ) * (((Y.pp p ι)⁻¹).val * R.map (algebraMap K ℂ)) := by
  obtain ⟨_,Z,f,g,hf,hi,hg,hs⟩ := h
  obtain ⟨l,hl,e⟩ := hf.rat.exists_leftInverse hi
  obtain ⟨r,hr,e'⟩ := hg.rat_dR.exists_rightInverse ((msurj_dR ..).mpr hs)
  have hL : IsRationalPoint ℚ (g * l) := fun σ hσ => by
    rw [twist_matrix_mul, hg.rat σ hσ, hl σ hσ]
  have hR : IsRationalPoint K (Z.dR Y f * r) := fun σ hσ => by
    rw [twist_matrix_mul, hf.rat_dR σ hσ, hr σ hσ]
  obtain ⟨L,hL'⟩ := isRationalPoint_matrix_iff_range.mp hL
  obtain ⟨R,hR'⟩ := isRationalPoint_matrix_iff_range.mp hR
  refine ⟨L,R,fun p ι => ?_⟩
  rw [hL', hR', Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (Z.dR Y f), hf.pp_inv_comm,
    Matrix.mul_assoc f, ← Matrix.mul_assoc l, e, Matrix.one_mul, ← Matrix.mul_assoc,
    ← hg.pp_inv_comm, Matrix.mul_assoc, e', Matrix.mul_one]

/-- Inverse pp has entries in integral crystalline period ring at large primes. -/
@[expose] def ACInverse (X : Sys K n) : Prop :=
  ∀ᶠ p in cofinite, ∀ ι i j, (X.pp p ι)⁻¹ i j ∈ (ACBD p).map (pEmbed p ι)

lemma ACInverse.subquotient [NumberField K] (hy : Y.ACInverse) (h : X.Subquotient Y) :
    X.ACInverse := by
  have base (a : K) : ∀ᶠ p : Nat.Primes in cofinite, ∀ ι,
      algebraMap K ℂ a ∈ (ACBD p).map (pEmbed p ι) := by
    filter_upwards [ACBD.eventually_toBD_mem K a] with p hp ι
    exact ⟨_,hp ι,pEmbed_toBD ..⟩
  have rat (a : ℚ) : ∀ᶠ p : Nat.Primes in cofinite, ∀ ι,
      algebraMap ℚ ℂ a ∈ (ACBD p).map (pEmbed p ι) := by
    rw [IsScalarTower.algebraMap_apply ℚ K]
    exact base _
  obtain ⟨L,R,e⟩ := h.exists_pp_inv_sandwich
  unfold ACInverse at *
  filter_upwards [hy,
    eventually_all.mpr (fun i => eventually_all.mpr fun j => rat (L i j)),
    eventually_all.mpr (fun i => eventually_all.mpr fun j => base (R i j))]
    with p hp hl hr ι i j
  rw [e]
  exact sum_mem fun _ _ => mul_mem (hl ..) (sum_mem fun _ _ => mul_mem (hp ..) (hr ..))

lemma ACInverse.of_twist (a : ℤ)
    (hx : (X.tateTwist (tateSys.base bot_le) (-a)).ACInverse) (N : ℕ) (hN : a ≤ N) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι i j,
      pEmbed p ι (BD.t (tateCycloCp p ι)) ^ N * (X.pp p ι)⁻¹ i j ∈
        (ACBD p).map (pEmbed p ι) := by
  unfold ACInverse at hx
  filter_upwards [hx] with p hp ι i j
  have hh := hp ι i j
  let t := pEmbed p ι (BD.t (tateCycloCp p ι))
  let A := (ACBD p).map (pEmbed p ι)
  have ht : -t ≠ 0 := neg_ne_zero.mpr ((map_ne_zero _).mpr (BD.t_ne _))
  have hm : -t ∈ A := neg_mem ⟨_,ACBD.t_mem _,rfl⟩
  rw [tateTwist_pp, gl_smul_inv_val, _root_.zpow_neg, inv_inv,
    Units.val_zpow_eq_zpow_val, gl1_val, base_pp, tateSys_pp_apply,
    map_neg, Matrix.smul_apply, smul_eq_mul] at hh
  have hsub : (-t) ^ ((N : ℤ)-a) ∈ A := by
    lift ((N : ℤ)-a) to ℕ using (by omega) with d
    rw [zpow_natCast]
    exact pow_mem hm _
  have hprod := mul_mem hsub hh
  rw [← mul_assoc, ← zpow_add₀ ht, sub_add_cancel, zpow_natCast] at hprod
  change t ^ N * _ ∈ A
  rw [← neg_neg t, neg_pow, mul_assoc]
  exact mul_mem (pow_mem (neg_mem (one_mem _)) _) hprod

end Groups.RSys

namespace MumfordTate

open AlgebraicGeometry

lemma FrameRule.Natural.change_subquotient
    {I : Type*} {R : FrameRule K I} (hR : R.Natural)
    {k : Type} [Field k] {s : k →+* ℂ} (hs : LandsIn s K)
    {A : Cell (SchFT k)} {i : ℤ} (a : A.Frames s i n) (b : A.Frames s i m) :
    (R.obj a).Subquotient (R.obj b) := by
  apply RSys.Subquotient.of_mono (hR.change hs a b)
  refine Function.LeftInverse.injective (g := (((a.b.toMatrix b.b).map (algebraMap ℚ ℂ)).mulVec)) ?_
  intro v
  rw [mulVec_mulVec, ← Matrix.map_mul]
  rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self,
    Matrix.map_one _ (map_zero (algebraMap ℚ ℂ)) (map_one _), one_mulVec]

private lemma bound {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) :
    ∃ b, ∀ p : Nat.Primes, b < p.val → P p := by
  obtain ⟨b,hb⟩ := ((mem_cofinite.mp h).image (fun p => p.val)).bddAbove
  exact ⟨b,fun p hp => of_not_not fun hn => hp.not_ge (hb ⟨p,hn,rfl⟩)⟩

variable [SysTheory] [Spread.BasicFacts.{0}] [LogFam.EvalFacts]
  {pp : PP} [pp.Spec] [NumberField K]

theorem acInverse_proper (hh : pp.Honest)
    {A : Cell (SchFT ℚ)} (h : ∀ j, Smooth (A.X j).π ∧ IsProjective (A.X j).π)
    {s : ℚ →+* ℂ} {i : ℤ} (r : A.Frames s i n) :
    (r.sys pp K).ACInverse := by
  obtain ⟨_,b,hb⟩ := Cell.Frames.exists_ac_frames hh A h s i
  refine RSys.ACInverse.subquotient ?_
    ((sysRule_natural pp (nf_le_qbar K)).change_subquotient .rat r b)
  change (b.sys pp K).ACInverse
  unfold RSys.ACInverse
  filter_upwards [hb] with p hp ι a b'
  rw [Cell.Frames.sys_pp, Cell.Frames.pPeriodC, ← map_inv]
  exact ⟨_,hp ι a b',rfl⟩

variable [FrameRule.Reduction]

lemma Geometric.exists_acInverse (hh : pp.Honest) (hx : Geometric pp K X) :
    ∃ a : ℤ, (X.tateTwist (tateSys.base bot_le) (-a)).ACInverse := by
  obtain ⟨A,i,a,hA,_,r,hr⟩ := hx.proper_source
  have h := hr.tateTwist (tateSys.base bot_le) (-a)
  rw [RSys.tateTwist_tateTwist_neg] at h
  exact ⟨a,(acInverse_proper hh hA r).subquotient h⟩

theorem Geometric.acGood (hh : pp.Honest) (hx : Geometric pp K X) :
    JLift.ACGood X := by
  obtain ⟨a,ha⟩ := hx.exists_acInverse hh
  obtain ⟨b,hb⟩ := Geometric.exists_acInverse hh (.dual hx)
  let N := (max a b).toNat
  obtain ⟨B,hB⟩ := bound ((ha.of_twist a N (by omega)).and (hb.of_twist b N (by omega)))
  refine ⟨N,B,fun p hp ι => ⟨tateCycloCp p ι, fun j => ?_⟩⟩
  suffices pEmbed p ι (BD.t (tateCycloCp p ι) ^ N * glEntries (X.ppD p ι) j)
      ∈ (ACBD p).map (pEmbed p ι) by
    obtain ⟨x,hx',he⟩ := this
    rwa [← (pEmbed p ι).injective he]
  rw [map_mul, map_pow]
  rcases j with ⟨(_ | _),i,j⟩
  · rw [glEntries_false, hx.isDeRham.ppD_apply]
    have h := (hB p hp).2 ι j i
    rw [RSys.dual_pp, glDual_inv_val] at h
    exact h
  · rw [glEntries_true, hx.isDeRham.ppD_inv_apply]
    exact (hB p hp).1 ι i j

end MumfordTate
end OAI.NumberTheory.Transcendence
