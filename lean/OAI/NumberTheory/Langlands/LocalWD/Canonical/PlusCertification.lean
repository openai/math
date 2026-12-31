module

public import OAI.NumberTheory.Langlands.LocalWD.Canonical.Certification
public import OAI.NumberTheory.Langlands.RawAPI
public import OAI.NumberTheory.Langlands.SplitAPI
public import OAI.NumberTheory.Langlands.LiftAPI
public import OAI.ArithmeticGeometry.Langlands.PlusSt.Splitting
import OAI.ArithmeticGeometry.Langlands.PlusSt.Construct
import OAI.NumberTheory.Langlands.LocalWD.PhiRing.Unramified

/-!
# Positive frame comparison
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Canonical

open ArithmeticGeometry.Langlands

open PlusSt LocalWeil WeilDegree Module FF PhiRing
open scoped Topology

variable [PeriodRings] [PeriodRingFacts] [PeriodMonodromy]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

section

local notation "E" => QpBar p

variable {X : FRep (QpBar p) (AbsGal K)}
  (b : Basis ι (QpBar p) X)
  (d : Basis ι (QpBar p) X.localWD)
  {j : ClosureHom ℚ_[p] K} (hj : Isometry j.base)

local notation "tM" => LinearMap.toMatrixAlgEquiv d
local notation "R" => tM X.localWD.N

include hj in
private theorem prepare
    (hX : X.LocalGeometric)
    (σ : LocalWeil K) (hσ : 0 < deg σ)
    (F : Matrix ι ι E)
    (hpw : F ^ (absResDegree K * (deg σ).toNat) = tM (X.localWD.r.ρ σ))
    (hrel : F * R = (p : E) • (R * F)) :
    IsUnit F ∧
    ∃ (Y Z : Matrix ι ι (St p E)) (H : OpenSubgroup (AbsGal K)), toGalois K σ ∈ H ∧
      Y * Z = 1 ∧
      PlusSt.Smooth (𝓝 1) j.galMap (X.toMatrix b) Y ∧
      (∀ g : H, (X.toMatrix b g).map (algebraMap _ _) *
        Y.map (gal p E (j.galMap g)) = Y) ∧
      Y.map (PlusSt.φ p E 1) * F.map (algebraMap _ _) = Y ∧
      Y.map (N p E) = Y * (R).map (algebraMap _ _) := by
  let a := absResDegree K * (deg σ).toNat
  have ha : 0 < a := Nat.mul_pos (absResDegree_pos K) (Int.pos_iff_toNat_pos.mp hσ)
  have hd : weight σ = a := by rw [weight, Nat.cast_mul, Int.toNat_of_nonneg hσ.le, mul_comm]
  let f := (tM).symm F
  have e : tM f = F := (tM).apply_symm_apply F
  have he : f ^ a = X.localWD.r.ρ σ := (tM).injective (by rw [map_pow, e]; exact hpw)
  obtain ⟨_, _, h0⟩ := specializes_of_frame b d (p_frame hX hj)
  obtain ⟨Y, hy, h⟩ := h0.strip σ ha hd f he ((tM).injective (by
    rw [P.prime_eq hj, map_mul, map_smul, map_mul, e]; exact hrel))
  let H : Subgroup (AbsGal K) := {
    carrier := {g | (P.model hj).act b g Y = Y}
    one_mem' := by simp [act_one]
    mul_mem' := by
      simp only [Set.mem_ofPred_eq]
      intro g g' hg hg'
      rw [act_mul, hg', hg]
    inv_mem' := by
      simp only [Set.mem_ofPred_eq]
      intro g hg
      nth_rw 1 [← hg]
      rw [← act_mul, inv_mul_cancel, act_one] }
  obtain ⟨Z, hz⟩ := hy.unit.exists_right_inv
  rw [← e]
  refine ⟨h.unit.map tM, Y, Z, ⟨H, H.isOpen_of_mem_nhds (g := 1) hy.period⟩,
    h.act_eq_self σ hd he, hz, hy.period, fun g => g.property, ?_, ?_⟩
  · unfold PlusSt.φ
    rw [zpow_one]
    exact h.phi
  · exact hy.mul_N.symm.trans (congrArg (Y * ·) h.N_eq)

include hj in
private theorem prepare_any (hX : X.LocalGeometric) (σ : LocalWeil K) (hσ : 0 < deg σ) :
    ∃ (F R₀ : Matrix ι ι E) (Y Z : Matrix ι ι (St p E)) (H : OpenSubgroup (AbsGal K)),
      IsUnit F ∧ IsNilpotent R₀ ∧
      R₀ * F = (p : ℚ_[p]) • (F * R₀) ∧
      Y * Z = 1 ∧
      PlusSt.Smooth (𝓝 1) j.galMap.toMonoidHom (X.toMatrix b) Y ∧
      toGalois K σ ∈ H ∧
      (∀ g : H, (X.toMatrix b g).map (algebraMap _ _) *
        Y.map (gal p E (j.galMap g)) = Y) ∧
      Y.map (PlusSt.φ p E 1) = Y * F.map (algebraMap _ _) ∧
      Y.map (N p E) = Y * R₀.map (algebraMap _ _) := by
  obtain ⟨frame⟩ := p_frame hX hj
  let d : Basis ι E X.localWD := b.map (LinearEquiv.ofFinrankEq _ _ frame.dim.symm)
  let e := LinearMap.toMatrixAlgEquiv d
  let R₀ := e X.localWD.N
  obtain ⟨f, hpow, hrel, -⟩ := X.localWD.exists_frobRoot (P.prime_eq hj) σ hσ
  have hr : e f * R₀ = (p : E) • (R₀ * e f) := by
    unfold R₀
    rw [← map_mul, hrel, map_smul, map_mul]
  obtain ⟨hu, Y, Z, H, hσ', hz, hy, hg, hp, hn⟩ :=
    prepare b d hj hX σ hσ (e f) (by rw [← map_pow, hpow]) hr
  obtain ⟨F, hF⟩ := hu.exists_right_inv
  refine ⟨F, R₀, Y, Z, H, IsUnit.of_mul_eq_one_right _ hF, X.localWD.nilpotent.map e,
    ?_, hz, hy, hσ', hg, ?_, hn⟩
  · apply hu.mul_left_cancel
    rw [← mul_assoc, hr, smul_mul_assoc, mul_assoc, hF, mul_one,
      mul_smul_comm, ← mul_assoc, hF, one_mul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  · nth_rw 2 [← hp]
    rw [mul_assoc, ← Matrix.map_mul, hF, Matrix.map_one _ (map_zero _) (map_one _), mul_one]

include hj in
public theorem getChosen (hX : X.LocalGeometric) (σ : LocalWeil K) (hσ : 0 < deg σ) :
    ∃ H : OpenSubgroup (AbsGal K), toGalois K σ ∈ H ∧
      ∀ H' : Subgroup (AbsGal K), H' ≤ H.toSubgroup →
        (X.comp H'.subtype).StAdmissible (j.galMap.toMonoidHom.comp H'.subtype) := by
  let b := finBasis E X
  obtain ⟨_, _, Y, Z, H, -, -, -, hz, -, hσ', hg, -⟩ := prepare_any b hj hX σ hσ
  refine ⟨H, hσ', fun H' h => ?_⟩
  have hu : IsUnit Y := IsUnit.of_mul_eq_one_right _ (mul_eq_one_comm.mp hz)
  exact FRep.admissible_of_matrix _ _ b hu
    fun g => hg ⟨g, h g.property⟩

end

variable [GeoLiftAPI] [Theory] [Theta] [PeriodRealization] [TLaws] [Divisors] [Sen.TateH0]

public theorem getRaw : LocalWDRawAPI := by
  constructor
  intro p _ K _ _ _ X hX ι _ _ b d w ht j hj σ hσ F hpw hrel
  let i := j.galMap.toMonoidHom
  have ha : X.DRAdmissible i := ((GeoLiftAPI.localGeometric_iff j hj).mp hX).2
  have hi : IsOpen (Set.range i) := (P.gal_open hj).isOpen_range
  have hl : 𝓝 1 ≤ (𝓝 1).map i := by
    have h := (P.gal_open hj).nhds_le 1
    rw [map_one] at h; exact h
  have ht' (τ) (n) (hn : n ∈ X.htLabels i τ) : n ∈ Set.Icc 0 (w : ℤ) := by
    obtain ⟨t, rfl⟩ := (j.labelEquiv hj).surjective τ
    apply ht t
    rw [GeoLiftAPI.localHT_eq hX j hj]
    exact hn
  have h1 := (ha.DdRFil_full hi (-w)).mpr fun τ n hn => by simpa using (ht' τ n hn).2
  have h2 := (ha.DdRFil_bot hi (1-0)).mpr fun τ n hn => lt_of_lt_of_le (by decide) (ht' τ n hn).1
  obtain ⟨-, Y, Z, H, hσ', hz, hy, hg, hp, hn⟩ := prepare b d hj hX σ hσ F hpw hrel
  obtain ⟨U, hu⟩ := hy.regular w fun _ h => h.bound ha hi hl h1.ge
  obtain ⟨V, hv⟩ := (hy.inv hz).positive fun _ h => h.bound ha hi hl h2
  exact ⟨H, hσ', raw_of_lifts hz hp hn hg hu hv⟩

public theorem getSplit : SplitFrameAPI := by
  constructor
  intro p _ X hX ι _ _ b τ w h ht
  let j := ClosureHom.id ℚ_[p]
  have hj : Isometry j.base := isometry_id
  have he : j.galMap.toMonoidHom = gid p := MonoidHom.ext ClosureHom.id_galMap_apply
  have ha := ((GeoLiftAPI.localGeometric_iff j hj).mp hX).2
  have hl : ∃ t, X.localHT τ = X.htLabels j.galMap.toMonoidHom t :=
    ⟨_, GeoLiftAPI.localHT_eq hX j hj τ⟩
  obtain ⟨F, R, Y, Z, _, hF, hR, hrel, hz, hy, -, -, hp, hn⟩ :=
    prepare_any b hj hX (frob _) (by simp)
  rw [he] at ha hl hy
  obtain ⟨t, e⟩ := hl
  obtain ⟨c, hf⟩ := fitted_of_labels b ha (e.symm.trans ht)
  have h1 := fitted_full hf (n := 0) (fun i => Int.natCast_nonneg _)
  have h2 := fitted_bot hf (n := 1 - -w) (fun i => by have := (h i).isLt; omega)
  obtain ⟨U, hu⟩ := hy.positive fun _ hs => hs.bound ha gid_open gid_filter h1
  obtain ⟨V, hv⟩ := (hy.inv hz).regular w fun _ hs => hs.bound ha gid_open gid_filter h2
  obtain ⟨P, Q, hPQ, hc, hr⟩ := hy.split hz ha hf
  exact split_of_lifts hz hF hR hrel hp hn hy hu hv hPQ hc hr

end OAI.NumberTheory.Langlands.LocalWD.Canonical
