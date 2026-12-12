module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Good
import OAI.NumberTheory.Transcendence.Modularity.GalEC.Valuative
import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob
import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic
import OAI.NumberTheory.Transcendence.Shared.PadicMod
import OAI.NumberTheory.Transcendence.Modularity.EC.TateBasis

/-!
# Galois theory at good primes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open Function Filter Arith Arith.Local TateModule Module
open scoped Topology

/-- EC toolkit inputs. -/
structure FiniteInput : Prop where
  card {K : Type} [Field K] [IsAlgClosed K] (E : EC K) (n : ℕ)
      (hu : IsUnit (n : K)) : Nat.card (E.torsion n) = n ^ 2
  basis {K : Type} [Field K] [IsAlgClosed K] (E : EC K) (p : Nat.Primes)
      (hu : IsUnit (p.val : K)) :
    Nonempty (Basis (Fin 2) ℤ_[p] (E.Tate p))
  frob {k K : Type} [Field k] [Field K] [IsAlgClosed K]
      (E : EC k) (i : k →+* K) (p q : Nat.Primes)
      (hc : Nat.card k = q.val) (hn : q ≠ p)
      (g : K →+* K) (hg : ∀ x, g x = x ^ q.val)
      (h : (E.map i).map g = E.map i) :
    let A := (E.map i).mapToTate p g h
    LinearMap.trace ℤ_[p] _ A = (q.val : ℤ_[p]) + 1 - Nat.card E.Pt ∧
      LinearMap.det A = q.val
  hasse {k : Type} [Field k] (E : EC k) (q : Nat.Primes) (hc : Nat.card k = q.val) :
    ((q.val : ℤ) + 1 - Nat.card E.Pt)^2 ≤ 4 * q.val

namespace GoodProof

section
variable {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

structure Info (R : Type) where
  tr : R
  det : R
  isOne : Prop

def info (f : Module.End R M) : Info R :=
  ⟨LinearMap.trace R M f, LinearMap.det f, f = 1⟩

lemma info_eq (f : Module.End R M) (g : Module.End R N) (i : M →ₗ[R] N)
    (hi : Bijective i) (h : ∀ x, i (f x) = g (i x)) :
    info f = info g := by
  let e := LinearEquiv.ofBijective _ hi
  have hc : e.conj f = g := LinearMap.ext fun y => by
    change e (f (e.symm y)) = _
    rw [show ∀ x, e (f x) = g (e x) from h, e.apply_symm_apply]
  subst g
  unfold info
  rw [LinearMap.trace_conj', show LinearMap.det (e.conj f) = LinearMap.det f from LinearMap.det_conj f e]
  congr 1
  have he : e.conj 1 = 1 := LinearMap.ext e.apply_symm_apply
  exact propext (by rw [← he, e.conj.injective.eq_iff])

end

variable (T : FiniteInput)
include T

section
variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K]
    (p : Nat.Primes) (E : EC R) (i : R →+* K) {F : EC K}
    (e : E.map i = F)

lemma tate_bijective_of_card (hu : IsUnit (p.val : R))
    (hi : ∀ n : ℕ, IsUnit (n : R) → Injective (torMap n (E.mapPt i)))
    (hc : ∀ n : ℕ, IsUnit (n : R) → Nat.card (E.torsion n) = n ^ 2) :
    Bijective (E.mapToTate p i e) := by
  subst F
  refine induced_bijective_of_torMap (f := E.mapPt i) fun n => ?_
  have hu' : IsUnit ((↑(p.val ^ n) : R)) := by push_cast; exact hu.pow _
  have ct := T.card (E.map i) (p.val ^ n)
    (by rw [← map_natCast i]; exact hu'.map _)
  have : _root_.Finite ((E.map i).torsion (p.val ^ n)) :=
    Nat.finite_of_card_ne_zero (by rw [ct]; exact pow_ne_zero _ (pow_ne_zero _ p.2.ne_zero))
  exact (Nat.bijective_iff_injective_and_card _).mpr
    ⟨hi _ hu', (hc _ hu').trans ct.symm⟩

lemma tate_bijective_reduction [IsDomain R] [ValuationRing R]
    (L : Type) [Field L] [Algebra R L] [IsFractionRing R L] [IsAlgClosed L]
    [IsLocalHom i] (hu : IsUnit (p.val : R)) :
    Bijective (E.mapToTate p i e) := by
  refine tate_bijective_of_card T p E i e hu (fun n => torMap_injective_local E n i) fun n hn => ?_
  exact (Nat.card_congr (Equiv.ofBijective _ (torMap_bijective_of_mapPt E n
    (mapPt_bijective_valuation E L)))).trans
    (T.card _ _ (by rw [← map_natCast (algebraMap R L)]; exact hn.map _))

end

omit T in
lemma unit_charZero (p : Nat.Primes) (K : Type) [Field K] [CharZero K] : IsUnit (p.val : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)

variable {p q : Nat.Primes}

/-- Compatibility with restriction from global to local Galois. -/
lemma info_loc (E : EC ℚ) (p : Nat.Primes) (g : GQp q) :
    info (E.galTate p (loc q g)) =
      info ((E.map (algebraMap ℚ ℚ_[q])).galTate p g) := by
  let V := E.map (algebraMap ℚ qbar)
  have e : V.map (embed q) = (E.map (algebraMap ℚ ℚ_[q])).map (algebraMap ℚ_[q] (Qpbar q)) :=
    congrArg E.map (show (embed q).comp (algebraMap ℚ qbar) =
      (algebraMap ℚ_[q] (Qpbar q)).comp (algebraMap ℚ ℚ_[q]) from Subsingleton.elim ..)
  refine info_eq _ _ _ (tate_bijective_of_card T p V _ e (unit_charZero ..)
    (fun n _ => torMap_injective V n (embed q).injective) (T.card _)) fun x => ?_
  rw [galTate_def, galTate_def]
  apply mapToTate_sq
  exact comp_resQ _ _

open IsLocalRing

section
variable (M : EC ℤ_[q])

omit T

lemma card_residue (q : Nat.Primes) : Nat.card (ResidueField ℤ_[q]) = q.val :=
  (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _)

lemma unit_OBar (hne : q ≠ p) : IsUnit (p.val : OBar q) := by
  rw [← isUnit_map_iff (residue (OBar q)), map_natCast, isUnit_iff_ne_zero,
    Ne, CharP.cast_eq_zero_iff _ q.val, p.2.dvd_iff_eq q.2.ne_one]
  exact fun e => hne (Subtype.ext e.symm)

def galResField (g : GQp q) : kBar q ≃ₐ[ResidueField ℤ_[q]] kBar q where
  __ := MulSemiringAction.toRingAut _ _ g
  commutes' x := by
    obtain ⟨x,rfl⟩ := residue_surjective x
    change g • _ = _
    rw [ResidueField.algebraMap_residue, ← ResidueField.residue_smul, smul_algebraMap]

include T

/-- Compatibility of Galois actions on Tate modules under good reduction. -/
lemma info_residue (hne : q ≠ p) (g : GQp q) :
    info ((M.map (algebraMap ℤ_[q] ℚ_[q])).galTate p g) =
    info ((M.map (residue ℤ_[q])).galTate p (galResField g)) := by
  let V := M.map (algebraMap ℤ_[q] (OBar q))
  trans info (M.galTate p (MulSemiringAction.toAlgEquiv ℤ_[q] (OBar q) g))
  · have e : V.map (algebraMap (OBar q) (Qpbar q)) =
        (M.map (algebraMap ℤ_[q] ℚ_[q])).map (algebraMap ℚ_[q] (Qpbar q)) := rfl
    symm
    refine info_eq _ _ _ (mapToTate_bijective_valuation V _ p e) fun x => ?_
    rw [galTate_def, galTate_def]
    apply mapToTate_sq
    exact RingHom.ext fun _ => rfl
  · have e : V.map (residue (OBar q)) =
        (M.map (residue ℤ_[q])).map (algebraMap _ (kBar q)) :=
      congrArg M.map (show (residue (OBar q)).comp (algebraMap ℤ_[q] _) =
        (algebraMap _ (kBar q)).comp (residue ℤ_[q]) from
        RingHom.ext fun _ => (ResidueField.algebraMap_residue _).symm)
    refine info_eq _ _ _ (tate_bijective_reduction T p V _ e (Qpbar q) (unit_OBar hne)) fun x => ?_
    rw [galTate_def, galTate_def]
    apply mapToTate_sq
    exact RingHom.ext (ResidueField.residue_smul _ g)

lemma good_unram (hne : q ≠ p) (g : GQp q) (hg : g ∈ inertia q) :
    (info ((M.map (algebraMap ℤ_[q] ℚ_[q])).galTate p g)).isOne := by
  have : galResField g = 1 := AlgEquiv.ext (mem_inertia.mp hg)
  rw [info_residue T M hne, this, map_one]
  exact Eq.refl _

lemma good_Frob (hne : q ≠ p) :
    let v := info ((M.map (algebraMap ℤ_[q] ℚ_[q])).galTate p (Frob q))
    v.tr = M.modelTrace ∧ v.det = q.val := by
  rw [info_residue T M hne, galTate_def]
  dsimp only
  unfold modelTrace
  push_cast
  apply T.frob _ _ p q (card_residue q) hne
  intro x
  change Frob q • x = _
  simpa only [inv_inv] using (isGeoFrob_Frob q).inv_res x

lemma modelTrace_sq_le : M.modelTrace ^ 2 ≤ 4 * q.val :=
  T.hasse _ q (card_residue q)

end

variable {E : EC ℚ} (b : E.Frame p)

omit T in
lemma rho_continuous : Continuous (E.rho b) := by
  rw [GR.continuous_iff]
  intro i j
  have ht : Topology.IsEmbedding (fun x : ℤ_[p] => fun n => PadicInt.toZModPow n x) :=
    ((continuous_pi PadicInt.continuous_toZModPow).isClosedEmbedding
      (fun _ _ h => PadicInt.ext_of_toZModPow.mp (congrFun h))).isEmbedding
  apply ht.continuous_iff.mpr
  refine continuous_pi fun n => continuous_iff_continuousAt.mpr fun g =>
    tendsto_nhds_of_eventually_eq ?_
  obtain ⟨v,hv⟩ := ((b j).ev n).exists_rep
  have h : ∀ᶠ g' in 𝓝 g, ∀ k, g' (v k) = g (v k) :=
    eventually_all.mpr fun _ => eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic _) g
  filter_upwards [h] with g' hg'
  simp only [rho_val, LinearMap.toMatrix_apply]
  refine (ev_eq_iff b _ _ _).mp ?_ _
  rw [galTate_ev, galTate_ev]
  exact Pt.Rep.unique (hv.mapTo _ _) (by
    rw [show (g'.toRingHom ∘ v) = g.toRingHom ∘ v from funext hg']
    exact hv.mapTo _ _)

lemma gives (hne : q ≠ p) {M : EC ℤ_[q]} (hM : M.Gives E) :
    (((E.rho b).loc q).Unram ∧ (E.rho b).tr (FrobQ q) = E.a q) ∧
      (E.rho b).det (FrobQ q) = cycQ p (FrobQ q) := by
  have compat (g : GQp q) : info (E.galTate p (loc q g)) =
      info ((M.map (algebraMap ℤ_[q] ℚ_[q])).galTate p g) :=
    (info_loc T E p g).trans (by rw [show _ = _ from hM])
  refine ⟨⟨fun g hg => rho_eq_one E b _ ?_, ?_⟩, Units.ext ?_⟩
  · change (info _).isOne
    rw [compat]
    exact good_unram T M hne _ hg
  · rw [rho_tr, hM.a_eq]
    exact (congrArg Info.tr (compat _)).trans (good_Frob T M hne).1
  · rw [rho_det, cycQ_FrobQ hne]
    exact (congrArg Info.det (compat _)).trans (good_Frob T M hne).2

lemma det [FrobeniusDensity] :
    (E.rho b).det = cycQ p := by
  have h : ∀ᶠ q in cofinite, (E.rho b).det (FrobQ q) = cycQ p (FrobQ q) := by
    filter_upwards [eventually_cofinite_ne p, eventually_gives E] with q hne ⟨M,hM⟩
    exact (gives T b hne hM).2
  refine MonoidHom.ext fun g => Set.EqOn.closure ?_
    (GR.continuous_det (rho_continuous b)) (continuous_cycQ p) (dense_FrobQ _ h g)
  rintro _ ⟨q,g,hq,rfl⟩
  simp only [map_mul, map_inv, hq]
  rw [mul_right_comm, mul_inv_cancel, mul_right_comm ((cycQ p) g), mul_inv_cancel]

theorem assemblyStepGood [FrobeniusDensity] : GoodTheory where
  frame E p := T.basis _ p (unit_charZero ..)
  continuous := rho_continuous
  det b := det T b
  trace_loc {E p} b {q} g :=
    (rho_tr E b _).trans (congrArg Info.tr (info_loc T E p g))
  gives b hne _ hM := (gives T b hne hM).1
  hasse E q := by
    unfold a
    split
    · exact modelTrace_sq_le T _
    · simp

end GoodProof
end OAI.NumberTheory.Transcendence.Modularity.EC
