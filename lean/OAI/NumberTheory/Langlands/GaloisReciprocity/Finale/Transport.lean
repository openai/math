module

public import OAI.NumberTheory.Langlands.MotionProjection
public import OAI.NumberTheory.Langlands.PrimeDefs
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
import OAI.NumberTheory.Langlands.PlacePt.PointRational
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# Helpers for descending finite motion coefficients to Galois
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Finale
open Set _root_.Filter
open scoped _root_.Topology

variable {A K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

/-- Locally constant readings descend along the component projection. -/
lemma locallyConstant_descend [ComponentArtin K] {a : TimeGroup K → A}
    (ha : IsLocallyConstant a) :
    ∃ b, IsLocallyConstant b ∧ ∀ x, b (TimeGroup.gal K x) = a x := by
  have h (x y : TimeGroup K) (e : TimeGroup.gal K x = TimeGroup.gal K y) : a x = a y := by
    let S := (univ : Set (Multiplicative ℝ)) ×ˢ connectedComponent (1 : K)
    have hs : IsPreconnected S :=
      (show IsPreconnected (univ : Set (Multiplicative ℝ)) from
        (isPreconnected_univ : IsPreconnected (univ : Set ℝ))).prod isPreconnected_connectedComponent
    have h1 : (1 : TimeGroup K) ∈ S := ⟨trivial, mem_connectedComponent⟩
    have h2 : x⁻¹ * y ∈ S := by
      refine ⟨trivial, ?_⟩
      change _ ∈ Subgroup.connectedComponentOfOne K
      rw [← ComponentArtin.ker_eq]
      change TimeGroup.gal K (x⁻¹ * y) = 1
      simp [e]
    have hc : Continuous (fun z => x * z) := continuous_const.mul continuous_id
    simpa using (ha.comp_continuous hc).apply_eq_of_isPreconnected hs h1 h2
  choose z hz using TimeGroup.gal_surjective K
  let b := a ∘ z
  have e x : b (TimeGroup.gal K x) = a x := h _ _ (hz _)
  refine ⟨b, ?_, e⟩
  intro s
  have q : Topology.IsQuotientMap (GalCompact.gal K) :=
    (GalCompact.gal K).continuous.isClosedMap.isQuotientMap
      (GalCompact.gal K).continuous (GalCompact.gal_surjective K)
  apply q.isOpen_preimage.mp
  have hb (k : K) : b (GalCompact.gal K k) = a (1,k) := e (1,k)
  simpa [Set.preimage, hb] using (ha.comp_continuous
    (continuous_const.prodMk continuous_id : Continuous fun k : K => ((1,k) : TimeGroup K))) s

variable [Stabilizers K] [StabProjection K]

lemma tangent_lift (v : FinPlace ℚ) (σ : AbsGal v.Comp) (n : ℤ)
    (d : (AbsGal.degree _ σ).toAdd = n) :
    ∃ (x : PlacePt K) (z : TimeGroup K), x.rational = .finite v ∧ z ∈ x.D ∧
      TimeGroup.gal K z = v.loc.galMap σ ∧ z.1.toAdd = n * logPrime v.p := by
  obtain ⟨w, wg, wd⟩ := LocalWeil.exists_lift_na σ n d
  let P := Prolong.std K (.id ℚ) (.finite v)
  obtain ⟨u, ug, ut⟩ := P.exists_toGal_time w
  let z := ZF.subtype K (.id ℚ) u
  refine ⟨_, z, P.place, u.2, ?_, ?_⟩
  · unfold z
    rw [← ZF.galMap_gal, ClosureHom.id_galMap_apply, ← P.galMap_toGal, ug, wg]
    rfl
  · change (P.time u).toAdd = _
    rw [ut]
    change (LocalWeil.ntime v.Comp w).toAdd = _
    rw [LocalWeil.ntime_apply_na, wd, FinPlace.resCard_comp, v.q_rat]
    rfl

lemma tangent_conj (v : FinPlace ℚ) (σ : AbsGal v.Comp) (n : ℤ)
    (d : (AbsGal.degree _ σ).toAdd = n) (g : AbsGal ℚ) :
    ∃ (x : PlacePt K) (z : TimeGroup K), x.rational = .finite v ∧ z ∈ x.D ∧
      TimeGroup.gal K z = g * v.loc.galMap σ * g⁻¹ ∧ z.1.toAdd = n * logPrime v.p := by
  obtain ⟨x,z,r,m,p,t⟩ := tangent_lift (K := K) v σ n d
  obtain ⟨u,rfl⟩ := TimeGroup.gal_surjective K g
  refine ⟨u • x, u * z * u⁻¹, (x.rational_smul u).trans r, ?_, by simp [p], ?_⟩
  · rw [PlacePt.mem_D, mul_smul, inv_smul_smul, mul_smul, (x.mem_D z).mp m]
  · change (u.1 * z.1 * u.1⁻¹).toAdd = _
    rwa [mul_comm u.1 z.1, mul_inv_cancel_right]

variable [PNT.FrobeniusDensity] {R : Type} {good : Set Nat.Primes}
  {c : Nat.Primes → ℤ → R}

lemma cyclic (cof : good ∈ Filter.cofinite)
    (f : AbsGal ℚ → R) (hf : IsLocallyConstant f)
    (reads : ∀ (v : FinPlace ℚ), v.p ∈ good → ∀ (σ : AbsGal v.Comp) (n : ℤ),
      (AbsGal.degree _ σ).toAdd = n → ∀ g, f (g * v.loc.galMap σ * g⁻¹) = c v.p n)
    (x y : AbsGal ℚ) : f (x*y) = f (y*x) := by
  let : TopologicalSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  have hg : {v : FinPlace ℚ | v.p ∈ good} ∈ degreeOne ℚ :=
    degreeOne_le_cofinite (FinPlace.ratEquiv.injective.tendsto_cofinite cof)
  have h : (fun z => f (x*z*x⁻¹)) = f := by
    apply Continuous.ext_on (PNT.FrobeniusDensity.dense_arithmetic hg)
      (hf.continuous.comp (by fun_prop)) hf.continuous
    rintro _ ⟨v,hv,g,rfl⟩
    have h1 : (AbsGal.degree _ (AbsGal.aFrob v.Comp)).toAdd = ((1 : ℤ) : ZHat) := by simp
    have p := reads v hv _ _ h1
    simpa [mul_assoc] using (p (x*g)).trans (p g).symm
  simpa [mul_assoc] using congrFun h (y*x)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Finale
