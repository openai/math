module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column.Lower
import OAI.NumberTheory.Langlands.TensorFourier
import OAI.NumberTheory.Langlands.IsLocalSB.SB
import OAI.NumberTheory.Langlands.UltraSB
import OAI.NumberTheory.Langlands.GlobalCharacterTheory
import OAI.NumberTheory.Langlands.AddCharacter.GlobalCharacterProduct
import OAI.NumberTheory.Langlands.AddCharacter.FourierInversion
import OAI.NumberTheory.Langlands.AdeleFourierBasic
import OAI.NumberTheory.Langlands.RestrictedProduct.Topology
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.MetricSpace.Ultra.Pi
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Bandlimited wave row

Given any adelic vector nonzero at exceptional finite places we can choose a pure
Schwartz row with value 1 there, vanishing near zero at those places, with compactly
supported Fourier transform. Also, modulation by adelic vectors preserves pure
Schwartz rows.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column

open Langlands

open Filter _root_.MeasureTheory _root_.NumberField Topology Langlands.MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {S : Finset (FinPlace F)}
  {ψ : AddCharacter (Adele F)}

local notation "G" => MGL n (Adele F)
local notation "A" => Fin n → Adele F

open Langlands.Adele Function Set

section Local
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [MeasurableSpace K] [BorelSpace K]
  {χ : AddCharacter K}

local notation "V" => Fin n → K

lemma ft_sub (f : V → ℂ) (y x : V) :
    χ.fourierVec (fun z => f (z - y)) x = (χ (y ⬝ᵥ x) : ℂ) * χ.fourierVec f x := by
  unfold AddCharacter.fourierVec AddCharacter.fourierVecWith
  rw [← integral_add_left_eq_self _ y, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  beta_reduce
  rw [add_dotProduct, AddCharacter.map_add]
  simp [mul_assoc]

lemma sb_mod (hc : χ ≠ 1) {f : V → ℂ} (hf : IsLocalSB f) (y : V) :
    IsLocalSB (fun z => f z * (χ (z ⬝ᵥ y) : ℂ)) := by
  have h := AddCharacter.fourierVec_sb hc ((AddCharacter.fourierVec_sb hc hf).comp_sub (-y))
  let e : (Fin n → K) ≃ₜ+ (Fin n → K) := ⟨AddEquiv.neg _, continuous_neg, continuous_neg⟩
  have h := h.comp e
  convert h using 1
  funext z
  rw [comp_apply, show e z = -z from rfl]
  rw [ft_sub, AddCharacter.fourierVec_twice hc hf]
  simp [dotProduct_comm, mul_comm]

lemma arch_hit [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
    (hc : χ ≠ 1) (x : V) :
    ∃ f : V → ℂ, IsLocalSB f ∧ f x = 1 ∧ HasCompactSupport (χ.fourierVec f) := by
  obtain ⟨g, -, hgc, hgd, -, hg⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (univ_mem (f := 𝓝 (0 : V)))
  let r := Complex.ofReal ∘ g
  have hr : HasCompactSupport r := hgc.comp_left Complex.ofReal_zero
  have hs : IsLocalSB r := isLocalSB_iff_of_real.mpr
    ⟨hr.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hgd), rfl⟩
  have : ∃ z, χ.fourierVec r z ≠ 0 := by
    by_contra! hn
    have h : χ.fourierVec r = 0 := funext hn
    have he := AddCharacter.fourierVec_twice hc hs 0
    rw [h, AddCharacter.fourierVec_zero_fun] at he
    simp [r, hg] at he
  obtain ⟨z, hz⟩ := this
  refine ⟨_, ((AddCharacter.fourierVec_sb hc hs).comp_sub (x - z)).smul (χ.fourierVec r z)⁻¹,
    by simp [hz], ?_⟩
  rw [AddCharacter.fourierVec_smul]
  refine HasCompactSupport.of_support_subset_isCompact (hr.image continuous_neg) ?_
  intro y hy
  refine ⟨-y, subset_tsupport r ?_, neg_neg _⟩
  intro h
  exact hy (by simp [ft_sub, AddCharacter.fourierVec_twice hc hs, h])

end Local

lemma local_hit (hψ : ψ.IsGlobal) (x : A)
    (hx : ∀ v ∈ S, vec v.toPlace x ≠ 0) :
    ∃ r : WaveRow n S, tensor r.Φ x = 1 ∧
      ∀ v, HasCompactSupport ((ψ.loc v).fourierVec (r.Φ v)) := by
  classical
  let T := FinPlace.toPlace '' (S : Set (FinPlace F))
  let ok (v : Place F) (f : (Fin n → v.Comp) → ℂ) : Prop :=
    IsLocalSB f ∧ f (vec v x) = 1 ∧ (v ∈ T → f =ᶠ[𝓝 0] 0) ∧
    HasCompactSupport ((ψ.loc v).fourierVec f)
  let box (v : Place F) := Set.pi univ (fun _ : Fin n => (v.ring : Set v.Comp))
  let std v : (Fin n → (v : Place F).Comp) → ℂ := (box v).indicator 1
  have hex : ∀ v, ∃ f, ok v f := by
    rintro (v | v)
    · have hy : v.toPlace ∈ T → vec v.toPlace x ≠ 0 := by
        rintro ⟨w, hw, h⟩
        rw [← h]
        exact hx w hw
      obtain ⟨ε, hp, he⟩ : ∃ ε, 0 < ε ∧
          (v.toPlace ∈ T → 0 ∉ Metric.closedBall (vec v.toPlace x) ε) := by
        by_cases ht : v.toPlace ∈ T
        · obtain ⟨_, hp, h⟩ := exists_between (dist_pos.mpr (hy ht).symm)
          exact ⟨_, hp, fun _ => h.not_ge⟩
        · exact ⟨1, by norm_num, fun hv => (ht hv).elim⟩
      have hs := IsLocalSB.indicator
        (IsUltrametricDist.isOpen_closedBall (vec v.toPlace x) hp.ne')
        (isCompact_closedBall _ _) 1
      refine ⟨_, hs, indicator_of_mem (Metric.mem_closedBall_self hp.le) _, ?_,
        (AddCharacter.fourierVec_sb (hψ.loc_ne_one _) hs).compactSupport⟩
      intro ht
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds (he ht)] with z hz
      exact indicator_of_notMem hz _
    · obtain ⟨f, hs, he, hc⟩ := arch_hit (hψ.loc_ne_one v.toPlace) (vec _ x)
      refine ⟨f, hs, he, ?_, hc⟩
      rintro ⟨w, _, h⟩
      cases h
  have hae : ∀ᶠ v in cofinite, ok v (std v) := by
    have ht : ∀ᶠ v in cofinite, v ∉ T := by
      change Tᶜ ∈ cofinite
      simpa [mem_cofinite] using S.finite_toSet.image FinPlace.toPlace
    rw [Place.eventually_iff_finite]
    filter_upwards [Place.eventually_iff_finite.mp ht,
      Place.eventually_iff_finite.mp Place.eventually_isCompact_ring,
      Place.eventually_iff_finite.mp (eventually_vec x)] with v hv hc hx
    have hs : IsLocalSB (std v.toPlace) := IsLocalSB.indicator
      (isOpen_set_pi finite_univ fun _ _ => Place.isOpen_ring _) (isCompact_univ_pi fun _ => hc) 1
    exact ⟨hs, indicator_of_mem (show vec _ x ∈ box v.toPlace from fun i _ => hx i) 1, fun h => (hv h).elim,
      (AddCharacter.fourierVec_sb (hψ.loc_ne_one _) hs).compactSupport⟩
  choose f₀ hf₀ using hex
  let f v := if ok v (std v) then std v else f₀ v
  have h v : ok v (f v) := by dsimp [f]; split <;> [assumption; exact hf₀ v]
  refine ⟨⟨f, ⟨fun v => (h v).1, ?_⟩, fun v hv => (h _).2.2.1 ⟨v, hv, rfl⟩⟩, ?_,
    fun v => (h v).2.2.2⟩
  · filter_upwards [hae] with v hv
    rw [show f v = std v from ite_eq_left hv]
    simp [std, box, Set.pi]
  · change tensor f x = 1
    have he v := (h v).2.1
    simp [tensor, he]

lemma tensor_compact {f : (v : Place F) → (Fin n → v.Comp) → ℂ} (hf : IsPureSB f)
    (hc : ∀ v, HasCompactSupport (f v)) : HasCompactSupport (tensor f) := by
  let box (i : Fin n) : Set (Adele F) :=
    {x | ∀ v, x v ∈ (fun z => z i) '' tsupport (f v)}
  have he (v : Place F) i : Continuous (fun z : Fin n → v.Comp => z i) := continuous_apply _
  have hb (i) : IsCompact (box i) := by
    refine RestrictedProduct.isCompact_box (fun v => (hc v).image (he v i)) ?_
    filter_upwards [hf.standard, Place.eventually_isCompact_ring] with v hv hr
    rintro _ ⟨z, hz, rfl⟩
    have hcl : IsClosed {z : Fin n → v.Comp | z i ∈ v.ring} :=
      hr.isClosed.preimage (he v i)
    refine closure_minimal ?_ hcl hz
    rw [hv]
    exact fun _ hx => (support_indicator_subset hx) i
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi hb) ?_
  intro x hx i _ v
  refine ⟨vec v x, subset_tsupport _ ?_, rfl⟩
  intro h
  apply hx
  rw [tensor]
  exact tprod_of_exists_eq_zero ⟨v, h⟩

public theorem hit_row (hψ : ψ.IsGlobal) (x : A)
    (hx : ∀ v ∈ S, vec v.toPlace x ≠ 0) :
    ∃ r : WaveRow n S, tensor r.Φ x = 1 ∧
      HasCompactSupport (ψ.fourierGlobalVec (tensor r.Φ)) := by
  obtain ⟨r, he, hc⟩ := local_hit hψ x hx
  refine ⟨r, he, ?_⟩
  rw [r.sb.fourierGlobalVec hψ]
  exact tensor_compact (r.sb.fourier hψ) hc

public theorem mod_row (hψ : ψ.IsGlobal) (r : WaveRow n S) (y : A) :
    ∃ r' : WaveRow n S, tensor r'.Φ = modulate ψ (tensor r.Φ) y := by
  let f v z := r.Φ v z * (ψ.loc v (z ⬝ᵥ vec v y) : ℂ)
  refine ⟨⟨f, ⟨fun v => sb_mod (hψ.loc_ne_one _) (r.sb.isLocalSB v) _, ?_⟩, ?_⟩, ?_⟩
  · filter_upwards [ψ.eventually_loc, eventually_vec y, r.sb.standard] with v h hy he
    funext z
    dsimp [f]
    rw [he]
    by_cases hz : ∀ i, z i ∈ v.ring
    · rw [h (z ⬝ᵥ vec v y) (v.ring.sum_mem (fun i _ => v.ring.mul_mem (hz i) (hy i)))]
      simp
    · simp [hz]
  · intro v hv
    filter_upwards [r.vanishes v hv] with z hz
    simp [f, hz]
  · funext x
    have h := (ψ.hasProd_loc (x ⬝ᵥ y)).map Circle.coeHom continuous_subtype_val
    have hh := ((r.sb.multipliable x).hasProd.mul h).tprod_eq
    refine (tprod_congr (fun v => ?_)).trans hh
    have he : Adele.eval v (x ⬝ᵥ y) = vec v x ⬝ᵥ vec v y := by
      simp [dotProduct]
    change f v _ = _ * Circle.coeHom (ψ.loc v (Adele.eval v (x ⬝ᵥ y)))
    rw [he]
    rfl

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column
