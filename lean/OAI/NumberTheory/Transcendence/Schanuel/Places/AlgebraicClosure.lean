module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.ConicProfile
public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Obstruction
public import OAI.NumberTheory.Transcendence.Basic
import OAI.NumberTheory.Transcendence.Fields.TopAuto
import OAI.NumberTheory.Transcendence.Tensor.Flat.Compact
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Compact

/-!
# Extension to the algebraic closure

Compactness over number fields gives a single tight conic profile on the algebraic numbers. For
each integral tensor an embedding and an admissible price satisfy the lower bound.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places
namespace Coupling

open Tensor Tensor.Flat ThermalPrice Filter Topology

variable {X Y : Type}

@[expose] public section

structure TightConic (v : Profile) : Prop where
  tight : v.Tight
  conic : PeriodRelations.Score.Conic v

abbrev alpha := qbar.toSubfield
abbrev AdmissiblePrice (P : Thermal 1) (v : Profile) (σ : Arch) :=
  ProfileBound P v σ alpha

/-- Bridge target for nonzero tensor. -/
def due (v : Profile) (L L' : Layout Plane X) (x : X → ℂ) (r : ℝ) :=
  2 * ice v L' x - ice v L x + r

structure Seed (v : Profile) : Prop extends TightConic v where
  prices (σ : Arch) : ∃ P, AdmissiblePrice P v σ
  weak {X : Type} [Finite X] [Nonempty X] {L L' : Layout Plane X}
    {r : ℝ} (h : Move 1 L L' r) {x : X → ℂ} (hx : x ≠ 0)
    (integral : ∀ i, IsIntegral ℤ (x i)) :
    ∃ σ P, AdmissiblePrice P v σ ∧ due v L L' x r ≤ P.log L (σ ∘ x)

/-- Pointwise convergence on all nonempty finite tensor layouts. -/
def ProfileLimit {I : Type} (l : Filter I) (w : I → Profile) (v : Profile) : Prop :=
  ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → ℂ),
    Tendsto (fun i => (w i).ρ L x) l (𝓝 (v.ρ L x))

variable {I : Type} {l : Filter I} {w : I → Profile} {v : Profile}

lemma ice_pos_exp [Finite X] [Nonempty X] (v : Profile) (L : Layout Plane X)
    {x : X → ℂ} (hx : x ≠ 0) : 0 < v.ρ L x :=
  zero_lt_one.trans_le (v.one_le L hx)

lemma ProfileLimit.ice [Finite X] [Nonempty X] (h : ProfileLimit l w v)
    (L : Layout Plane X) (x : X → ℂ) :
    Tendsto (fun i => ThermalPrice.ice (w i) L x) l (𝓝 (ThermalPrice.ice v L x)) := by
  by_cases hx : x = 0
  · simp [hx,ThermalPrice.ice,Profile.zero,tendsto_const_nhds]
  exact (h L x).log (ice_pos_exp v L hx).ne'

lemma ProfileLimit.log [Finite X] [Nonempty X] (h : ProfileLimit l w v)
    (L : Layout Plane X) (x : X → ℂ) :
    Tendsto (fun i => (w i).log L x) l (𝓝 (v.log L x)) :=
  (h.ice L x).div_const _

lemma TightConic.stable (h : TightConic v) : Stable v := by
  intro X _ _ L x z
  by_cases hx : x = 0
  · simp [hx,v.zero]
  rw [← v.rpow_log _ hx, ← v.rpow_log L hx]
  congr 1
  simpa [add_comm] using PeriodRelations.Score.Conic.log_translate h.conic L x id z

lemma TightConic.compact (u : Ultrafilter I) (hw : ∀ i, TightConic (w i)) :
    ∃ v, TightConic v ∧ ProfileLimit u w v := by
  obtain ⟨v,_,h⟩ := Profile.compact u w (fun h => .of_forall fun i => (hw i).tight.good.tp h)
  have hc : ProfileLimit u w v := h
  refine ⟨v, ⟨?_,?_⟩, h⟩
  · intro a b
    exact tendsto_nhds_unique_of_eventuallyEq (hc.log _ _) tendsto_const_nhds
      (.of_forall fun i => (hw i).tight a b)
  · intro S X _ _ L x p q a b ha hb
    exact le_of_tendsto_of_tendsto (hc.log _ _)
      (((hc.log _ _).const_mul _).add ((hc.log _ _).const_mul _))
      (.of_forall fun i => (hw i).conic L x p q ha hb)

end

variable {I : Type} {l : Filter I} {w : I → Profile} {v : Profile}

lemma friendly_limit [l.NeBot] (hw : ProfileLimit l w v)
    {k : I → Subfield ℂ} (cov : ∀ z ∈ alpha, ∀ᶠ i in l, z ∈ k i)
    {g : I → Arch} {σ : Arch} (agr : ∀ z ∈ alpha, ∀ᶠ i in l, g i z = σ z)
    {p : I → Thermal 1} {P} (hp : Tendsto p l (𝓝 P))
    (hf : ∀ᶠ i in l, ProfileBound (p i) (w i) (g i) (k i)) : AdmissiblePrice P v σ := by
  rw [Thermal.tendsto_iff] at hp
  constructor
  · intro X _ _ L x hx
    refine le_of_tendsto_of_tendsto (hp L _) ((hw L x).mul_const _) ?_
    filter_upwards [hf, eventually_all.mpr (fun j => cov _ (hx j)),
      eventually_all.mpr (fun j => agr _ (hx j))] with i h hx' he
    rw [← show g i ∘ x = σ ∘ x from funext he]
    exact h.upper L hx'
  · intro X Y _ _ _ _ LX LY M hM b hop y
    refine le_of_tendsto_of_tendsto (hp LX _) (((hw _ _).mul_const _).mul (hp LY y)) ?_
    filter_upwards [hf,
      eventually_all.mpr (fun j => eventually_all.mpr (fun k => cov _ (hM j k))),
      eventually_all.mpr (fun j => eventually_all.mpr (fun k => agr _ (hM j k)))]
      with i h hM' he
    rw [← show M.map (g i) = M.map σ from Matrix.ext he] at hop ⊢
    exact h.kernel LX LY hM' hop y

lemma agree_lim (u : Ultrafilter I) (g : I → Arch) :
    ∃ σ : Arch, ∀ z ∈ alpha, ∀ᶠ i in u, g i z = σ z := by
  obtain ⟨σ, hσ⟩ := galRes_surjective (u.map (galRes ∘ g)).lim
  have lim : Tendsto (galRes ∘ g) u (𝓝 (galRes σ)) :=
    hσ.symm ▸ show Tendsto (galRes ∘ g) u _ from (u.map (galRes ∘ g)).le_nhds_lim
  refine ⟨σ, fun z hz => ?_⟩
  filter_upwards [tendsto_krull_iff.mp lim ⟨z,hz⟩ (Algebra.IsAlgebraic.isAlgebraic _)]
    with i hi
  simpa using congrArg Subtype.val hi

public lemma integral_mem {x : ℂ} (h : IsIntegral ℤ x) : x ∈ alpha :=
  mem_algebraicClosure_iff.mpr h.tower_top.isAlgebraic

structure FieldPrices (v : Profile) (k : Subfield ℂ) : Prop extends TightConic v where
  single (σ : Arch) : ∃ P : Thermal 1, ProfileBound P v σ k
  somePay {X : Type} [Finite X] [Nonempty X] {L L' : Layout Plane X}
    {r} (h : Move 1 L L' r) {x : X → ℂ} (hx : x ≠ 0)
    (integral : ∀ i, IsIntegral ℤ (x i)) (hk : ∀ i, x i ∈ k) :
    ∃ (σ : Arch) (P : Thermal 1), ProfileBound P v σ k ∧ due v L L' x r ≤ P.log L (σ ∘ x)

lemma seed_limit (u : Ultrafilter I) {k : I → Subfield ℂ}
    (h : ∀ i, FieldPrices (w i) (k i)) (cov : ∀ z ∈ alpha, ∀ᶠ i in u, z ∈ k i) :
    ∃ v, Seed v := by
  obtain ⟨v,hv,hw⟩ := TightConic.compact u (fun i => (h i).toTightConic)
  refine ⟨v,hv,fun σ => ?_, ?_⟩
  · choose p hp using fun i => (h i).single σ
    exact ⟨_, friendly_limit hw cov (g := fun _ => σ) (by simp)
      (p := p) (u.map p).le_nhds_lim (.of_forall hp)⟩
  intro X _ _ L L' r hm x hx ints
  have each i : ∃ (σ : Arch) (P : Thermal 1), ProfileBound P (w i) σ (k i) ∧
      ((∀ j, x j ∈ k i) → due (w i) L L' x r ≤ P.log L (σ ∘ x)) := by
    by_cases hxk : ∀ j, x j ∈ k i
    · obtain ⟨σ,P,hf,hp⟩ := (h i).somePay hm hx ints hxk
      exact ⟨σ,P,hf,fun _ => hp⟩
    · obtain ⟨P,hf⟩ := (h i).single 1
      exact ⟨1,P,hf,fun h => (hxk h).elim⟩
  choose g p hf pay using each
  obtain ⟨σ, agr⟩ := agree_lim u g
  let P := (u.map p).lim
  have hp : Tendsto p u (𝓝 P) := (u.map p).le_nhds_lim
  refine ⟨σ, P, friendly_limit hw cov agr hp (.of_forall hf),
    le_of_tendsto_of_tendsto
      ((((hw.ice L' x).const_mul 2).sub (hw.ice L x)).add_const r)
      (((Thermal.continuous_log 1 L (σ ∘ x)).tendsto _).comp hp) ?_⟩
  filter_upwards [eventually_all.mpr (fun j => agr _ (integral_mem (ints j))),
    eventually_all.mpr (fun j => cov _ (integral_mem (ints j)))] with i hi hi'
  change _ ≤ (p i).log L (σ ∘ x)
  rw [← show g i ∘ x = σ ∘ x from funext hi]
  exact pay i hi'

lemma offers_aux (k : Subfield ℂ) [NumberField k]
    (extend : ∀ f : k →+* ℂ, ∃ σ : Arch, ∀ z : k, σ z = f z)
    (hv : TightConic v) (hb : Bridge k v) : FieldPrices v k := by
  refine ⟨hv,fun σ => ?_, ?_⟩
  · obtain ⟨p,hp,_⟩ := hb zero_lt_one (Move.refl 1 (Layout.atom 0 Unit))
      1 one_ne_zero (fun _ => isIntegral_one)
    exact ⟨_,hp (σ.toAlgHom.toRingHom.comp k.subtype) σ (fun _ => rfl)⟩
  intro X _ _ L L' r hm x hx ints hxk
  let y i : k := ⟨_,hxk i⟩
  have hy : y ≠ 0 := fun h => hx (funext fun i => congrArg Subtype.val (congrFun h i))
  obtain ⟨p,hp,pay⟩ := hb zero_lt_one hm y hy (fun i =>
    (isIntegral_algebraMap_iff (B := ℂ)).mp (ints i))
  let F (f : k →+* ℂ) := (p f).log L (f ∘ y)
  have : Nonempty (k →+* ℂ) := ⟨k.subtype⟩
  obtain ⟨f,hf⟩ := Finite.exists_max F
  obtain ⟨σ,hσ⟩ := extend f
  refine ⟨σ,p f,hp f σ hσ, pay.trans ?_⟩
  rw [show σ ∘ x = f ∘ y from funext fun i => hσ (y i), div_le_iff₀' (by positivity)]
  simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ F _ (fun g _ => hf g)

public lemma I_mem : Complex.I ∈ alpha :=
  mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (by decide : 0 < 2)
    (by rw [Complex.I_sq]; exact isAlgebraic_one.neg))

open IntermediateField

lemma offers (src : TensorHeight.HeightObstruction) (pay : BridgeBound) (s : Finset alpha) :
    ∃ (k : Subfield ℂ) (v : Profile), FieldPrices v k ∧ (∀ z ∈ s, (z : ℂ) ∈ k) := by
  let T : Set ℂ := insert Complex.I (Subtype.val '' (s : Set alpha))
  have hT : T.Finite := (s.finite_toSet.image _).insert _
  let k := (adjoin ℚ T).toSubfield
  have : Fintype T := hT.fintype
  have alg : ∀ z ∈ T, IsIntegral ℚ z := fun z hz =>
    (mem_algebraicClosure_iff.mp (show z ∈ alpha by
      rcases hz with rfl|⟨x,_,rfl⟩
      · exact I_mem
      · exact x.property)).isIntegral
  have : FiniteDimensional ℚ k := finiteDimensional_adjoin alg
  have : NumberField k := .mk
  have hi : Complex.I ∈ k := subset_adjoin _ _ (Set.mem_insert ..)
  obtain ⟨v,ht,hc,hH⟩ := src k hi
  have hv : TightConic v := ⟨ht,hc⟩
  exact ⟨k,v, offers_aux k (fun f => Fields.exists_extend_adjoin hT f.toRatAlgHom)
    hv (pay k hi v ht hv.stable hH),
    fun z hz => subset_adjoin _ _ (Or.inr ⟨z,hz,rfl⟩)⟩

public theorem seed (src : TensorHeight.HeightObstruction) (pay : BridgeBound) : ∃ v, Seed v := by
  choose k w h cov using offers src pay
  refine seed_limit (Ultrafilter.of atTop) h ?_
  intro z hz
  let x : alpha := ⟨z,hz⟩
  exact Ultrafilter.of_le _ ((eventually_finset_mem_atTop x).mono fun s hs => cov s x hs)

end Coupling
end OAI.NumberTheory.Transcendence.Schanuel.Places
