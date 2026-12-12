module

public import OAI.NumberTheory.Transcendence.Arith.CentralLift.Climb
public import OAI.NumberTheory.Transcendence.Arith.Relative
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Arith.CFT.HasseSpec
import OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
import OAI.NumberTheory.Transcendence.Arith.CFT.FieldLocal
import OAI.NumberTheory.Transcendence.Arith.Place.LocalGlobal
import OAI.NumberTheory.Transcendence.Arith.Place.BaseField

/-!
# Hasse norm as absolute NormLaw
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CentralLift

open Local Place Subgroup Topology
open CFT.Kummer (localMap)

variable {p ℓ : ℕ} [Fact ℓ.Prime]
variable {E : Type*} [Group E]

def decomp (π : E →* GQ) (ι : qbar →+* Qpbar ℓ) : Subgroup E :=
  (resQ ι).range.comap π

def Decomp (π : E →* GQ) (D : Subgroup E) : Prop :=
  ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (ι : qbar →+* Qpbar ℓ), D = decomp π ι

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

private lemma prod_range {G M : Type*} [Group G] [Fintype G] [CommMonoid M]
    {σ : G} (ho : orderOf σ = p) (hc : Nat.card G = p) (f : G → M) :
    ∏ i ∈ Finset.range p, f (σ^i) = ∏ g, f g := by
  classical
  have hi : Set.InjOn (fun i => σ^i) ↑(Finset.range p) := by
    simpa [ho] using (pow_injOn_Iio_orderOf (x := σ))
  have him : (Finset.range p).image (fun i => σ^i) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_image_of_injOn hi, Finset.card_range, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hc])
  rw [←him,Finset.prod_image hi]

private lemma nrm_val (g : GQ) (p : ℕ) (a : qbarˣ) :
    (nrm g p a : qbar) = ∏ i ∈ Finset.range p, (g^i) a := by
  simp only [nrm_apply,Units.coe_prod,spin_val]

private lemma mapAct (ι : qbar →+* Qpbar ℓ) (σ : GQp ℓ) (τ : L →+* L)
    (hw : (finPlace L ι).place.comap τ = (finPlace L ι).place)
    (he : ∀ x, inclAlg L (τ x) = resQ ι σ (inclAlg L x)) (x) :
    localMap L ι (Place.map τ hw x) = σ (localMap L ι x) := by
  have hc : Continuous (localMap L ι) :=
    (AddMonoidHomClass.isometry_of_norm _ (CFT.Kummer.norm_localMap (K := L) ι)).continuous
  refine (finPlace L ι).place.denseRange_algebraMap.induction_on x
    (isClosed_eq (hc.comp (continuous_map τ hw))
      (((isometry_smul (Qpbar ℓ) σ).continuous).comp hc)) (fun y => ?_)
  change localMap L ι (Place.map τ hw _) = σ (localMap L ι _)
  rw [Place.map_algebraMap,CFT.Kummer.localMap_algebra,CFT.Kummer.localMap_algebra]
  exact (congrArg ι (he y)).trans (resQ_apply ..)

section

variable (h : K ≤ L) [(GKrel K L).Normal]

private lemma local_test (hp : p.Prime)
    (g : GK K)
    (ho : orderOf (restrictRel h g) = p)
    (hc : letI := incAlg h; Nat.card Gal(L/K) = p)
    (r : Kˣ)
    (ι : qbar →+* Qpbar ℓ)
    (test : ∀ d ∈ decompAt K ι, g⁻¹ * d ∈ GKrel K L →
      ∃ a : qbarˣ,
        (∀ s : localGal L ι, spin (resQ ι s) a = a) ∧
        (nrm (d : GQ) p a : qbar) = inclAlg K r)
    (v : Place K) (hw : (finPlace L ι).place.comap (inc h) = v) :
    v.algebraUnits r ∈ (Place.normMap hw).range := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  change Nat.card Gal(L/K) = p at hc
  have : Fact (Nat.card Gal(L/K)).Prime := ⟨hc.symm ▸ hp⟩
  let w := (finPlace L ι).place
  let D := MulAction.stabilizer Gal(L/K) w
  rcases D.eq_bot_or_eq_top_of_prime_card with trivial|full
  · have deg : w.relDeg (inc h) = 1 := by
      change w.relDeg (algebraMap K L) = 1
      unfold D at trivial
      rw [←card_stabilizer,trivial,card_bot]
    exact ⟨mapUnits hw (v.algebraUnits r), by rw [normMap_mapUnits,deg,pow_one]⟩
  let t : D := ⟨restrictRel h g, by rw [full]; exact mem_top _⟩
  have tm : t.val ∈ (decompAt K ι).map (restrictRel h) := by
    rw [map_restrictRel_decompAt]
    exact t.prop
  obtain ⟨_,⟨σ,rfl⟩,ht⟩ := tm
  obtain ⟨a,af,an⟩ := test (resK K ι σ) ⟨σ,rfl⟩ (by
    rw [←ker_restrictRel h,MonoidHom.mem_ker,map_mul,map_inv,ht]
    exact inv_mul_cancel _)
  have am : ι a ∈ localField L ι := (mem_localField L ι).mpr fun s hs => by
    rw [←resQ_apply]
    exact congrArg ι (congrArg Units.val (af ⟨s,hs⟩))
  obtain ⟨b,hb⟩ := (Local.completionEquiv L ι).surjective ⟨_,am⟩
  have bm : localMap L ι b = ι a := congrArg Subtype.val hb
  have bn : b ≠ 0 := (map_ne_zero (localMap L ι)).mp (by rw [bm]; exact (map_ne_zero ι).mpr a.ne_zero)
  let y := Units.mk0 b bn
  refine ⟨y,mapUnits_injective hw ?_⟩
  change (finPlace L ι).place.comap (algebraMap K L) = v at hw
  erw [mapUnits_normMap, mapUnits_algebraUnits]
  apply Units.ext
  rw [Units.coe_prod]
  have ot : orderOf t = p := by rw [← Subgroup.orderOf_coe]; exact ho
  have cd : Nat.card D = p := by rw [full, card_top]; exact hc
  classical
  refine (prod_range ot cd _).symm.trans ?_
  apply (localMap L ι).injective
  rw [map_prod,coe_algebraUnits,CFT.Kummer.localMap_algebra]
  change _ = ι (inclAlg K r)
  rw [←an,nrm_val,map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  erw [coe_mapUnits,mapAct ι ((σ : GQp ℓ)^i)]
  · rw [show localMap L ι y.val = ι a from bm, ←resQ_apply,map_pow]
    rfl
  · intro x
    have v : (t^i).val = restrictRel h (resK K ι (σ^i)) := by rw [map_pow,map_pow,ht]; rfl
    exact (congrArg (fun τ : Gal(L/K) => inclAlg L (τ x)) v).trans
      (inclAlg_restrictRel ..)

private lemma cyclic (hp : p.Prime) (hass : CFT.HasseNorm)
    (hi : Complex.I ∈ K)
    (g : GK K)
    (ho : orderOf (restrictRel h g) = p)
    (gen : zpowers (restrictRel h g) = ⊤)
    (r : qbarˣ) (hr : ∀ σ ∈ GK K, spin σ r = r)
    (test : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ),
      ∀ d ∈ decompAt K ι, g⁻¹ * d ∈ GKrel K L →
        ∃ a, (∀ s : localGal L ι, spin (resQ ι s) a = a) ∧ nrm (d : GQ) p a = r) :
    ∃ a, (∀ σ ∈ GK L, spin σ a = a) ∧ nrm (g : GQ) p a = r := by
  let := incAlg h
  have : IsGalois K L := galoisRel h
  have : IsCyclic Gal(L/K) := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_,gen⟩
  have card : Nat.card Gal(L/K) = p := by
    rw [← card_top,←gen,Nat.card_zpowers,ho]
  obtain ⟨x,hx⟩ : ∃ x : Kˣ, inclAlg K x = r := by
    let x : K := ⟨(r.val : ℂ),(forall_GK_apply_eq_iff K).mp fun σ h => congrArg Units.val (hr σ h)⟩
    have ne : x ≠ 0 := (map_ne_zero (inclAlg K)).mp r.ne_zero
    exact ⟨Units.mk0 x ne,rfl⟩
  obtain ⟨a,na⟩ := (hass K L x).mpr (by
    intro v w hw
    cases w with
    | inf w =>
      refine ⟨mapUnits hw (v.algebraUnits x), ?_⟩
      rw [normMap_mapUnits, Infinity.relDeg_inf (Place.comap_inf ..), ite_eq_right, pow_one]
      rintro ⟨re,_⟩
      let j := NumberField.InfinitePlace.embedding_of_isReal re
      let i : K := ⟨_,hi⟩
      have h := sq_nonneg (j i)
      rw [←map_pow,show i^2 = -1 from Subtype.ext Complex.I_sq,map_neg,map_one] at h
      exact neg_one_lt_zero.not_ge h
    | fin w =>
      obtain ⟨ι,e⟩ := exists_finPlace L w
      -- w occurs in ι's type; abstract over ℓ first
      generalize w.resPrime = ℓ at *
      subst w
      refine local_test h hp g ho card x ι (fun d hd hh => ?_) v hw
      obtain ⟨a,ha,na⟩ := test _ ι d hd hh
      exact ⟨a,ha,by rw [na,hx]⟩)
  let b : qbarˣ := Units.map (inclAlg L).toMonoidHom a
  refine ⟨b, fun σ hs => Units.ext (mem_GK_iff_alg.mp hs a), Units.ext ?_⟩
  rw [nrm_val, ←hx, ←na]
  change _ = inclAlg L (algebraMap K L (Algebra.norm K (a : L)))
  rw [Algebra.norm_eq_prod_automorphisms, ←prod_range ho card, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [←map_pow,inclAlg_restrictRel]
  rfl

end

open scoped Pointwise
open Filter

lemma normLaw
    [TopologicalSpace E] [CompactSpace E]
    (π : E →* GQ) (hc : Continuous π) (ran : π.range = GK K)
    (hi : Complex.I ∈ K) (hp : p.Prime) (hass : CFT.HasseNorm) :
    NormLaw π p (Decomp π) := by
  have := Fact.mk hp
  intro H openH base g norm gp ng r rH rg test
  -- Absolute Galois notation in the cyclic step
  have openim : IsOpen (↑(H.map π) : Set GQ) := by
    have ho : IsOpen (π.range : Set GQ) := ran.symm ▸ isOpen_GK K
    have hn := (hc.isClosedMap _ openH.isClosed_compl).isOpen_compl
    have one : 1 ∈ (π '' (H : Set E)ᶜ)ᶜ := by
      rintro ⟨x,hx,e⟩; exact hx (base e)
    apply (H.map π).isOpen_of_mem_nhds (g := 1)
    filter_upwards [ho.mem_nhds π.range.one_mem,hn.mem_nhds one]
    rintro _ ⟨x,rfl⟩ h
    exact ⟨x,by_contra fun hx => h ⟨_,hx,rfl⟩,rfl⟩
  let J := zpowers g ⊔ H
  have le : H ≤ J := le_sup_right
  obtain ⟨L,_,eL⟩ := exists_GK_eq _ openim
  obtain ⟨F,_,eF⟩ := exists_GK_eq (J.map π) ((J.map π).isOpen_of_mem_nhds
    (mem_of_superset (openim.mem_nhds (H.map π).one_mem) (Subgroup.map_mono le)))
  have sub : GK L ≤ GK F := by rw [eL,eF]; exact Subgroup.map_mono le
  have h := (GK_le_iff _ _).mp sub
  have kf : K ≤ F := (GK_le_iff _ _).mp (by
    rw [eF,←ran]
    rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)
  have mem {x} : π x ∈ GK L ↔ x ∈ H := by
    rw [eL]
    change x ∈ (H.map π).comap π ↔ _
    rw [comap_map_eq_self base]
  have norm' := zpowers_le.mpr norm
  have : (GKrel F L).Normal :=
    (normal_subgroupOf_iff_le_normalizer sub).mpr (by
      rw [eF,eL]
      exact (Subgroup.map_mono (sup_le norm' le_normalizer)).trans (le_normalizer_map π))
  let := incAlg h
  let γ : GK F := ⟨π g,by
    rw [eF]; exact ⟨g,mem_sup_left (mem_zpowers _),rfl⟩⟩
  have ord : orderOf (restrictRel h γ) = p := by
    rw [orderOf_eq_prime_iff,←map_pow,←MonoidHom.mem_ker, Ne,
      ←MonoidHom.mem_ker,ker_restrictRel]
    change (π g)^p ∈ GK L ∧ π g ∉ GK L
    exact ⟨by rwa [←map_pow,mem],by rwa [mem]⟩
  have dec (s : GQ) (hs : s ∈ GK F) : ∃ z : ℤ, ∃ b ∈ H, π (g^z * b) = s := by
    rw [eF] at hs
    obtain ⟨x,hx,rfl⟩ := hs
    unfold J at hx
    rw [coe_mul_of_left_le_normalizer_right _ _ norm'] at hx
    obtain ⟨_,⟨z,rfl⟩,b,hb,rfl⟩ := hx
    exact ⟨_,_,hb,rfl⟩
  have gen : zpowers (restrictRel h γ) = ⊤ := by
    refine top_unique (fun τ _ => ?_)
    obtain ⟨s,rfl⟩ := restrictRel_surjective h τ
    obtain ⟨z,b,hb,e⟩ := dec s s.prop
    let t : GK F := ⟨π b,sub (mem.mpr hb)⟩
    have es : s = γ^z * t := Subtype.ext (by rw [map_mul,map_zpow] at e; exact e.symm)
    have tt : restrictRel h t = 1 := by
      rw [←MonoidHom.mem_ker,ker_restrictRel]; exact mem.mpr hb
    rw [es,map_mul,tt,mul_one,map_zpow]
    exact ⟨z,rfl⟩
  have rJ : Fixes π J r := by
    let S := (MulAction.stabilizer (MulAut qbarˣ) r).comap (spin.comp π)
    have sj : J ≤ S := sup_le (zpowers_le.mpr rg) (fun _ hx => rH _ hx)
    exact fun _ hx => sj hx
  have rf : ∀ σ ∈ GK F, spin σ r = r := by
    rw [eF]
    rintro _ ⟨x,hx,rfl⟩; exact rJ _ hx
  obtain ⟨a,haf,na⟩ := cyclic h hp hass (kf hi) γ ord gen r rf (by
    intro ℓ _ ι d hd he
    obtain ⟨x,_,ex⟩ : (d : GQ) ∈ J.map π := eF ▸ d.prop
    have xd : x ∈ decomp π ι := by
      change π x ∈ (resQ ι).range
      rw [ex]
      obtain ⟨s,rfl⟩ := hd
      exact ⟨s,rfl⟩
    obtain ⟨a,haf,n⟩ := test _ ⟨_,_,ι,rfl⟩ x xd
      (by rw [←mem,map_mul,map_inv,ex]; exact he)
    refine ⟨a,fun s => ?_,by rwa [←ex]⟩
    obtain ⟨y,hy,ey⟩ : resQ ι s ∈ H.map π := eL ▸ s.prop
    rw [←ey]
    exact haf y ⟨hy,s.val,ey.symm⟩)
  exact ⟨a,fun x hx => haf _ (mem.mpr hx),na⟩

end OAI.NumberTheory.Transcendence.Arith.CentralLift
