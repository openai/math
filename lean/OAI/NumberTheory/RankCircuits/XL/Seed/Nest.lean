module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

public import OAI.NumberTheory.RankCircuits.XL.Seed.Cover
public import OAI.NumberTheory.RankCircuits.Place

import Mathlib.Topology.Algebra.ClopenNhdofOne

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter Topology
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

def Emb.air : Emb K ≃ Arch K :=
  Equiv.ofBijective (fun a ↦ arch.comp a.hom) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ e ↦ Emb.ext fun x ↦ arch.injective (DFunLike.congr_fun e x),
    Emb.card K |>.trans ((Fintype.card_congr (RingHom.equivRatAlgHom K ℂ)).trans
      (AlgHom.card ..)).symm⟩)

lemma Emb.air_apply (a : Emb K) (x : K) : a.air x = arch (a x) := rfl

lemma Emb.air_conj (a : Emb K) : (conjInf • a).air = ComplexEmbedding.conjugate a.air :=
  RingHom.ext fun _ ↦ arch_conjInf _

lemma dark : IsTotallyComplex K ↔ ∀ a : Emb K, conjInf • a ≠ a := by
  constructor
  · intro h a e
    exact IsTotallyComplex.complexEmbedding_not_isReal a.air (a.air_conj.symm.trans (congrArg Emb.air e))
  · intro h
    constructor
    intro w
    obtain ⟨a,e⟩ := Emb.air.surjective w.embedding
    rw [← w.mk_embedding,← e,InfinitePlace.isComplex_mk_iff]
    exact fun e ↦ Emb.air.injective.ne (h a) (a.air_conj.trans e)

namespace Emb

def den (a : Emb K) : Subgroup GQ := MulAction.stabilizer _ a

lemma den_open (a : Emb K) : IsOpen (a.den : Set GQ) :=
  isOpen_iff_mem_nhds.mpr fun g hg ↦ (a.eventually_smul g).mono fun _ e ↦ e.trans hg

lemma foreign (a : Emb K) (y : QB) :
    (∀ g ∈ a.den, g y = y) ↔ ∃ x, a x = y := by
  have eq : (alg a).fieldRange.fixingSubgroup = a.den := by
    ext g
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h ↦ Emb.ext fun x ↦ h _ ⟨x,rfl⟩,fun h _ hy ↦ by
      obtain ⟨x,rfl⟩ := hy; exact DFunLike.congr_fun h x⟩
  rw [← eq]
  change _ ↔ y ∈ (alg a).fieldRange
  simpa only [InfiniteGalois.fixedField_fixingSubgroup] using
    (IntermediateField.mem_fixedField_iff (alg a).fieldRange.fixingSubgroup y).symm

lemma pull {a : Emb K} {b : Emb L} (h : b.den ≤ a.den) :
    ∃ i : K →+* L, b.comp i = a := by
  choose f e using fun x ↦ (b.foreign (a x)).mp fun g hg ↦ DFunLike.congr_fun (h hg) x
  exact ⟨{
    toFun := f
    map_zero' := b.injective (by simp [e])
    map_one' := b.injective (by simp [e])
    map_add' _ _ := b.injective (by simp [e])
    map_mul' _ _ := b.injective (by simp [e])
  }, Emb.ext e⟩

theorem nest (H : Subgroup GQ) (h : IsOpen (H : Set GQ)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (a : Emb K), a.den = H := by
  let F := IntermediateField.fixedField H
  have e : F.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H,H.isClosed_of_isOpen h⟩
  have openF : IsOpen (F.fixingSubgroup : Set GQ) := by rw [e]; exact h
  have := (InfiniteGalois.isOpen_iff_finite F).mp openF
  let := NumberField.of_module_finite ℚ F
  let a : Emb F := F.val.toRingHom
  refine ⟨F, inferInstance, inferInstance, a, Eq.trans ?_ e⟩
  ext g
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx ↦ DFunLike.congr_fun h ⟨x,hx⟩,fun h ↦ Emb.ext fun x ↦ h x.val x.prop⟩

def Sends (a : Emb K) (g : GQ) (t : Deck K) : Prop :=
  rig t⁻¹ a = g • a

namespace Sends
variable {a : Emb K} {g h : GQ} {t u : Deck K}

lemma iff : a.Sends g t ↔ ∀ x, a (t x) = g (a x) := by
  rw [Sends,rig_inv]
  exact ⟨fun e ↦ DFunLike.congr_fun e,fun e ↦ Emb.ext e⟩

lemma apply (s : a.Sends g t) : ∀ x, a (t x) = g (a x) := iff.mp s

lemma mul (s : a.Sends g t) (s' : a.Sends h u) : a.Sends (g*h) (t*u) :=
  iff.mpr fun x ↦ (s.apply _).trans (congrArg g (s'.apply x))

lemma one : a.Sends 1 1 := iff.mpr (fun _ ↦ rfl)

lemma inv (s : a.Sends g t) : a.Sends g⁻¹ t⁻¹ :=
  iff.mpr fun x ↦ g.injective (by rw [← s.apply]; simp)

lemma pow (s : a.Sends g t) (n : ℕ) : a.Sends (g^n) (t^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul s

lemma unique (s : a.Sends g t) (u' : a.Sends g u) : t = u :=
  inv_injective (rig_inj a (s.trans u'.symm))

lemma ker (s : a.Sends g t) : t = 1 ↔ g ∈ a.den :=
  ⟨fun e ↦ by rw [e,Sends,inv_one,rig.one] at s; exact s.symm,
   fun e ↦ s.unique (by rw [Sends,inv_one,rig.one]; exact Eq.symm e)⟩
end Sends

omit [NumberField K] in
lemma den_smul (a : Emb K) (h g : GQ) :
    g ∈ (h • a).den ↔ h⁻¹*g*h ∈ a.den := by
  change g • h • a = h • a ↔ _ • a = a
  rw [mul_smul,mul_smul,inv_smul_eq_iff]

lemma sends_exists (a : Emb K) (g : GQ)
    (h : ∀ z ∈ a.den, g⁻¹*z*g ∈ a.den) : ∃ t, a.Sends g t := by
  obtain ⟨i,e⟩ := pull (show a.den ≤ (g • a).den from fun z m ↦ (den_smul ..).mpr (h z m))
  let j := RingHom.equivRatAlgHom K K i
  exact ⟨AlgEquiv.ofBijective j ⟨j.injective,(LinearMap.injective_iff_surjective).mp
    (show Function.Injective j.toLinearMap from j.injective)⟩, Sends.iff.mpr
    (DFunLike.congr_fun e)⟩

lemma sent (a : Emb K) (t : Deck K) : ∃ g, a.Sends g t :=
  let ⟨g,e⟩ := a.trans (rig t⁻¹ a); ⟨g,e.symm⟩

lemma sender (a : Emb K) {G : Type*} [Group G] (f : G →* GQ)
    (h : ∀ g, ∃ t, a.Sends (f g) t) :
    ∃ π : G →* Deck K, ∀ g, a.Sends (f g) (π g) := by
  choose π e using h
  exact ⟨{
    toFun := π
    map_one' := (e 1).unique (by rw [map_one]; exact Sends.one)
    map_mul' x y := (e _).unique (by rw [map_mul]; exact (e x).mul (e y))
  }, e⟩

omit [NumberField K] in
lemma cover_iff (b : Emb L) (i : K →+* L) (Q : Subgroup (Deck L)) :
    Cover i Q ↔
      ∀ g : GQ, g ∈ (b.comp i).den ↔ ∃ t ∈ Q, b.Sends g t := by
  constructor
  · intro h g
    change (g • b).comp i = _ ↔ _
    constructor
    · intro e
      obtain ⟨t,ht,s⟩ := h.trans e.symm
      exact ⟨t⁻¹,Q.inv_mem ht,by rw [Sends,inv_inv,s]⟩
    · rintro ⟨t,ht,s⟩
      rw [← show _ = g • b from s]
      exact h.rig_comp (Q.inv_mem ht) b
  · intro h
    constructor
    · intro t ht x
      obtain ⟨g,s⟩ := b.sent t
      have m := (h g).mpr ⟨t,ht,s⟩
      exact b.injective ((s.apply _).trans (DFunLike.congr_fun m x))
    · intro c d e
      obtain ⟨u,rfl⟩ := b.trans c
      obtain ⟨v,rfl⟩ := b.trans d
      rw [smul_comp,smul_comp] at e
      have m : (u⁻¹*v) • b.comp i = b.comp i := by rw [mul_smul,← e,inv_smul_smul]
      obtain ⟨t,ht,s⟩ := (h _).mp m
      have e : rig t⁻¹ b = _ := s
      exact ⟨t⁻¹,Q.inv_mem ht,by rw [rig_smul,e,mul_smul,smul_inv_smul]⟩

lemma cover (a : Emb K) (b : Emb L) (le : b.den ≤ a.den)
    (π : a.den →* Deck L) (s : ∀ g, b.Sends g.val (π g)) :
    ∃ i : K →+* L, b.comp i = a ∧ Cover i π.range := by
  obtain ⟨i,rfl⟩ := pull le
  refine ⟨i,rfl,(b.cover_iff ..).mpr fun g ↦
    ⟨fun m ↦ ⟨_,⟨_,rfl⟩,s ⟨g,m⟩⟩, ?_⟩⟩
  rintro ⟨_,⟨h,rfl⟩,z⟩
  have e := le (((s h).inv.mul z).ker.mp (inv_mul_cancel _))
  simpa using (b.comp i).den.mul_mem h.prop e

lemma dark_iff (a : Emb K) :
    IsTotallyComplex K ↔ ∀ h : GQ, h⁻¹*conjInf*h ∉ a.den := by
  rw [dark]
  simp_rw [← den_smul]
  exact ⟨fun e h ↦ e (h • a), fun e b ↦ by obtain ⟨h,rfl⟩ := a.trans b; exact e h⟩

lemma glass_iff (a : Emb K) (p) :
    Glassy K p ↔ ∀ g ∈ inertia p, ∀ h : GQ, h⁻¹*loc p g*h ∈ a.den := by
  simp_rw [← den_smul]
  exact ⟨fun e g hg h ↦ e g hg (h • a), fun e g hg b ↦ by
    obtain ⟨h,rfl⟩ := a.trans b; exact e g hg h⟩

lemma surround (U : Set GQ) (h : U ∈ 𝓝 1) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (a : Emb K),
      (a.den : Set GQ) ⊆ U ∧ a.den.Normal := by
  obtain ⟨W,sub,o,id⟩ := mem_nhds_iff.mp h
  obtain ⟨H,s⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o id
  obtain ⟨K,f,n,a,e⟩ := nest H.toSubgroup H.isOpen'
  exact ⟨K,f,n,a,by rw [e]; exact s.trans sub, by rw [e]; infer_instance⟩

end Emb

lemma eventual_inertia (U : Set GQ) (h : U ∈ 𝓝 1) :
    ∀ᶠ p in cofinite, ∀ g ∈ inertia p, ∀ z : GQ, z⁻¹*loc p g*z ∈ U := by
  obtain ⟨K,f,n,a,s,-⟩ := Emb.surround U h
  exact (glassy K).mono fun p e g hg z ↦ s ((a.glass_iff p).mp e g hg z)

end OAI.NumberTheory.RankCircuits.XL.Seed
