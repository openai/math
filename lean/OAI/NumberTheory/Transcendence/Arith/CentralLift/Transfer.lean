module

public import OAI.NumberTheory.Transcendence.Arith.CentralLift.Climb
public import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.GroupTheory.Transfer
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Global character extension

Combines cyclic climb and transfer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CentralLift

open Filter Topology Subgroup SemidirectProduct

variable {p : ℕ} {E : Type*} [Group E]

private lemma climb_fin [Finite E] (hp : p.Prime) (Good : Subgroup E → Prop)
    (seed : Good ⊥)
    (step : ∀ (H : Subgroup E), Good H → ∀ g ∈ normalizer H, g^p ∈ H → g ∉ H →
      Good (zpowers g ⊔ H)) :
    ∃ H, Good H ∧ ¬ p ∣ H.index := by
  have := Fact.mk hp
  obtain ⟨H,⟨good,hpH⟩,max⟩ := Set.Finite.exists_maximalFor id
    {H : Subgroup E | Good H ∧ IsPGroup p H} (Set.toFinite _)
    ⟨⊥,seed,fun x => ⟨0,Subsingleton.elim ..⟩⟩
  refine ⟨H,good,fun dv => ?_⟩
  obtain ⟨_,ord⟩ := hpH.exists_card_eq
  have dv' := Nat.modEq_zero_iff_dvd.mp
    ((Sylow.card_quotient_normalizer_modEq_card_quotient ord).trans
      (Nat.modEq_zero_iff_dvd.mpr dv))
  let U := H.comap (normalizer (H : Set E)).subtype
  have : U.Normal := normal_in_normalizer
  change p ∣ Nat.card (_ ⧸ U) at dv'
  obtain ⟨c,hc⟩ := exists_prime_orderOf_dvd_card' p dv'
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ c
  have ht : (g : E)^p ∈ H := by
    have h := pow_orderOf_eq_one (QuotientGroup.mk' U g)
    rw [hc, ←map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h
    exact h
  have hg : (g : E) ∉ H := by
    intro h
    rw [QuotientGroup.mk'_apply,(QuotientGroup.eq_one_iff _).mpr (show g ∈ U from h),orderOf_one] at hc
    exact hp.ne_one hc.symm
  obtain ⟨n,hn⟩ := hpH ⟨_,ht⟩
  have gv : (g : E)^(p^(n+1)) = 1 := by
    rw [pow_succ',pow_mul]
    exact congrArg Subtype.val hn
  have gz : IsPGroup p (zpowers (g : E)) := by
    rintro ⟨_,z,rfl⟩
    refine ⟨n+1,Subtype.ext ?_⟩
    change ((g : E)^z)^(p^(n+1)) = 1
    rw [←zpow_natCast,←zpow_mul,zpow_mul',zpow_natCast,gv,one_zpow]
  have le : zpowers (g : E) ⊔ H ≤ H :=
    max ⟨step H good g g.prop ht hg,
      gz.to_sup_of_normal_right' hpH (zpowers_le.mpr g.prop)⟩ le_sup_right
  exact hg (le (mem_sup_left (mem_zpowers _)))

variable [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]

private lemma climb_open (hp : p.Prime) (Good : Subgroup E → Prop)
    {S : Subgroup E} [S.Normal] (ho : IsOpen (S : Set E)) (seed : Good S)
    (step : ∀ (H : Subgroup E), S ≤ H → IsOpen (H : Set E) → Good H →
      ∀ g ∈ normalizer H, g^p ∈ H → g ∉ H → Good (zpowers g ⊔ H)) :
    ∃ H, S ≤ H ∧ IsOpen (H : Set E) ∧ Good H ∧ ¬ p ∣ H.index := by
  have := S.quotient_finite_of_isOpen ho
  let q := QuotientGroup.mk' S
  have qs : Function.Surjective q := QuotientGroup.mk'_surjective _
  have ker : q.ker = S := QuotientGroup.ker_mk' S
  have le (H : Subgroup (E ⧸ S)) : S ≤ H.comap q :=
    ker.ge.trans (ker_le_comap q H)
  have op (H : Subgroup (E ⧸ S)) :=
    (H.comap q).isOpen_of_mem_nhds (mem_of_superset (ho.mem_nhds S.one_mem) (le H))
  obtain ⟨H,hH,nd⟩ := climb_fin hp (fun H => Good (H.comap q))
    (by rw [MonoidHom.comap_bot,ker]; exact seed)
    (by
      intro H hH x hn ht hx
      obtain ⟨g,rfl⟩ := qs x
      have h := step _ (le H) (op H) hH g (by rwa [←comap_normalizer_eq_of_surjective _ qs])
        (by change q _ ∈ H; rwa [map_pow]) hx
      have e : zpowers (q g) ⊔ H = (zpowers g ⊔ H.comap q).map q := by
        rw [Subgroup.map_sup,MonoidHom.map_zpowers,map_comap_eq_self_of_surjective qs]
      rw [e,comap_map_eq_self ((ker_le_comap q H).trans le_sup_right)]
      exact h)
  exact ⟨_,le H,op H,hH,by rwa [index_comap_of_surjective _ qs]⟩

variable {π : E →* GQ} {m : ℕ}

lemma exists_root (hm : 0 < m) (a : qbarˣ) : ∃ b : qbarˣ, b^m = a := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : qbar) hm
  have hb' : b ≠ 0 := by rintro rfl; exact a.ne_zero (hb.symm.trans (zero_pow hm.ne'))
  exact ⟨Units.mk0 b hb', Units.ext hb⟩

/-- Vanishing on a neighborhood, stated uniformly on elements of H. -/
def Light {A : Type*} [Group A] {H : Subgroup E} (α : H →* A) : Prop :=
  ∀ᶠ g in 𝓝 (1 : E), ∀ hg, α ⟨g,hg⟩ = 1

def Extends (π : E →* GQ) (χ : π.ker →* rootsOfUnity m qbar) (H : Subgroup E) : Prop :=
  ∃ α : H →* rootsOfUnity m qbar, Light α ∧ ∀ g h hg, α ⟨g,h⟩ = χ ⟨g,hg⟩

section

variable {χ : π.ker →* rootsOfUnity m qbar} {H : Subgroup E}

omit [CompactSpace E] [IsTopologicalGroup E] in
private lemma Extends.good
    (fixed : ∀ z : rootsOfUnity m qbar, Fixes π ⊤ z)
    (ext : Extends π χ H) :
    Good ((rootsOfUnity m qbar).subtype.comp χ) H := by
  obtain ⟨α,near,val⟩ := ext
  let s : H →* SD π := {
    toFun := fun g => ⟨α g, g⟩
    map_one' := by rw [map_one]; rfl
    map_mul' g h := by
      rw [map_mul]; refine SemidirectProduct.ext ?_ rfl
      exact congrArg (fun z => (α g : qbarˣ) * z) (fixed (α h) g trivial).symm }
  refine ⟨s.range, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨g,rfl⟩; exact g.prop
  · exact fun {g} hg => ⟨s ⟨g,hg⟩,⟨_,rfl⟩,rfl⟩
  · rintro _ _ ⟨g,rfl⟩ ⟨h,rfl⟩ e; exact congrArg s (Subtype.ext e)
  · rintro _ ⟨g,rfl⟩ h; exact congrArg Subtype.val (val g g.prop h)
  · filter_upwards [near] with g hg h
    exact ⟨⟨g,h⟩,SemidirectProduct.ext (congrArg Subtype.val (hg h)) rfl⟩

private lemma Good.extendsChar
    (fixed : ∀ z : rootsOfUnity m qbar, Fixes π ⊤ z)
    (hm : 0 < m) (hc : Continuous π)
    (ho : IsOpen (H : Set E))
    (good : Good ((rootsOfUnity m qbar).subtype.comp χ) H) :
    Extends π χ H := by
  have := isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen ho).isCompact
  obtain ⟨B,gb⟩ := good
  choose u hu eu using (fun g : H => gb.above g.prop)
  let f g := (u g).left
  have fm (g h : H) : f (g*h) = f g * spin (π g) (f h) := by
    have e := gb.inj (hu (g*h)) (mul_mem (hu g) (hu h)) (by rw [map_mul,eu,eu,eu]; rfl)
    rw [←eu g]
    exact congrArg left e
  have fn : ∀ᶠ g in 𝓝 (1 : E), ∀ h, f ⟨g,h⟩ = 1 := by
    filter_upwards [gb.near] with g hg h
    exact congrArg left (gb.inj (hu _) (hg h) (eu _))
  have fv (g : H) (hg : (g : E) ∈ π.ker) : f g = χ ⟨_,hg⟩ :=
    (gb.value (hu g) (by rwa [eu])).trans
      (congrArg Subtype.val (congrArg χ (Subtype.ext (eu g))))
  obtain ⟨a,ha⟩ := ninety (π.comp H.subtype) (hc.comp continuous_subtype_val)
    (fun g => f g ^ m) (fun g h => by rw [fm,mul_pow,map_pow]; rfl)
    (by
      filter_upwards [(continuous_subtype_val.tendsto (1 : H)).eventually fn] with g hg
      rw [show f g = 1 from hg _, one_pow])
    (fun g hg => by rw [fv g hg]; exact (χ _).prop)
  obtain ⟨b,rfl⟩ := exists_root hm a
  let t (g : H) := f g / (b / spin (π g) b)
  have tv (g : H) (hg : (g : E) ∈ π.ker) : t g = χ ⟨_,hg⟩ := by
    unfold t
    rw [fv g hg,show π g = 1 from hg]; simp
  have tp (g : H) : t g ^ m = 1 := by
    unfold t
    rw [div_pow,ha,div_pow,map_pow,div_eq_one]
    rfl
  have tm (g h : H) : t (g*h) = t g * t h := by
    rw [←show spin (π g) (t h) = t h from fixed ⟨_,tp h⟩ _ trivial]
    unfold t
    rw [fm,map_div,map_div,MulMemClass.coe_mul,map_mul,map_mul,MulAut.mul_apply]
    rw [div_mul_div_comm, div_mul_div_cancel]
  let α : H →* rootsOfUnity m qbar := {
    toFun := fun g => ⟨_,tp g⟩
    map_one' := Subtype.ext (mul_left_cancel (a := t 1) (by change _ * t 1 = _ * 1; rw [mul_one,←tm,one_mul]))
    map_mul' g h := Subtype.ext (tm g h) }
  refine ⟨α,?_,fun g h hg => Subtype.ext (tv _ hg)⟩
  have a := continuous_krull_iff.mp hc b (Algebra.IsAlgebraic.isAlgebraic _) 1
  filter_upwards [fn,a] with g hg he h
  rw [map_one] at he
  apply Subtype.ext
  change t ⟨g,h⟩ = 1
  have hbe : spin (π (⟨g,h⟩ : H)) b = b := Units.ext he
  simp only [t,hg,hbe,div_self']

end

omit [IsTopologicalGroup E] [CompactSpace E] in
/-- A complement directly gives extension. -/
lemma extends_of_complement (χ : π.ker →* rootsOfUnity m qbar)
    (hz : π.ker ≤ center E)
    {H T : Subgroup E} (hd : Disjoint π.ker T)
    (sup : H ≤ π.ker ⊔ T)
    (hn : ∀ᶠ g in 𝓝 (1 : E), g ∈ H → g ∈ T) :
    Extends π χ H := by
  have dec (g : H) : ∃ k : π.ker, (k : E)⁻¹ * g ∈ T := by
    obtain ⟨a,ha,b,hb,e⟩ := mem_sup_of_normal_left.mp (sup g.prop)
    refine ⟨⟨a,ha⟩,?_⟩
    rw [← e,Subtype.coe_mk,inv_mul_cancel_left]; exact hb
  choose k hk using dec
  have uniq (g : H) (y : π.ker) (hy : (y : E)⁻¹ * g ∈ T) : k g = y := by
    have e := div_mem (hk g) hy
    rw [mul_div_mul_right_eq_div] at e
    have ee := hd.le_bot ⟨π.ker.div_mem (π.ker.inv_mem (k g).prop) (π.ker.inv_mem y.prop), e⟩
    exact Subtype.ext (inv_injective (div_eq_one.mp (mem_bot.mp ee)))
  let r : H →* π.ker := {
    toFun := k
    map_one' := uniq _ _ (by simp)
    map_mul' g h := uniq _ _ (by
      have e := hz (inv_mem (k h).prop)
      rw [MulMemClass.coe_mul,MulMemClass.coe_mul,mul_inv_rev,mul_assoc,
        ←mul_assoc (k g : E)⁻¹,←mul_assoc,
        ←mem_center_iff.mp e ((k g : E)⁻¹ * g),mul_assoc]
      exact mul_mem (hk g) (hk h)) }
  refine ⟨χ.comp r,?_,fun g h hg => congrArg χ (uniq _ _ (by simp))⟩
  filter_upwards [hn] with g hg h
  change χ (k _) = 1
  rw [uniq _ 1 (by simpa using hg h),map_one]

variable [TotallyDisconnectedSpace E]

lemma open_normal (P : E → Prop) (h : ∀ᶠ g in 𝓝 (1 : E), P g) :
    ∃ U : Subgroup E, U.Normal ∧ IsOpen (U : Set E) ∧ ∀ g ∈ U, P g := by
  obtain ⟨_,hs,o,h1⟩ := mem_nhds_iff.mp h
  obtain ⟨U,hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o h1
  exact ⟨U,U.isNormal',U.isOpen', fun _ hg => hs (hu hg)⟩

lemma separating (A : Subgroup E) [Finite A] :
    ∃ U : Subgroup E, U.Normal ∧ IsOpen (U : Set E) ∧ Disjoint A U := by
  obtain ⟨U,n,o,h⟩ := open_normal (fun g : E => ∀ k : A, g = k → g = 1) (by
    refine eventually_all.mpr fun k => ?_
    by_cases h : (k : E) = 1
    · exact Eventually.of_forall fun g e => e.trans h
    · exact (eventually_ne_nhds (Ne.symm h)).mono fun g ne e => (ne e).elim)
  exact ⟨U,n,o,disjoint_def.mpr fun ha hu => h _ hu ⟨_,ha⟩ rfl⟩

private lemma transferLight {A : Type*} [CommGroup A] {H : Subgroup E} [H.FiniteIndex]
    {α : H →* A} (hα : Light α) :
    ∀ᶠ g in 𝓝 (1 : E), α.transfer g = 1 := by
  obtain ⟨U,n,o,h⟩ := open_normal _ hα
  filter_upwards [o.mem_nhds U.one_mem] with g hg
  let := Fintype.ofFinite (Quotient (MulAction.orbitRel (↥(zpowers g)) (E ⧸ H)))
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  exact Finset.prod_eq_one fun _ _ => h _ (n.conj_mem' _ (U.pow_mem hg _) _) _

private lemma Extends.transfer {χ : π.ker →* rootsOfUnity m qbar}
    (hz : π.ker ≤ center E) {H : Subgroup E}
    (ho : IsOpen (H : Set E)) (ext : Extends π χ H)
    (h : m.Coprime H.index) :
    ∃ α : E →* rootsOfUnity m qbar, (∀ᶠ g in 𝓝 (1 : E), α g = 1) ∧
      ∀ k : π.ker, α k = χ k := by
  have := H.quotient_finite_of_isOpen ho
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨α,near,val⟩ := ext
  obtain ⟨a,b,e⟩ := h.isCoprime
  refine ⟨α.transfer ^ b, ?_, fun k => ?_⟩
  · filter_upwards [transferLight near] with g hg
    change α.transfer g ^ b = 1
    rw [hg,one_zpow]
  · change α.transfer k ^ b = _
    have key (i : ℕ) (g : E) (_ : g⁻¹ * (k : E)^i * g ∈ H) : g⁻¹ * (k : E)^i * g = (k : E)^i := by
      rw [mem_center_iff.mp (hz (π.ker.pow_mem k.prop i)) g⁻¹,mul_assoc,inv_mul_cancel,mul_one]
    rw [MonoidHom.transfer_eq_pow _ _ key,
      val _ _ (π.ker.pow_mem k.prop H.index)]
    change χ (k^H.index) ^ b = _
    rw [map_pow]
    symm
    calc
      χ k = χ k ^ (1:ℤ) := by rw [zpow_one]
      _ = _ := by
        rw [←e,zpow_add,zpow_mul',zpow_mul' _ b,zpow_natCast,zpow_natCast,
          show χ k ^ m = 1 from Subtype.ext (χ k).prop,one_zpow,one_mul]

lemma extend_char_primary (χ : π.ker →* rootsOfUnity m qbar)
    [Finite π.ker] (hc : Continuous π) (hz : π.ker ≤ center E)
    (hp : p.Prime) (hm : ∃ n : ℕ, m = p^n)
    (fixed : ∀ z : rootsOfUnity m qbar, Fixes π ⊤ z)
    {Loc : Subgroup E → Prop} (law : NormLaw π p Loc)
    (loc : ∀ D, Loc D → IsClosed (D : Set E) ∧ Extends π χ D) :
    ∃ α : E →* rootsOfUnity m qbar, (∀ᶠ g in 𝓝 (1 : E), α g = 1) ∧
      ∀ k : π.ker, α k = χ k := by
  obtain ⟨T,n,o,hd⟩ := separating π.ker
  let S := π.ker ⊔ T
  have os : IsOpen (S : Set E) :=
    S.isOpen_of_mem_nhds (mem_of_superset (o.mem_nhds T.one_mem) (show T ≤ S from le_sup_right))
  have seed := (extends_of_complement χ hz hd le_rfl (by
    filter_upwards [o.mem_nhds T.one_mem] with g hg _ using hg)).good fixed
  obtain ⟨H,_,oh,good,d⟩ := climb_open hp _ os seed (fun _ le oh gd _ hn ht hg =>
    gd.climb hp law hc hz (fun k => fixed (χ k))
      (fun D h => ⟨(loc D h).1,(loc D h).2.good fixed⟩) oh (le_sup_left.trans le) hn ht hg)
  obtain ⟨_,rfl⟩ := hm
  exact (good.extendsChar fixed (pow_pos hp.pos _) hc oh).transfer hz oh
    ((hp.coprime_iff_not_dvd.mpr d).pow_left _)

end OAI.NumberTheory.Transcendence.Arith.CentralLift
