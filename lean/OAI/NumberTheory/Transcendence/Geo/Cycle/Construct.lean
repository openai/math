module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Betti
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.Geo.Betti.Purity
import OAI.NumberTheory.Transcendence.Geo.Cycle.Localization
import OAI.NumberTheory.Transcendence.Geo.Cycle.Patches
import OAI.NumberTheory.Transcendence.Geo.PD.ThomAPI
import OAI.NumberTheory.Transcendence.Geo.Point.Limits

/-!
# Existence and uniqueness of supported Betti classes

For support in codimension at least a, we prove vanishing below degree
2a and detect classes in degree 2a by restriction to Zariski-open smooth
patches. To construct a cycle class for a single irreducible subvariety,
pass to one smooth patch (an isomorphism in the relevant degree).
-/

public section

open CategoryTheory TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace AlgebraicGeometry.SFT

attribute [local instance] CycleTest.isOpen

variable [Purity] [AnRegular]
  {k : Type} [Field k] {X : SchFT k} [Smooth X.π] {a : ℕ} {Z : Closeds X.X}

lemma CodimGE.below (hz : X.CodimGE a Z)
    (τ : k →+* ℂ) (R : Type) [CommRing R] {i : ℤ} (hi : i < 2*a) :
    Subsingleton (X.suppH (Sp.pt τ) R Z i) := by
  have : CharZero k := τ.charZero
  induction Z using WellFoundedLT.induction with
  | ind Z ih =>
  by_cases e : Z = ⊥
  · subst Z; exact subsingleton_suppH_bot
  obtain ⟨b,⟨t⟩⟩ := exists_cycleTest_of_ne_bot e
  have hab : a ≤ b := by exact_mod_cast (hz _ t.mem).trans t.coheight.le
  have h : Subsingleton (t.U.suppH (Sp.pt τ) R t.W i) :=
    t.thom.subsingleton _ _ (by omega)
  exact ⟨fun _ _ => t.u.injective_pullSupp rfl
    (ih _ (t.u.away_lt _ t.mem) (hz.mono t.u.away_le)) (h.allEq ..)⟩

variable {τ : k →+* ℂ} {R : Type} [CommRing R]

lemma CodimGE.zero_of_local (hz : X.CodimGE a Z)
    {z : X.suppH (Sp.pt τ) R Z (2*a)}
    (hl : ∀ x ∈ Z, Order.coheight x = a →
      ∃ t : X.CycleTest a Z, t.x = x ∧ t.u.pullSupp le_rfl z = 0) :
    z = 0 := by
  induction Z using WellFoundedLT.induction with
  | ind Z ih =>
  by_cases h : ∃ x ∈ Z, Order.coheight x = a
  swap
  · exact ((hz.succ h).below τ R (by omega)).allEq z 0
  obtain ⟨x,hx,ha⟩ := h
  obtain ⟨t,-,ht⟩ := hl x hx ha
  obtain ⟨y,rfl⟩ := (t.u.exact_pullSupp rfl z).mp ht
  suffices y = 0 by rw [this, map_zero]
  apply ih _ (t.u.away_lt _ t.mem) (hz.mono t.u.away_le)
  intro p hp hpa
  obtain ⟨t',rfl,ht'⟩ := hl p (t.u.away_le hp) hpa
  have he := t'.preclosed_of_le t.u.away_le hp
  refine ⟨t'.changeSupport he,rfl,?_⟩
  rw [t'.u.pullSupp_enlargeSupp] at ht'
  change t'.u.pullSupp le_rfl y = 0
  rw [show t'.u.pullSupp le_rfl y =
    enlargeSupp he.ge (t'.u.pullSupp he.le y) from (t'.u.enlargeSupp_pullSupp ..).symm,
    ht', map_zero]

lemma CodimGE.ext_local (hz : X.CodimGE a Z)
    {z z' : X.suppH (Sp.pt τ) R Z (2*a)}
    (hl : ∀ x ∈ Z, Order.coheight x = a →
      ∃ t : X.CycleTest a Z, t.x = x ∧ t.u.pullSupp le_rfl z = t.u.pullSupp le_rfl z') :
    z = z' := by
  apply sub_eq_zero.mp
  apply hz.zero_of_local
  simpa only [map_sub, sub_eq_zero]

lemma _root_.OAI.NumberTheory.Transcendence.ProbeDetect.assemblyStep : ProbeDetect where
  below := CodimGE.below
  covers := exists_probeTest
  ext {k _ X _ a Z} hz {τ _ _ _ _} h := by
    have := τ.charZero
    apply hz.ext_local
    intro x hx ha
    obtain ⟨t,rfl⟩ := exists_probeTest hz hx ha
    exact ⟨t.toCycleTest,rfl,h t⟩

omit [Smooth X.π] in
lemma Hom.pullSupp_theta {U : SchFT k} (u : U ⟶ X) [IsOpenImmersion u.hom]
    (h : X.RedThom Z a) {B} (h' : U.RedThom B a)
    (s : (Sp k).pt ℂ) (A : Type) [CommRing A]
    (e : u.preclosed Z = B) :
    u.pullSupp e.le (h.theta s A) = h'.theta s A := by
  obtain ⟨g,sq⟩ := u.red_sq e
  exact h'.relPullH_theta h s A sq (u.mapCompl_imm e.le).symm

lemma Hom.bijective_pullSupp {U : SchFT k} (u : U ⟶ X) [IsOpenImmersion u.hom]
    {x : X.X} (hg : IsGenericPoint x Z) (ha : Order.coheight x = a)
    (hx : x ∈ Set.range u.hom) :
    Function.Bijective (u.pullSupp (s := Sp.pt τ) (R := R) (i := 2*a)
      (le_refl (u.preclosed Z))) := by
  obtain ⟨x,rfl⟩ := hx
  have h := CodimGE.succ_of_generic hg ha u.away_le (u.notMem_away x)
  exact ⟨u.injective_pullSupp rfl (h.below τ R (by omega)),
    u.surjective_pullSupp rfl (h.below τ R (by omega))⟩

namespace Cycles

omit [Purity] [AnRegular] [Smooth X.π] in
lemma IsBettiClass.test {c : X.Cycles a} {z} (hz : c.IsBettiClass τ Z z)
    {U : SchFT k} (u : U ⟶ X) [IsOpenImmersion u.hom]
    {B} (h : U.RedThom B a) {y : U.X} (hg : IsGenericPoint y B)
    (e : u.preclosed Z = B) :
    u.pullSupp e.le z = c.coeff (u.hom y) • h.theta (Sp.pt τ) ℤ := by
  subst B
  exact hz ⟨U,u,inferInstance,h,y,hg⟩

omit [Smooth X.π] in
lemma IsBettiClass.enlarge {c : X.Cycles a} {z} (hz : c.IsBettiClass τ Z z)
    (hc : c.support ≤ Z) {W} (hw : Z ≤ W) :
    c.IsBettiClass τ W (enlargeSupp hw z) := by
  intro t
  rw [t.u.pullSupp_enlargeSupp]
  by_cases h : t.x ∈ Z
  · exact hz.test t.u t.thom t.generic (t.preclosed_of_le hw h)
  have := t.thom.smooth
  have hc' : c.coeff t.x = 0 := by
    by_contra hn
    exact h (support_le.mp hc _ hn)
  have hv := CodimGE.succ_of_generic t.generic t.coheight_gen (t.u.preclosed_mono hw) h
  have e : t.u.pullSupp le_rfl z = 0 := (hv.below τ ℤ (by omega)).allEq ..
  simp only [hc', zero_smul,
    ← t.u.enlargeSupp_pullSupp le_rfl (t.u.preclosed_mono hw) z, e, map_zero]

/-- Fundamental class on irreducible support. -/
lemma exists_prime_aux {x : X.X} (hg : IsGenericPoint x Z) (ha : Order.coheight x = a)
    (τ : k →+* ℂ) :
    ∃ z, (prime x ha).IsBettiClass τ Z z := by
  have := τ.charZero
  obtain ⟨t,ht⟩ := exists_cycleTest ((CodimGE.of_generic hg ha).maximal hg.mem ha) ha
  obtain ⟨z,hz⟩ := (t.u.bijective_pullSupp hg ha ⟨_,ht⟩).surjective
    (t.thom.theta (Sp.pt τ) ℤ)
  refine ⟨z, fun t' => ?_⟩
  have ht' := t'.eq_of_generic hg ha
  rw [coeff_prime, ite_eq_left ht', one_smul]
  let g := Limits.pullback.fst t.u t'.u
  let g' := Limits.pullback.snd t.u t'.u
  have w : g ≫ t.u = g' ≫ t'.u := Limits.pullback.condition
  have sq := pullback_hom t.u t'.u
  have := t'.thom.smooth
  have : IsOpenImmersion g.hom :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  have : IsOpenImmersion g'.hom :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq inferInstance
  have hr : t'.gen ∈ Set.range g'.hom := by
    rw [range_cart_sq sq.flip]
    exact ⟨t.gen,ht.trans ht'.symm⟩
  apply (g'.bijective_pullSupp t'.generic t'.coheight_gen hr).injective
  have hp := RedThom.preclosed t'.thom g'
  have he : g.preclosed t.W = g'.preclosed t'.W :=
    congrArg (fun f => Hom.preclosed f Z) w
  rw [g'.pullSupp_theta t'.thom hp _ _ rfl, ← g.pullSupp_theta t.thom hp _ _ he, ← hz]
  simp only [Hom.pullSupp_pullSupp, w]

lemma exists_prime {x : X.X} (ha : Order.coheight x = a)
    (τ : k →+* ℂ) (Z : Closeds X.X) :
    ∃ z, (prime x ha).IsBettiClass τ Z z := by
  by_cases hx : x ∈ Z
  · have hg : IsGenericPoint x (prime x ha).support := by rw [support_prime]; rfl
    obtain ⟨z,hz⟩ := exists_prime_aux hg ha τ
    have he : (prime x ha).support ≤ Z := by
      rw [support_prime]
      exact closure_minimal (Set.singleton_subset_iff.mpr hx) Z.isClosed
    exact ⟨_, hz.enlarge le_rfl he⟩
  · refine ⟨0, fun t => ?_⟩
    have h : t.x ≠ x := fun e => hx (e ▸ t.mem)
    rw [coeff_prime, ite_eq_right h, zero_smul, map_zero]

lemma exists_bettiClass (c : X.Cycles a) (τ : k →+* ℂ) (Z : Closeds X.X) :
    ∃ z, c.IsBettiClass τ Z z := by
  classical
  have := c.finite.fintype
  choose z hz using fun x : Function.support c.coeff =>
    exists_prime (codim x.property) τ Z
  refine ⟨∑ x, c.coeff x.val • z x, fun t => ?_⟩
  simp only [map_sum, map_zsmul, hz _ t, coeff_prime]
  by_cases h : c.coeff t.x = 0
  · rw [h, zero_smul]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right (show t.x ≠ x.val by rintro e; exact x.2 (e ▸ h)),
      zero_smul, smul_zero]
  · rw [Fintype.sum_eq_single ⟨t.x, h⟩]
    · rw [ite_eq_left rfl, one_smul]
    · intro x hx
      rw [ite_eq_right (fun e => hx (Subtype.ext e.symm)), zero_smul, smul_zero]

lemma isBettiClass_aux (c : X.Cycles a) (τ : k →+* ℂ) (Z : Closeds X.X) :
    c.IsBettiClass τ Z (c.bettiClass τ Z) :=
  Classical.epsilon_spec (exists_bettiClass c τ Z)

end Cycles

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry AlgebraicGeometry.SFT

theorem CycleBettiBase.assemblyStep [Purity] [AnRegular] : CycleBettiBase where
  toProbeDetect := ProbeDetect.assemblyStep
  exists_class c τ _ _ := Cycles.exists_bettiClass c τ _
  enlarge c τ _ _ hw h hc := by
    have : ProbeDetect := ProbeDetect.assemblyStep
    exact ((c.isBettiClass_aux τ _).enlarge hc h).unique hw (c.isBettiClass_aux τ _)
  probe_theta τ t h :=
    t.thom.relPullH_theta h _ _ t.cart (t.v.mapCompl_imm t.vle).symm

end OAI.NumberTheory.Transcendence
