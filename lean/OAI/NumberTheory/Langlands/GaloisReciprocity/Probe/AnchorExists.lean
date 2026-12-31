module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Anchor
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Locator
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.SmolderAPI.Smolder
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.SpotNear
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.PortBasic
import OAI.NumberTheory.Langlands.Inflate
import OAI.NumberTheory.Langlands.ClosureHom.FiniteReps
import OAI.NumberTheory.Langlands.Place.Prolongation
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Constructing stable targets for finite families
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open LocalWeil GlobalLanglandsGroup Topology Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {z : Spot F} {I : Type} [Finite I]

public lemma Neighbor.degree {q : Nat.Primes} {s : Split (fieldMask e) q.val} {u : K}
    {v : FinPlace F} {L : Port K q} (b : Neighbor L s u v) (w) :
    WeilDegree.deg (b.f w) = WeilDegree.deg w := by
  exact (b.compatible.deg_eq w).trans (by rw [b.compatible.d_eq_one_of_surjective b.surj]; simp)

noncomputable section

private abbrev Iq (q : Nat.Primes) := AbsGal.inertia ℚ_[q.val]

private def inj (t : Target (fieldMask e) z.prime) (w : t.J) : Iq z.prime :=
  ⟨w,t.mark.J_le _ w.prop⟩


variable {X : I → FRep (QpBar ℓ) (AbsGal F)}

/-- One parameter and neighborhood work for all prolongations. -/
private lemma ramps [SmolderAPI] (s : Split (fieldMask e) z.prime.val)
    (ne : z.prime.val ≠ ℓ) (hx : ∀ i, (X i).IsContinuous) :
    ∃ r : Iq z.prime → QpBar ℓ,
      (∀ g, g.val ∈ AbsGal.wild ℚ_[z.prime.val] → r g = 0) ∧
      ∃ U ∈ 𝓝 (1 : Iq z.prime), ∀ t : Target (fieldMask e) z.prime,
        (∀ w, inj t w ∈ U) → ∀ i α,
        Ramp (r ∘ inj t) (fun w => fieldMask.toAbs e (s.loc α w)) (X i) := by
  obtain ⟨r,hr,sm⟩ := SmolderAPI.near _ _ ne
  refine ⟨r,hr,?_⟩
  have step i α := sm _ ((hx i).comp
    ((fieldMask.toAbs e).toMonoidHom.comp (s.loc α).toMonoidHom)
    ((fieldMask.toAbs e).continuous.comp (s.loc α).continuous))
  choose N nil near using step
  obtain ⟨A,hA,-,cov⟩ := ClosureHom.finite_auto_reps
    (algebraMap ℚ ℚ_[z.prime.val]) (fieldMask e)
  have h := eventually_all.mpr fun i =>
    (eventually_all_finite hA).mpr (fun α _ => near i α)
  refine ⟨_, h, fun t sub i β => ?_⟩
  obtain ⟨α,ha,g,rfl⟩ := cov β (Subsingleton.elim ..)
  have h : Ramp (r ∘ inj t) (fun w => fieldMask.toAbs e (s.loc α w)) (X i) :=
    Ramp.exp (nil i α) (fun w => sub w i α ha)
  have eq w : s.loc (α.comp (.auto g)) w = g⁻¹ * s.loc α w * g⁻¹⁻¹ := by
    apply Subtype.ext
    change (α.comp _).galMap _ = _
    rw [ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply, inv_inv]
    rfl
  simp_rw [eq,map_mul,map_inv]
  exact h.conj _


private lemma target (L : ∀ q, Port K q) [Locator L]
    (s : Split (fieldMask e) z.prime.val) {l} (hl : 0 < l)
    {U : Set (Iq z.prime)} (hU : U ∈ 𝓝 1)
    (p : fieldMask e → Prop)
    (near : ∀ σ, IsConj (fieldMask.toAbs e σ) z.gal → ∀ᶠ g in 𝓝 σ, p g) :
    ∃ t : Target (fieldMask e) z.prime, t.l = l ∧ t.n = z.n ∧ (∀ w, inj t w ∈ U) ∧
      ∀ g, t.Hit g → p g := by
  obtain ⟨u,⟨b⟩⟩ := (Locator.find (L := L) s).2 z.v rfl
  obtain ⟨w,hw⟩ := b.surj z.w
  have hd : WeilDegree.deg w = -(z.n : ℤ) := by rw [← b.degree, hw, z.degree]
  let α := (L z.prime).place u
  let σ := s.loc α (toGalois _ w)
  have hc : IsConj (fieldMask.toAbs e σ) z.gal := by
    have h := b.gal w
    rw [hw] at h
    exact h
  have hn : (σ : AbsGal ℚ) ≠ 1 := by
    intro e1
    rw [show σ = 1 from Subtype.ext e1, map_one] at hc
    obtain ⟨g,hg⟩ := isConj_iff.mp hc
    exact z.gal_ne_one (by rw [← hg]; simp)
  have hp : ∀ᶠ g in 𝓝 1, p (σ * g) :=
    (show Tendsto (σ * ·) (𝓝 1) (𝓝 σ) by
      simpa using (show Continuous (σ * ·) by fun_prop).tendsto 1).eventually (near σ hc)


  let a : ClosureHom ℚ ℚ_[z.prime.val] := .of (algebraMap ..)
  have emb : IsEmbedding a.galMap := (a.galMap.continuous.isClosedEmbedding
    (a.galMap_injective_of_denseRange (Padic.denseRange_ratCast _))).isEmbedding
  rw [(emb.comp IsEmbedding.subtypeVal).nhds_eq_comap] at hU
  obtain ⟨V,hV,incl⟩ := hU
  change V ∈ 𝓝 (a.galMap 1) at hV
  rw [map_one] at hV
  rw [Filter.Eventually, nhds_subtype_eq_comap] at hp
  obtain ⟨W,hW,good⟩ := hp
  obtain ⟨_,sub,ho,h1⟩ := mem_nhds_iff.mp (inter_mem
    (inter_mem ((fieldMask e).isOpen.mem_nhds (fieldMask e).one_mem) (compl_singleton_mem_nhds hn.symm))
    (inter_mem hV hW))
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  let t : Target (fieldMask e) z.prime :=
    ⟨s,α,_,z.n,z.n_pos,Deg.of_deg hd,l,hl,N.toOpenSubgroup,inferInstance,
      fun _ h => (sub (hN h)).1.1,
      fun h => (sub (hN h)).1.2 rfl⟩
  refine ⟨t,rfl,rfl,fun w => incl (sub (hN w.prop.2)).2.1,fun g h => ?_⟩
  have : p (σ * (σ⁻¹ * g)) := good (sub (hN h)).2.2
  simpa using this


public theorem anchor [PeriodRings] [SmolderAPI] [Glass] (L : ∀ q, Port K q) [Locator L]
    (s : Split (fieldMask e) z.prime.val) {l} (hl : 0 < l)
    (ne : z.prime.val ≠ ℓ) (hx : ∀ i, Cool ι (X i)) :
    ∃ a : Anchor e ℓ z, a.t.l = l ∧ ∀ i, Stable K ι a (X i) := by
  obtain ⟨r,hr,U,hU,hu⟩ := ramps s ne (fun i => (hx i).geom.isContinuous)
  have near σ hs := eventually_all.mpr fun i =>
    ((fieldMask.toAbs e).continuous.tendsto σ).eventually
      (z.proximity K e hs ne (hx i))
  obtain ⟨t,hl,hn,hi,hh⟩ := target L s hl hU _ near
  exact ⟨⟨t,ne,r ∘ inj t,fun w => hr (inj t w)⟩,hl,fun i => ⟨hx i,hu t hi i,
    fun h v hv w hw => hh _ h i v hv w (hw.trans (by rw [hn]))⟩⟩

end
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
