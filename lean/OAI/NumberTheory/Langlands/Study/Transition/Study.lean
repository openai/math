module

public import OAI.NumberTheory.Langlands.BLine.BoxImage
public import OAI.NumberTheory.Langlands.Study

/-!
# Study admissibility under change of chart

A local homeomorphism is enough, respecting classical points, harmonic and
regular germs. No overconvergence assumption on a whole study region is
needed. Stars themselves transport when restricted to this region.
-/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.Study

open BLine

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Transition data from one study into another. The harmonic condition is
only needed forward (for the gauge property). -/
structure Transition (S T : Study K) where
  e : OpenPartialHomeomorph (BLine K) (BLine K)
  source : e.source ⊆ S.region
  target : e.target ⊆ T.region
  shift : K → K
  back : K → K
  pt_shift {a} : pt a ∈ e.source → pt (shift a) = e (pt a)
  pt_back {a} : pt a ∈ e.target → pt (back a) = e.symm (pt a)
  harm {y h} : y ∈ e.target → HarmAt (e.symm y) h → HarmAt y (h ∘ back)
  reg {x f} : x ∈ e.source → f ∈ S.germ x → f ∘ back ∈ T.germ (e x)
  reg_back {x f} : x ∈ e.source → f ∈ T.germ (e x) → f ∘ shift ∈ S.germ x

namespace Transition

variable {S T : Study K} (t : Transition S T) {a : K}

theorem back_shift (ha : pt a ∈ t.e.source) : t.back (t.shift a) = a := by
  have h : pt (t.shift a) ∈ t.e.target := t.pt_shift ha ▸ t.e.map_source ha
  apply pt_injective
  rw [t.pt_back h, t.pt_shift ha, t.e.left_inv ha]

theorem shift_back (ha : pt a ∈ t.e.target) : t.shift (t.back a) = a := by
  have h : pt (t.back a) ∈ t.e.source := t.pt_back ha ▸ t.e.map_target ha
  apply pt_injective
  rw [t.pt_shift h, t.pt_back ha, t.e.right_inv ha]

theorem open_shift (ha : pt a ∈ t.e.source) :
    𝓝 (t.shift a) ≤ Filter.map t.shift (𝓝 a) := by
  rw [← cn_pt, ← cn_pt a, t.pt_shift ha]
  rintro s ⟨v, hv, h⟩
  refine ⟨_, t.e.image_mem_nhds ha (inter_mem hv (t.e.open_source.mem_nhds ha)), ?_⟩
  rintro z ⟨x, ⟨hv', hx⟩, e⟩
  have hz : pt z ∈ t.e.target := e ▸ t.e.map_source hx
  have e' : pt (t.back z) = x := by rw [t.pt_back hz, ← e, t.e.left_inv hx]
  have hs : t.shift (t.back z) ∈ s := h (show pt (t.back z) ∈ v by rwa [e'])
  rwa [t.shift_back hz] at hs

variable [IsAlgClosed K] (A : T.Star) (hA : A.dom.set ⊆ t.e.target)
include hA

theorem shift_mem (ha : pt a ∈ (A.dom.pull t.e hA).set) : pt (t.shift a) ∈ A.dom.set := by
  obtain ⟨hs, hm⟩ := (A.dom.mem_pull t.e hA).mp ha
  rwa [t.pt_shift hs]

theorem regOn {f : K → K} (hf : T.RegOn A.dom.set f) :
    S.RegOn (A.dom.pull t.e hA).set (f ∘ t.shift) := by
  intro x hx
  obtain ⟨hs, hm⟩ := (A.dom.mem_pull t.e hA).mp hx
  exact t.reg_back hs (hf _ hm)

/-- Star transported across the transition, if the star lies in the target. -/
def star : S.Star where
  dom := A.dom.pull t.e hA
  region := fun _ h => t.source ((A.dom.mem_pull t.e hA).mp h).1
  base := A.base
  outer_le := A.outer_le
  center_le := A.center_le
  z := A.z ∘ t.shift
  u := A.u ∘ t.shift
  reg_z := t.regOn A hA A.reg_z
  reg_u := t.regOn A hA A.reg_u
  proj := A.proj ∘ t.e
  continuous_proj := A.continuous_proj.comp
    (t.e.continuousOn.mono fun _ h => ((A.dom.mem_pull t.e hA).mp h).1)
    fun _ h => ((A.dom.mem_pull t.e hA).mp h).2
  proj_pt _ h := by
    rw [Function.comp_apply, ← t.pt_shift ((A.dom.mem_pull t.e hA).mp h).1]
    exact A.proj_pt _ (t.shift_mem A hA h)
  maps_proj _ h := A.maps_proj ((A.dom.mem_pull t.e hA).mp h).2
  proj_bd h := (A.proj_bd ((A.dom.mem_pull t.e hA).mp h).2).trans (A.dom.bd_pull t.e hA h).symm
  F := A.F
  coeff_le := A.coeff_le
  monic := A.monic
  degree_pos := A.degree_pos
  equation _ h := A.equation _ (t.shift_mem A hA h)
  surj h e := by
    obtain ⟨x, hx, hz, hu⟩ := A.surj h e
    use t.back x
    rw [t.pt_back (hA hx), A.dom.set_pull, Function.comp_apply,
      Function.comp_apply, t.shift_back (hA hx)]
    exact ⟨⟨_, hx, rfl⟩, hz, hu⟩
  inj hx hy hz hu := by
    have h := A.inj (t.shift_mem A hA hx) (t.shift_mem A hA hy) hz hu
    rw [← t.back_shift ((A.dom.mem_pull t.e hA).mp hx).1,
      ← t.back_shift ((A.dom.mem_pull t.e hA).mp hy).1, h]
  deriv_bound := by
    obtain ⟨c, hc, h⟩ := A.deriv_bound
    exact ⟨c, hc, fun _ hx => h _ (t.shift_mem A hA hx)⟩
  open_z _ h := by
    rw [← map_map]
    exact (A.open_z _ (t.shift_mem A hA h)).trans
      (map_mono (t.open_shift ((A.dom.mem_pull t.e hA).mp h).1))

theorem approx {f g} (hf : A.Approx f)
    (e : ∀ a, pt a ∈ t.e.source → g a = f (t.shift a)) : (t.star A hA).Approx g := by
  intro ε hε
  obtain ⟨m, p, q, b, c, hc, h⟩ := hf ε hε
  refine ⟨m, p, q, b ∘ t.shift, c, hc, ?_⟩
  intro a ha
  rw [e a ((A.dom.mem_pull t.e hA).mp ha).1]
  exact h _ (t.shift_mem A hA ha)

theorem gauged (hg : A.Gauged) : (t.star A hA).Gauged := by
  intro u hu
  have hv : HarmOn A.dom.set (u ∘ t.back) := by
    intro y hy
    apply t.harm (hA hy)
    apply hu
    change t.e.symm y ∈ (A.dom.pull t.e hA).set
    rw [A.dom.set_pull]
    exact ⟨_, hy, rfl⟩
  obtain ⟨c, n, b, f, hf, e⟩ := hg _ hv
  refine ⟨c, n, b, fun i => f i ∘ t.shift, fun i => ?_, fun a ha => ?_⟩
  · obtain ⟨h, d, hd, hf'⟩ := hf i
    exact ⟨t.approx A hA h (fun _ _ => rfl), d, hd, fun _ ha => hf' _ (t.shift_mem A hA ha)⟩
  · have h := e _ (t.shift_mem A hA ha)
    rw [Function.comp_apply, t.back_shift ((A.dom.mem_pull t.e hA).mp ha).1] at h
    exact h

theorem covers {b : Box K} (hc : A.Covers b) (hb : b.set ⊆ t.e.target) :
    (t.star A hA).Covers (b.pull t.e hb) := by
  constructor
  · intro x hx
    obtain ⟨hs, he⟩ := (b.mem_pull t.e hb).mp hx
    exact (A.dom.interior_pull t.e hA hs).mpr (hc.1 he)
  · intro x hx
    exact hc.2 _ ((b.mem_pull t.e hb).mp hx).2

omit hA

theorem pull_subset {b : Box K} {V : Set (BLine K)}
    (h : b.set ⊆ t.e.target ∩ t.e.symm ⁻¹' V) :
    (b.pull t.e (h.trans inter_subset_left)).set ⊆ V := by
  rw [b.set_pull]
  rintro _ ⟨_, hy, rfl⟩
  exact (h hy).2

theorem expandable {b : Box K} (h : T.Expandable b) (hb : b.set ⊆ t.e.target) :
    S.Expandable (b.pull t.e hb) := by
  intro V hV hsub
  rw [b.set_pull] at hsub
  obtain ⟨A, hA, hc⟩ := h _ (t.e.isOpen_inter_preimage_symm hV)
    (subset_inter hb (image_subset_iff.mp hsub))
  have ht := hA.trans inter_subset_left
  exact ⟨t.star A ht, t.pull_subset hA, t.covers A ht hc hb⟩

/-- Spot pulls back. -/
theorem spot {x} (hx : x ∈ t.e.source) (h : T.Spot (t.e x)) : S.Spot x := by
  classical
  have hw {V : Set (BLine K)} (hV : V ∈ 𝓝 x) :
      t.e.target ∩ t.e.symm ⁻¹' V ∈ 𝓝 (t.e x) :=
    inter_mem (t.e.open_target.mem_nhds (t.e.map_source hx))
      (t.e.symm.continuousAt (t.e.map_source hx) (by rwa [t.e.left_inv hx]))
  constructor
  · intro s hs V hV
    have hs' : ∀ g ∈ s.image (fun f => f ∘ t.back), g ∈ T.germ (t.e x) := by
      intro g hg
      obtain ⟨_, hf, rfl⟩ := Finset.mem_image.mp hg
      exact t.reg hx (hs _ hf)
    obtain ⟨A, hn, hA, hg, happrox⟩ := h.approx _ hs' _ (hw hV)
    have ht := hA.trans inter_subset_left
    refine ⟨t.star A ht, (A.dom.nhds_pull t.e ht hx).mpr hn, t.pull_subset hA,
      t.gauged A ht hg, ?_⟩
    intro f hf
    have hf' := happrox _ (Finset.mem_image_of_mem _ hf)
    exact t.approx A ht hf' fun _ ha => congrArg f (t.back_shift ha).symm
  · intro V hV
    obtain ⟨b, hn, hb, he⟩ := h.expand _ (hw hV)
    have ht := hb.trans inter_subset_left
    exact ⟨b.pull t.e ht, (b.nhds_pull t.e ht hx).mpr hn, t.pull_subset hb, t.expandable he ht⟩

end Transition
end OAI.NumberTheory.Langlands.Study
