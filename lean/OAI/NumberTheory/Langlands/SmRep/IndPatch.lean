module

public import OAI.NumberTheory.Langlands.SmRep.InductionCell

/-!
# Patching and extending induced vectors

The patching lemma `patch_cind` is about a subspace of a compact induction
closed under cutting off to double cosets (basis-many small right subgroups
suffice). A partial section on S which pointwise takes values in this
subspace, with compact support modulo H inside S, actually extends to
a member of the subspace. This is just finite clopen patching.

Allows controlling the support (inside an open set U). Used in two
ways: for the whole subspace and proper S (`extend_cind`), and for
subspaces and S = univ (`mem_of_patchable`).
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

open Topology.Langlands

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open Set _root_.Topology

variable [IsTopologicalGroup G]
variable {π : SmRep H} {f : H →ₜ* G} {K : Subgroup G}

set_option backward.isDefEq.respectTransparency.types false in
/-- Cutoff to one double coset. -/
def cutCell (π : SmRep H) (f : H →ₜ* G) (x : G) (hK : IsOpen (K : Set G)) :
    π.cind f →ₗ[ℂ] π.cind f := by
  classical
  refine
    { toFun := fun v => π.mkCind f
        (fun g => if g ∈ indCell f x K then π.evalCind f g v else 0) ?_ ?_ ?_
      map_add' := ?_
      map_smul' := ?_ }
  · intro h g
    rw [← IndCell.mk_eq_mk, IndCell.mk_mul_left, IndCell.mk_eq_mk, evalCind_mul]
    split
    · rfl
    · exact (map_zero _).symm
  · filter_upwards [π.smooth_cind f v, hK.mem_nhds K.one_mem] with k hv hk
    intro g
    have : g * k ∈ indCell f x K ↔ g ∈ indCell f x K := by
      rw [← IndCell.mk_eq_mk, IndCell.mk_mul_right _ _ hk, IndCell.mk_eq_mk]
    simp only [this, hv]
  · apply (boundedMod_cind v).mono
    intro g h e
    exact h (by simp [e])
  · intro v w
    refine π.ext_cind f fun g => ?_
    simp only [map_add, evalCind_mkCind]
    split <;> simp
  · intro c v
    refine π.ext_cind f fun g => ?_
    simp only [map_smul, evalCind_mkCind, RingHom.id_apply]
    split <;> simp

open Classical in
lemma evalCind_cutCell (x : G) (hK : IsOpen (K : Set G)) (g : G) (v : π.cind f) :
    π.evalCind f g (π.cutCell f x hK v) =
      if g ∈ indCell f x K then π.evalCind f g v else 0 := rfl

def Patchable (M : Submodule ℂ (π.cind f)) : Prop :=
  ∀ N ∈ 𝓝 (1 : G), ∃ K : Subgroup G, ∃ hK : IsOpen (K : Set G),
    (K : Set G) ⊆ N ∧ ∀ x w, w ∈ M → π.cutCell f x hK w ∈ M

variable {S U : Set G} {M : Submodule ℂ (π.cind f)}

lemma patch_cind (hM : Patchable M)
    (hs : ∀ h g, g ∈ S → f h * g ∈ S) (hu : ∀ h g, g ∈ U → f h * g ∈ U) (ho : IsOpen U)
    (v : G → π) (he : ∀ h g, g ∈ S → v (f h * g) = π.ρ h (v g))
    (hl : ∀ x ∈ S, ∀ᶠ g in 𝓝[S] x, v g = v x)
    (hc : ∃ C ⊆ S ∩ U, IsCompact C ∧
      ∀ g ∈ S, v g ≠ 0 → ∃ h, ∃ x ∈ C, g = f h * x)
    (hv : ∀ x ∈ S, ∃ w ∈ M, π.evalCind f x w = v x) :
    ∃ w ∈ M, (∀ x ∈ S, π.evalCind f x w = v x) ∧
      ∀ x, x ∉ U → π.evalCind f x w = 0 := by
  classical
  obtain ⟨C,hC,hCc,hvC⟩ := hc
  have local_patch (c : C) : ∃ K : Subgroup G, ∃ hK : IsOpen (K : Set G),
      ∃ w ∈ M, (∀ v ∈ M, π.cutCell f c hK v ∈ M) ∧ indCell f c.val K ⊆ U ∧
        ∀ x ∈ indCell f c.val K, x ∈ S → π.evalCind f x w = v x := by
    obtain ⟨cs,cu⟩ := hC c.property
    obtain ⟨w,hw,ec⟩ := hv _ cs
    obtain ⟨V,oV,cV,vV⟩ := mem_nhdsWithin.mp (hl _ cs)
    have lim : Tendsto (fun k => c.val * k) (𝓝 1) (𝓝 c.val) := by
      simpa using! (continuous_const (y := c.val) |>.mul continuous_id).tendsto 1
    obtain ⟨K,hK,hKN,hKM⟩ := hM _ (inter_mem
      (lim (inter_mem (ho.mem_nhds cu) (oV.mem_nhds cV))) (π.smooth_cind f w))
    refine ⟨K,hK,w,hw,hKM _,?_,?_⟩
    · rintro _ ⟨h,k,hk,rfl⟩
      rw [mul_assoc]
      exact hu _ _ (hKN hk).1.1
    · rintro _ ⟨h,k,hk,rfl⟩
      rw [mul_assoc]
      intro hx
      have hxs : c.val * k ∈ S := by simpa using hs h⁻¹ _ hx
      have vx : v (c.val * k) = v c := vV ⟨(hKN hk).1.2,hxs⟩
      rw [evalCind_mul, (hKN hk).2, ec, he _ _ hxs, vx]
  choose K hK w hw hcut hU eq using local_patch
  let D (c : C) := indCell f c.val (K c)
  obtain ⟨s,hcov⟩ := hCc.elim_finite_subcover D
    (by
      intro c
      have := ((IndCell.locallyConstant f (hK c)).isClopen_fiber (IndCell.mk f _ c.val)).isOpen
      simpa only [IndCell.mk_eq_mk] using! this)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, mem_indCell_self ..⟩)
  have patch (t : Finset C) :
      ∃ w ∈ M, (∀ x ∈ S, (v x = 0 ∨ ∃ c ∈ t, x ∈ D c) → π.evalCind f x w = v x) ∧
        ∀ x, x ∉ U → π.evalCind f x w = 0 := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨0,M.zero_mem,?_,fun _ _ => map_zero _⟩
      rintro x _ (e | ⟨c,hc,_⟩)
      · rw [map_zero, e]
      · simp at hc
    | @insert c t _ ih =>
      obtain ⟨z,hz,ez,uz⟩ := ih
      refine ⟨_, M.add_mem hz (hcut c _ (M.sub_mem (hw c) hz)), ?_, ?_⟩
      · intro x hx h
        rw [map_add, evalCind_cutCell]
        split
        · next hh =>
            rw [map_sub, eq c x hh hx, add_sub_cancel]
        · next hh =>
            rw [add_zero]
            apply ez x hx
            rcases h with e | ⟨c',hc',hx'⟩
            · exact .inl e
            · rcases Finset.mem_insert.mp hc' with rfl | hc'
              · exact (hh hx').elim
              · exact .inr ⟨c',hc',hx'⟩
      · intro x hx
        rw [map_add, evalCind_cutCell, ite_eq_right (fun hh => hx (hU c hh)), add_zero]
        exact uz x hx
  obtain ⟨z,hz,ez,uz⟩ := patch s
  refine ⟨z,hz,?_,uz⟩
  intro g hg
  by_cases h : v g = 0
  · exact ez g hg (.inl h)
  obtain ⟨a,x,hx,rfl⟩ := hvC g hg h
  have xs := (hC hx).1
  obtain ⟨c,hcs,xc⟩ := mem_iUnion₂.mp (hcov hx)
  rw [evalCind_mul, he a x xs, ez x xs (.inr ⟨c,hcs,xc⟩)]

lemma mem_of_patchable (hM : Patchable M) (v : π.cind f)
    (hv : ∀ x, ∃ w ∈ M, π.evalCind f x w = π.evalCind f x v) : v ∈ M := by
  obtain ⟨C,hC,h⟩ := π.compact_cind f v
  obtain ⟨w,hw,e,_⟩ := patch_cind hM (S := univ)
    (fun _ _ _ => mem_univ _) (fun _ _ _ => mem_univ _) isOpen_univ
    (fun x => π.evalCind f x v) (fun a b _ => evalCind_mul ..)
    (fun x _ => by rw [nhdsWithin_univ]; exact (π.locallyConstant_cind f v).eventually_eq x)
    ⟨C, by simp, hC, fun g _ => h g⟩ (fun x _ => hv x)
  rwa [← π.ext_cind f (fun x => e x (mem_univ x))]

lemma surjective_of_patchable {V : Type} [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] π.cind f) (hM : Patchable (LinearMap.range T))
    (h : ∀ x, Function.Surjective ((π.evalCind f x).comp T)) :
    Function.Surjective T := by
  intro v
  apply mem_of_patchable hM v
  intro x
  obtain ⟨w,hw⟩ := h x (π.evalCind f x v)
  exact ⟨T w,⟨w,rfl⟩,hw⟩

variable [T2Space G] [TotallyDisconnectedSpace G] [LocallyCompactSpace G]

lemma patchable_top : Patchable (π := π) (f := f) ⊤ := by
  intro N hN
  obtain ⟨K,hK,h⟩ := exists_isCO_le hN
  exact ⟨K,hK.isOpen,h,fun _ _ _ => Submodule.mem_top⟩

lemma range_evalCind (x : G) (a : π) :
    (∃ w, π.evalCind f x w = a) ↔
      ∀ᶠ h in comap f (𝓝 (1 : G)), π.ρ h a = a := by
  constructor
  · rintro ⟨w,rfl⟩
    have lim : Tendsto (fun h => f h * x) (comap f (𝓝 (1 : G))) (𝓝 x) := by
      simpa using! (show Tendsto f (comap f (𝓝 (1 : G))) (𝓝 1) from tendsto_comap).mul
        (tendsto_const_nhds (x := x))
    filter_upwards [lim.eventually ((π.locallyConstant_cind f w).eventually_eq x)] with h hh
    exact (π.evalCind_mul f h x w).symm.trans hh
  · rintro ⟨N,hN,ha⟩
    have lim : Tendsto (fun k => x * k * x⁻¹) (𝓝 1) (𝓝 (1 : G)) := by
      simpa using! (show Continuous (fun k => x * k * x⁻¹) by fun_prop).tendsto 1
    obtain ⟨K,hK,h⟩ := exists_isCO_le (lim hN)
    have hx : a ∈ π.fixed (indStab f x K) := by
      intro g hg
      have : x * (x⁻¹ * f g * x) * x⁻¹ ∈ N := h (mem_indStab.mp hg)
      exact ha (show f g ∈ N by simpa [mul_assoc] using this)
    exact ⟨_, indSingle_self hK ⟨a,hx⟩⟩

lemma extend_cind
    (hs : ∀ h g, g ∈ S → f h * g ∈ S) (hu : ∀ h g, g ∈ U → f h * g ∈ U) (ho : IsOpen U)
    (v : G → π) (he : ∀ h g, g ∈ S → v (f h * g) = π.ρ h (v g))
    (hl : ∀ x ∈ S, ∀ᶠ g in 𝓝[S] x, v g = v x)
    (hc : ∃ C ⊆ S ∩ U, IsCompact C ∧
      ∀ g ∈ S, v g ≠ 0 → ∃ h, ∃ x ∈ C, g = f h * x) :
    ∃ w : π.cind f, (∀ x ∈ S, π.evalCind f x w = v x) ∧
      ∀ x, x ∉ U → π.evalCind f x w = 0 := by
  have val : ∀ x ∈ S, ∃ w ∈ (⊤ : Submodule ℂ (π.cind f)), π.evalCind f x w = v x := by
    intro x hx
    simp only [Submodule.mem_top, true_and, range_evalCind]
    have lim : Tendsto (fun h => f h * x) (comap f (𝓝 (1 : G))) (𝓝[S] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun h => hs h x hx⟩
      simpa using! (show Tendsto f (comap f (𝓝 (1 : G))) (𝓝 1) from tendsto_comap).mul
        (tendsto_const_nhds (x := x))
    filter_upwards [lim.eventually (hl x hx)] with h hh
    exact (he h x hx).symm.trans hh
  obtain ⟨w,_,hw⟩ := patch_cind patchable_top hs hu ho v he hl hc val
  exact ⟨w,hw⟩

end OAI.NumberTheory.Langlands.SmRep
