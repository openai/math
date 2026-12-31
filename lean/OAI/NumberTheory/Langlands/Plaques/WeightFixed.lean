module

public import OAI.NumberTheory.Langlands.Plaques.WeightAction
import OAI.NumberTheory.Langlands.Plaques.WeightFD

/-!
# Fixed weights via fixed chips
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Plaques

open Set MulOpposite

variable {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
  (P : Plaques J D) (K : Subgroup J)

/-- (K)-fixed vectors. -/
def weightsFixed : Submodule ℂ P.weights :=
  (fixedFun K).comap P.weights.subtype

lemma chip_fixed {s} (hs : s ∈ P.small) (hf : Fixed K s) :
    P.chip hs ∈ P.weightsFixed K := by
  intro j hj
  change act j (ind s) = ind s
  rw [act_ind,hf j hj]

lemma weightsFixed_closed : IsClosed (P.weightsFixed K : Set P.weights) := by
  change IsClosed {x : P.weights | ∀ j ∈ K, act j x.val = x.val}
  simp only [ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((act j).continuous.comp continuous_subtype_val) continuous_subtype_val

variable {P}

private lemma finite_patches {y : BFun D} (hy : y ∈ P.simple) :
    ∃ t : Finset (Set D × ℂ), (∀ d, ∃ i ∈ t, d ∈ i.1) ∧
      ∀ i ∈ t, i.1 ∈ P.large ∧ (i.2 ≠ 0 → i.1 ∈ P.small) ∧
        ∀ d ∈ i.1, y d = i.2 := by
  classical
  induction hy using Submodule.span_induction with
  | zero => exact ⟨{(univ,0)}, by simp, by simp [P.alg.univ_mem]⟩
  | mem _ h =>
    obtain ⟨s,hs,rfl⟩ := h
    refine ⟨{(s,1),(sᶜ,0)}, ?_,?_⟩
    · intro d
      by_cases hd : d ∈ s
      · exact ⟨(s,1), by simp,hd⟩
      · exact ⟨(sᶜ,0), by simp,hd⟩
    · intro i hi
      simp at hi
      rcases hi with rfl | rfl
      · exact ⟨P.sub hs,fun _ => hs, fun _ hd => by simp [ind_apply,hd]⟩
      · exact ⟨P.alg.compl_mem (P.sub hs), by simp, fun _ hd => indicator_of_notMem hd (fun _ => (1:ℂ))⟩
  | smul c y _ ih =>
    obtain ⟨t,cov,h⟩ := ih
    refine ⟨t.image fun i => (i.1,c * i.2),fun d => ?_,?_⟩
    · obtain ⟨i,hi,hd⟩ := cov d
      exact ⟨_,Finset.mem_image_of_mem _ hi,hd⟩
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨a,b,g⟩ := h j hj
      exact ⟨a,fun ne => b (right_ne_zero_of_mul ne),fun d hd => by simp [g d hd]⟩
  | add x y _ _ ih jh =>
    obtain ⟨s,c,h⟩ := ih
    obtain ⟨t,c',h'⟩ := jh
    refine ⟨(s ×ˢ t).image fun (i,j) => (i.1 ∩ j.1,i.2+j.2), fun d => ?_,?_⟩
    · obtain ⟨i,hi,a⟩ := c d
      obtain ⟨j,hj,b⟩ := c' d
      have hab : (i,j) ∈ s ×ˢ t := Finset.mem_product.mpr ⟨hi,hj⟩
      exact ⟨_,Finset.mem_image_of_mem _ hab,a,b⟩
    · intro k hk
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
      obtain ⟨a,b,g⟩ := h i hi
      obtain ⟨a',b',g'⟩ := h' j hj
      have h₀ := P.alg.inter_mem a a'
      refine ⟨h₀,fun (ne : i.2+j.2 ≠ 0) => ?_,fun d hd => by simp [g d hd.1,g' d hd.2]⟩
      by_cases hz : i.2 = 0
      · rw [hz,zero_add] at ne
        exact P.mono h₀ (b' ne) inter_subset_right
      · exact P.mono h₀ (b hz) inter_subset_left


variable (P) [IsTopologicalGroup J]

lemma mem_weightsFixed {x : P.weights} :
    x ∈ P.weightsFixed K ↔ ∀ j ∈ K, P.rep j x = x :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

lemma weightsFixed_eq (hc : IsCompact (K : Set J)) :
    P.weightsFixed K =
      (Submodule.span ℂ {x | ∃ (s : Set D) (h : s ∈ P.small), Fixed K s ∧ x = P.chip h}).topologicalClosure := by
  classical
  refine le_antisymm ?_ (Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr (by rintro _ ⟨_,hs,h,rfl⟩; exact P.chip_fixed K hs h))
    (P.weightsFixed_closed K))
  let V : Submodule ℂ P.weights := Submodule.span ℂ
    {x | ∃ (s : Set D) (h : s ∈ P.small), Fixed K s ∧ x = P.chip h}
  intro x hx
  change x ∈ closure (V : Set _)
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let r := ε/2
  have hr : 0 < r := half_pos hε
  obtain ⟨y,hy,b⟩ := Metric.mem_closure_iff.mp x.property.1 r hr

  have near (d : D) : ‖x.val d - y d‖ ≤ r :=
    (norm_apply_le _ d).trans (show ‖x.val - y‖ ≤ r from (dist_eq_norm x.val y ▸ b.le))
  obtain ⟨t,cov,h⟩ := finite_patches hy
  suffices ∀ u ⊆ t, ∃ s ∈ P.small, Fixed K s ∧
      (∀ i ∈ u, i.2 ≠ 0 → i.1 ⊆ s) ∧
      ∃ z ∈ V, (∀ d ∈ s, ‖x.val d - z.val d‖ ≤ r) ∧ ∀ d ∉ s, z.val d = 0 by
    obtain ⟨s,_,_,sub,z,hz,good,out⟩ := this t (Finset.Subset.refl _)
    refine ⟨z,hz,?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    apply norm_le hr.le
    intro d
    change ‖x.val d - z.val d‖ ≤ r
    by_cases hd : d ∈ s
    · exact good d hd
    obtain ⟨i,hi,e⟩ := cov d
    have hi' : i.2 = 0 := by_contra fun ne => hd (sub i hi ne e)
    simpa [(h i hi).2.2 d e,hi',out d hd] using near d
  intro u hu
  induction u using Finset.induction_on with
  | empty => exact ⟨_,P.ring.empty_mem,fun _ _ => rfl, by simp, 0,V.zero_mem, by simp, by simp⟩
  | @insert i u _ ih =>
    obtain ⟨hi,hu⟩ := Finset.insert_subset_iff.mp hu
    obtain ⟨s,hs,f,sub,z,hz,g,out⟩ := ih hu
    by_cases ne : i.2 = 0
    · refine ⟨s,hs,f,fun j hj => ?_,z,hz,g,out⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simp [ne]
      · exact sub j hj
    let a := flood K i.1
    have ha := flood_small hc ((h i hi).2.1 ne)
    have fa : Fixed K a := fixed_flood _ _
    have m : a \ s ∈ P.small := P.ring.sdiff_mem ha hs
    have fm : Fixed K (a \ s) := fun j hj => by rw [preimage_sdiff, fa j hj, f j hj]
    refine ⟨a ∪ s,P.ring.union_mem ha hs,fun j hj => by rw [preimage_union,fa j hj,f j hj],
      fun j hj hne => ?_,z + i.2 • P.chip m,V.add_mem hz (V.smul_mem _
        (Submodule.subset_span ⟨_,m,fm,rfl⟩)), ?_,?_⟩
    · rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (subset_flood ..).trans subset_union_left
      · exact (sub j hj hne).trans subset_union_right
    · intro d hd
      by_cases ds : d ∈ s
      · simpa [chip_val,ind_apply,ds] using g d ds
      have da : d ∈ a := hd.resolve_right ds
      obtain ⟨j,hj,e⟩ := mem_flood.mp da
      have hfx : x.val (op j • d) = x.val d := congrArg (fun y => y d) (hx j hj)
      simpa [(h i hi).2.2 _ e,hfx,chip_val,ind_apply,ds,da,out d ds] using near (op j • d)

    · intro d hd
      have da : d ∉ a := fun h => hd (.inl h)
      have ds : d ∉ s := fun h => hd (.inr h)
      simp [chip_val,ind_apply,da,out d ds]

/-- Test on chips of a fixed level. -/
lemma fixed_test (hc : IsCompact (K : Set J))
    (q : P.weights → Prop) (cl : IsClosed {x | q x})
    (zero : q 0)
    (chip : ∀ s (h : s ∈ P.small), Fixed K s → q (P.chip h))
    (add : ∀ x y, q x → q y → q (x+y))
    (mul : ∀ (a : ℂ) x, q x → q (a • x)) {x : P.weights}
    (hx : x ∈ P.weightsFixed K) : q x := by
  rw [weightsFixed_eq _ _ hc] at hx
  apply closure_minimal _ cl hx
  intro z hz
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨_,hs,h,rfl⟩ := h
    exact chip _ hs h
  | zero => exact zero
  | add _ _ _ _ hx hy => exact add _ _ hx hy
  | smul _ _ _ hx => exact mul _ _ hx

open _root_.Topology

lemma fixed_in_ambient (hc : IsCompact (K : Set J)) (ho : (K : Set J) ∈ 𝓝 1) :
    (P.weightsFixed K).map P.weights.subtype =
      (Submodule.span ℂ (ind '' {s | s ∈ P.small ∧ Fixed K s})).topologicalClosure := by
  let V := (Submodule.span ℂ (ind '' {s | s ∈ P.small ∧ Fixed K s})).topologicalClosure
  have le : V ≤ P.simple.topologicalClosure :=
    Submodule.topologicalClosure_mono (Submodule.span_mono (image_mono (fun _ h => h.1)))
  have fx : V ≤ fixedFun K := by
    apply Submodule.topologicalClosure_minimal
    · rw [Submodule.span_le]
      rintro _ ⟨s,⟨hs,h⟩,rfl⟩
      exact P.chip_fixed K hs h

    · change IsClosed {x : BFun D | ∀ j ∈ K, act j x = x}
      simp only [ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (act _).continuous continuous_id'
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    refine P.fixed_test K hc (fun x => x.val ∈ V) ?_ V.zero_mem ?_
      (fun _ _ => V.add_mem) (fun _ _ => V.smul_mem _) hx
    · exact (Submodule.isClosed_topologicalClosure _).preimage continuous_subtype_val
    · exact fun s hs h => Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨_,⟨hs,h⟩,rfl⟩)
  · intro x hx
    exact ⟨⟨x,le hx,Filter.mem_of_superset ho (fx hx)⟩, fx hx,rfl⟩

end OAI.NumberTheory.Langlands.Plaques
