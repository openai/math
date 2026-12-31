module

public import OAI.NumberTheory.Langlands.Plaques.WeightExtension

/-!
# Testing criterion on step weights

Variant of WeightExtension, without closedness, for calibrating
laws on finite requests.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Plaques

open Set Filter _root_.Topology MeasureTheory

variable {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
    {P : Plaques J D} {U : Subgroup J} {O : Set J}

variable (P)

def bit {s : Set D} (h : s ∈ P.small) : P.simple := ⟨ind s, P.ind_mem_simple h⟩

def launch : P.simple →ₗ[ℂ] P.weights :=
  Submodule.inclusion P.simple_le_weights

lemma launch_bit {s} (h : s ∈ P.small) : P.launch (P.bit h) = P.chip h := rfl

def coinsRep : J →* Module.End ℂ P.simple where
  toFun j := (act j).toLinearMap.restrict (fun _ => P.act_simple j)
  map_one' := LinearMap.ext fun _ => Subtype.ext (act_one _)
  map_mul' _ _ := LinearMap.ext fun _ => Subtype.ext (act_mul ..)

lemma coinsRep_bit (j) {s} (h : s ∈ P.small) :
    P.coinsRep j (P.bit h) = P.bit (P.trans_small h j) :=
  Subtype.ext (act_ind ..)

lemma bit_union {s t : Set D} (hs : s ∈ P.small) (ht : t ∈ P.small)
    (h : Disjoint s t) :
    P.bit (P.ring.union_mem hs ht) = P.bit hs + P.bit ht :=
  Subtype.ext (congrArg (fun z : P.weights => z.val) (P.chip_union hs ht h))

@[simp] lemma bit_empty : P.bit P.ring.empty_mem = 0 :=
  Subtype.ext (congrArg (fun z : P.weights => z.val) P.chip_empty)

lemma bit_test (q : P.simple → Prop)
    (h0 : q 0) (hi : ∀ s (h : s ∈ P.small), q (P.bit h))
    (ha : ∀ x y, q x → q y → q (x+y)) (hm : ∀ (c : ℂ) x, q x → q (c • x))
    (x : P.simple) : q x := by
  exact Submodule.span_induction (p := fun x h => q ⟨x,h⟩)
    (by rintro _ ⟨s,h,rfl⟩; exact hi s h) h0
    (fun _ _ _ _ => ha _ _) (fun c _ _ => hm c _) x.property

/-- Extension/testing criterion with arbitrarily small level. -/
lemma token_test (q : P.simple → Prop) (h0 : q 0)
    (ha : ∀ x y, q x → q y → q (x+y)) (hm : ∀ (c : ℂ) x, q x → q (c • x))
    (test : ∀ s ∈ 𝓝 (1:J), ∃ (U : Subgroup J) (O : Set J), (U : Set J) ⊆ s ∧
      P.Colorable U (O \ U) ∧ ∀ a (h : P.Coin U O a), q (P.bit h.small))
    (x) : q x := by
  apply P.bit_test q h0 _ ha hm x
  intro b hb
  obtain ⟨U,O,sub,⟨n,z,hz,_,cover⟩,tests⟩ := test _ (P.smooth (P.sub hb))
  suffices ∀ t : Finset (Fin n), ∀ a (h : a ∈ P.small), Fixed U a →
      a ⊆ ⋃ i ∈ t, z i → q (P.bit h) by
    exact this Finset.univ b hb (fun _ hj => sub hj) (by simp [cover])
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro a h _ e
    simp at e
    subst a
    simpa
  | @insert i t _ ih =>
    intro a h hf e
    have c : P.Coin U O (a ∩ z i) :=
      ⟨P.mono (P.alg.inter_mem (P.sub h) (hz i).1) h inter_subset_left,
       fun j hj => by rw [preimage_inter,hf j hj,(hz i).2.1 j hj],
       fun j hj => ((hz i).2.2 j hj).mono inter_subset_right (preimage_mono inter_subset_right)⟩
    have d := ih (a \ z i)
      (P.mono (P.alg.sdiff_mem (P.sub h) (hz i).1) h sdiff_subset)
      (fun j hj => by rw [preimage_sdiff,hf j hj,(hz i).2.1 j hj]) (by
        intro d hd
        obtain ⟨l,hl,h⟩ := mem_iUnion₂.mp (e hd.1)
        rcases Finset.mem_insert.mp hl with rfl|hl
        · exact (hd.2 h).elim
        · exact mem_iUnion₂.mpr ⟨l,hl,h⟩)
    have k := ha _ _ (tests _ c) d
    rw [← P.bit_union] at k
    · simpa using k
    · exact disjoint_left.mpr fun _ h h' => h'.2 h.2

end OAI.NumberTheory.Langlands.Plaques
