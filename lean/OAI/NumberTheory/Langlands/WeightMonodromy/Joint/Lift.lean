module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Monodromy
import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.PureElement

/-!
# Lifting compact representations (Z:joint)

For a centered tuple X of Γ-representations, let K be a compact form of
the group G¹. We lift every irreducible continuous representation P of K
to an algebraic representation Y of G, homogeneous with respect to the
central cocharacter, and built from the blocks X. We conclude the precise
properties of the restriction Z of Y to Γ that we need.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint

open LAG
open scoped EndTopology

/-- Stone-Weierstrass input. -/
class CompactGeneration : Prop where
  simple {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [CompactSpace K] [T2Space K]
      (p : FRep ℂ K → Prop)
      (one : p 1)
      (tensor : ∀ A B, p A → p B → p (A.tensor B))
      (dual : ∀ A, p A → p A.dual)
      (embeds : ∀ A B, p A → B.Embeds A → p B)
      {I : Type} [Finite I]
      (X : I → FRep ℂ K)
      (hX : ∀ i, p (X i))
      (hcont : ∀ i, (X i).IsContinuous)
      (hsep : ∀ g : K, (∀ i, (X i).ρ g = 1) → g = 1)
      (A : FRep ℂ K) (hc : A.IsContinuous) (hs : A.Simple) : p A

variable {Γ : Type} [Group Γ] {I : Type}

/-- Built from tensor words in the tuple, with signed degree; allows subrepresentations. -/
inductive Word (X : I → FRep ℂ Γ) (w : I → ℤ) : ℤ → FRep ℂ Γ → Prop
  | one : Word X w 0 1
  | block (i : I) : Word X w (w i) (X i)
  | tensor {b c} {A B} : Word X w b A → Word X w c B → Word X w (b+c) (A.tensor B)
  | dual {b} {A} : Word X w b A → Word X w (-b) A.dual
  | embeds {b} {A B} : Word X w b A → B.Embeds A → Word X w b B

variable {X : I → FRep ℂ Γ} {w : I → ℤ} {d : I} {K : Subgroup (G1 X d)}

/-- Output of lifting. -/
structure LiftProperties (w : I → ℤ) (P : FRep ℂ K) (b : ℤ) (Z : FRep ℂ Γ) : Prop where
  word : Word X w b Z
  simple : Z.Simple
  trace (q : ℝ) (hq : 0 < q) (g : Γ) (x : K) (hx : Represents w q g x) :
    P.char x = (q ^ (-(b : ℝ) / 2) : ℝ) • Z.char g
  tate (m : ℤ) (h : ∀ g, Z.char g = ((ν X d (rep X g)) ^ m).val) :
    P.char = 1

namespace Centered

variable {h : Centered X w d} {b c : ℤ} {A B : FRep ℂ (G X)}

namespace Homogeneous

variable (h) in
lemma one : h.Homogeneous 0 1 := by
  intro z
  rw [zpow_zero, Units.val_one, one_smul]
  rfl

lemma tensor (ha : h.Homogeneous b A) (hb : h.Homogeneous c B) :
    h.Homogeneous (b+c) (A.tensor B) := by
  intro z
  rw [FRep.ρ_tensor, ha, hb, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    TensorProduct.map_one, smul_smul, zpow_add, Units.val_mul]

lemma dual (ha : h.Homogeneous b A) : h.Homogeneous (-b) A.dual := by
  intro z
  rw [FRep.ρ_dual, ← map_inv, ha, inv_zpow, zpow_neg, map_smul]
  rfl

lemma sub (ha : h.Homogeneous b A) (S : A.Subrep) : h.Homogeneous b (A.sub S) :=
  fun z => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (ha z) x.val)

end Homogeneous

variable (K) in
private def incl : K →* G X := (G1 X d).subtype.comp K.subtype

private lemma stable (hK : CompactForm K) (hA : A.Algebraic) (ha : h.Homogeneous b A) :
    Function.Surjective (A.compSub (incl K)) := by
  have hk : ZDense ℂ (Set.range K.subtype) := by
    change ZDense ℂ (K.subtype.range : Set (G1 X d))
    rw [Subgroup.range_subtype]
    exact hK.zDense
  exact ((hA.comp _ (regular_subgroup_subtype _)).compSub_surjective hk).comp
    (h.compSub_surjective ha)

variable (h) in
private def Liftable (P : FRep ℂ K) : Prop :=
  ∃ b A, h.Homogeneous b A ∧ A.Algebraic ∧ Word X w b (A.comp (rep X)) ∧ P.Iso (A.comp (incl K))

variable {P Q : FRep ℂ K}

variable (h K) in
private theorem liftable_one : Liftable h (1 : FRep ℂ K) :=
  ⟨0, 1, .one h, FRep.algebraic_one, Word.one, FRep.Iso.refl _⟩

variable (h K) in
private theorem liftable_block (i : I) : Liftable h ((block X i).comp (incl K)) :=
  ⟨_, _, h.homogeneous_block i, block_algebraic X i,
    by rw [block_comp]; exact Word.block i, FRep.Iso.refl _⟩

private theorem Liftable.tensor (hp : Liftable h P) (hq : Liftable h Q) :
    Liftable h (P.tensor Q) := by
  obtain ⟨b, A, ha, ha', hwa, ia⟩ := hp
  obtain ⟨c, B, hb, hb', hwb, ib⟩ := hq
  refine ⟨_, _, ha.tensor hb, ha'.tensor hb', ?_, ?_⟩
  · rw [FRep.comp_tensor]
    exact hwa.tensor hwb
  · rw [FRep.comp_tensor]
    exact ia.tensor ib

private theorem Liftable.dual (hp : Liftable h P) : Liftable h P.dual := by
  obtain ⟨b, A, ha, ha', hwa, ia⟩ := hp
  refine ⟨_, _, ha.dual, ha'.dual, ?_, ?_⟩
  · rw [FRep.comp_dual]
    exact hwa.dual
  · rw [FRep.comp_dual]
    exact ia.dual

private theorem Liftable.embeds (hK : CompactForm K) (hp : Liftable h P) (e : Q.Embeds P) :
    Liftable h Q := by
  obtain ⟨b, A, ha, ha', hwa, ia⟩ := hp
  obtain ⟨S', hq⟩ := (e.trans ia.embeds).exists_sub
  obtain ⟨S, rfl⟩ := stable hK ha' ha S'
  refine ⟨_, _, ha.sub S, ha'.sub S, hwa.embeds ((A.embeds_sub S).comp _), ?_⟩
  rw [FRep.comp_sub]
  exact hq

variable (h) [Finite I] [CompactGeneration]

private theorem liftable (hK : CompactForm K) (hc : P.IsContinuous) (hs : P.Simple) :
    Liftable h P := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  refine CompactGeneration.simple (Liftable h) (liftable_one K h)
    (fun _ _ => Liftable.tensor) (fun _ => Liftable.dual) (fun _ _ => Liftable.embeds hK)
    _ (liftable_block K h) (fun i => ?_) (fun g hg => ?_) P hc hs
  · have hi : Regular ℂ (incl K) :=
      (regular_subgroup_subtype _).comp (regular_subgroup_subtype _)
    exact ((block_algebraic X i).comp _ hi).continuous
  · refine Subtype.ext (Subtype.ext (block_ext fun i => ?_))
    change _ = (block X i).ρ 1
    rw [map_one]
    exact hg i

include h

theorem lift (hK : CompactForm K) (hc : P.IsContinuous) (hs : P.Simple) :
    ∃ b Z, LiftProperties w P b Z := by
  obtain ⟨b, A, ha, ha', hw, e⟩ := h.liftable hK hc hs
  refine ⟨_, _, hw, ?_, ?_, ?_⟩
  · exact (ha'.simple_comp_iff (zDense X)).mpr (FRep.simple_of_comp (e.simple.mp hs))
  · intro q hq g x hx
    rw [e.char]
    exact ha.char_rep hq hx
  · intro m hm
    have he : A.char = fun a => ((ν X d a) ^ m).val :=
      (zDense X).ext ha'.regular_char ((regular_zpow m).comp (regular_ν X d)).units_val
        (by rintro _ ⟨g, rfl⟩; exact hm g)
    rw [e.char]
    funext x
    change A.char x.val.val = 1
    simp only [he, ν_G1, one_zpow, Units.val_one]

end Centered
end OAI.NumberTheory.Langlands.WeightMonodromy.Joint
