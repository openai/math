module

public import OAI.NumberTheory.Transcendence.Arith.Artin.BrauerInterpolate
public import OAI.NumberTheory.Transcendence.Arith.Artin.BrauerRelation
public import OAI.NumberTheory.Transcendence.Arith.Artin.Span

/-!
# Integral Brauer induction from nilpotent subgroups

By `Interpolate`, to show 1 is in the character span it suffices,
for each g and p, to give some linear combination with algebraic
integer coefficients whose value at g is a natural number prime to p.
This is exactly `relation`; the relevant multiplicative closure
comes from the projection formula.

As usual once 1 is in the span so is every character, again by
projection formula.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer

variable {k : Type} [Field k]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  [CharZero k]

abbrev nilSpan (k : Type) [Field k]
    (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] :
    AddSubgroup (G → k) :=
  charSpan FromNil

lemma FromNil.tensor {A : Artin k G} (h : FromNil A) (B : Artin k G) :
    FromNil (A.tensor B) := by
  obtain ⟨H,hH,W,e⟩ := h
  refine ⟨H,hH,W.tensor (B.restrict H),?_⟩
  rw [character_tensor, e, ← character_tensor]
  exact (W.character_tensor_coind B _ _ _).symm

lemma nil_mul_char {x} (hx : x ∈ nilSpan k G) (A : Artin k G) :
    x * A.character ∈ nilSpan k G := by
  let S := (nilSpan k G).comap (AddMonoidHom.mulRight A.character)
  refine (charSpan_le (S := S)).mpr ?_ hx
  intro B h
  change B.character * A.character ∈ nilSpan k G
  rw [← character_tensor]
  exact mem_charSpan (h.tensor A)


lemma nil_mul {x y} (hx : x ∈ nilSpan k G) (hy : y ∈ nilSpan k G) :
    x * y ∈ nilSpan k G :=
  (charSpan_le (S := (nilSpan k G).comap (AddMonoidHom.mulLeft x))).mpr
    (fun _ _ => nil_mul_char hx _) hy

variable [IsAlgClosed k]

variable (k G) in
lemma one_mem_nilSpan : 1 ∈ nilSpan k G := by
  refine one_mem_of_eval _ (fun _ hx _ hy => nil_mul hx hy) fun g =>
    one_mem_of_relations _ ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x*y,nil_mul hx hy,rfl⟩
  · intro p hp
    obtain ⟨c,ι,_,r,A,hc,hr,hA,e⟩ := relation k g p hp
    exact ⟨c,ι,inferInstance,r,fun i => (A i).character g,hc,hr,
      fun i => ⟨_,mem_charSpan (hA i),rfl⟩,e⟩

theorem mem_nilSpan (A : Artin k G) : A.character ∈ nilSpan k G := by
  simpa only [one_mul] using nil_mul_char (one_mem_nilSpan k G) A

theorem vanishes_of_nilpotent {M : Type*} [AddCommMonoid M] {f : Artin k G → M}
    (hf : IsAdditive f)
    (h : ∀ (H : Subgroup G) [Group.IsNilpotent H] (W : Artin k H), f W.pushSub = 0)
    (A : Artin k G) : f A = 0 := by
  apply hf.of_span (mem_nilSpan A)
  rintro B ⟨H,hH,W,e⟩
  rw [hf.congr e]
  exact h H W

end Artin.Brauer

end OAI.NumberTheory.Transcendence
