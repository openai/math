module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip.SlideAdjust

/-!
# Equivalent arc notion: locally framable vertices

Even starting with classical-pointwise strings given locally just by
vertex/auxiliary lattice bases, there's no need to assume adapted frames.
This describes the same arcs as `IsArc`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip

open AlgebraicGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]
  {A B D : Slip K}
  {p : ℕ} [Fact p.Prime] [CharP K p]
  {n : ℕ} {E : Type}
  {P : Profile n E} (π : Equiv.Perm E) (c : P.Panel → Tag p K)

local notation "W" T:max => WittVector p (ball T)
local notation "R" T:max => Frame p (Ban K T)

private lemma sample_restrict {m : ℕ} {C : Type} (f : A →ₐ[K] B) (x : B.pt)
    (L : Coset m C (W A) (R A)) :
    (sample π c x).coset ((along π c f).coset L) = (sample π c (x.comp f)).coset L := by
  rw [sample_along]; cases L; rfl

private lemma twice {m : ℕ} {C : Type} (f : A →ₐ[K] B) (g : B →ₐ[K] D)
    (L : Coset m C (W A) (R A)) :
    (along π c (g.comp f)).coset L = (along π c g).coset ((along π c f).coset L) :=
  coset_ext_sample π c fun x => by rw [sample_restrict,sample_restrict,sample_restrict]; rfl

private lemma panels (l r : (i : P.Panel) → Coset (P.size i) (P.Factors i) (W A) (R A))
    (h : ∀ i x, (P.step i).Modifies ((Tags.ofTag P π c).z i)
      ((sample π c x).coset (l i)) ((sample π c x).coset (r i)))
    (s : Set P.Panel) (hs : s.Finite) :
    A.Locally fun B f => ∀ i ∈ s, (P.step i).Modifies ((B.tags π c).z i)
      ((along π c f).coset (l i)) ((along π c f).coset (r i)) := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact .self (by simp)
  | @insert i s _ _ ih =>
    refine ih.bind fun _ f old => (adjust π c (P.step i) i
      ((along π c f).coset (l i)) ((along π c f).coset (r i))
      (fun x => by rw [sample_restrict,sample_restrict]; apply h)).mono ?_
    intro _ g new j hj
    rw [twice,twice]
    rcases hj with eq|mem
    · subst j; exact new
    · exact (along π c g).coset_modifies (old j mem)

public lemma arc_vertex (w : A.pt → (Tags.ofTag P π c).String)
    (l : P.Vertex → Coset n E (W A) (R A))
    (u : (i : P.Aux) → Coset (P.dim i + 1) Unit (W A) (R A))
    (hl : ∀ i x, (sample π c x).coset (l i) = (w x).lat i)
    (hu : ∀ i x, (sample π c x).coset (u i) = (w x).aux i) :
    A.IsArc π c w := by
  have start : l 0 = (A.tags π c).twist (l (Fin.last _)) :=
    coset_ext_sample π c fun x => by rw [Tags.Hom.coset_twist,hl,hl,(w x).start]
  refine (panels π c
    (fun | .inl i => l i.castSucc | .inr _ => Coset.mk _ 1)
    (fun | .inl i => l i.succ | .inr i => u i)
    ?_ _ Set.finite_univ).mono ?_
  · rintro (i|i) x
    · rw [hl,hl]; exact (w x).leg i
    · rw [hu,Tags.Hom.coset_one]; exact (w x).auxMod i
  intro B f hf
  let g := along π c f
  let v : (B.tags π c).String :=
    ⟨fun i => g.coset (l i), fun i => g.coset (u i),
      by rw [start,g.coset_twist],
      fun i => hf (.inl i) trivial,
      fun i => by rw [← g.coset_one]; exact hf (.inr i) trivial⟩
  obtain ⟨b,hb⟩ := Tags.Framed.string_surjective v
  refine ⟨b,fun x => ?_⟩
  rw [hb]
  exact Tags.String.ext
    (funext fun i => (sample_restrict π c f x (l i)).trans (hl i _))
    (funext fun i => (sample_restrict π c f x (u i)).trans (hu i _))

public lemma arc_iff_vertex (w : A.pt → (Tags.ofTag P π c).String) :
    A.IsArc π c w ↔ A.Locally fun B f =>
      (∀ i, ∃ l, ∀ x : B.pt, (sample π c x).coset l = (w (x.comp f)).lat i) ∧
      (∀ i, ∃ u, ∀ x : B.pt, (sample π c x).coset u = (w (x.comp f)).aux i) := by
  constructor
  · intro h
    refine Locally.mono h ?_
    rintro B f ⟨v,hv⟩
    exact ⟨fun i => ⟨v.string.lat i,fun x => by rw [← hv]; rfl⟩,
      fun i => ⟨v.string.aux i,fun x => by rw [← hv]; rfl⟩⟩
  · intro h
    refine h.bind ?_
    rintro B f ⟨hl,hu⟩
    choose l hl using hl
    choose u hu using hu
    exact arc_vertex π c (fun x => w (x.comp f)) l u hl hu

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip
