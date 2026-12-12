import OAI.RepresentationTheory.Graded.BalancedPairing
import OAI.RepresentationTheory.Graded.ChargedSystems

/-!
Matrix entries detect equivariant actions and quasi-isomorphisms, including those induced by a
pairing.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

namespace MatrixKernel

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.BigradedDG

attribute [local irreducible] MatrixModule.hom

variable {G H : Type} [Group G] [Group H] {O : CoordinateRing G} {P : CoordinateRing H}
    {I : Type} {X : I → MatrixModule O} {i j k : I}
    {A : Type} [Ring A] [_root_.Algebra ℂ A] {F : DGAlgebra ℂ A}
    {κ : RationalRep O A} {h : EquivariantDGA F κ}
    {U V W : Cochain} {M : I → I → Cochain}

variable {L : PairingFamily (algebraHomComplex X h) M M}
  {R : PairingFamily M (algebraHomComplex X h) M}
    {p : EmbeddingFamily X M U} {α : RationalRep (O.prod O) U}

private theorem one_left {l : A →ₗ[ℂ] U →ₗ[ℂ] U}
    {L M : Type} [Fintype L] [DecidableEq L] (m : Matrix L M U) :
    Entry.pair l 1 m = Entry.map (l 1) m := by
  ext i j
  simp [Entry.pair_apply, Matrix.one_apply, apply_ite, ite_apply]

private theorem one_right {r : U →ₗ[ℂ] A →ₗ[ℂ] U}
    {L M : Type} [Fintype M] [DecidableEq M] (m : Matrix L M U) :
    Entry.pair r m 1 = Entry.map (r.flip 1) m := by
  ext i j
  simp [Entry.pair_apply, Matrix.one_apply, apply_ite]

structure ActionRealization (L : PairingFamily (algebraHomComplex X h) M M)
    (R : PairingFamily M (algebraHomComplex X h) M)
    (b : BimoduleActions F U.cx) (p : EmbeddingFamily X M U) (α : RationalRep (O.prod O) U) : Prop
    extends RealizesAction p .lhs .rhs α where
  left : RealizesPairings (algebraEmbedding X h) p p L b.left
  right : RealizesPairings p (algebraEmbedding X h) p R b.right

namespace ActionRealization

variable {b : BimoduleActions F U.cx} (h' : ActionRealization L R b p α)
include h'

theorem bimoduleLaws : BimoduleLaws X h L R where
  left_one i j v := (p i j).injective (by
    rw [h'.left i j j _ _, algebraEmbedding_unit]
    erw [one_left (A := A)]
    exact Matrix.ext (fun _ _ => b.left_one _))
  right_one i j v := (p i j).injective (by
    rw [h'.right i i j _ _, algebraEmbedding_unit]
    erw [one_right (A := A)]
    exact Matrix.ext (fun _ _ => b.right_one _))
  left_left i j k l a s t := (p i l).injective (by
    rw [h'.left i k l _ _, h'.left i j k _ _, h'.left i j l _ _,
      algebraEmbedding_product X h j k l _ _]
    exact pair_assoc (fun a x y => (b.left_mul a x y).symm) _ _ _)
  left_right i j k l a s t := (p i l).injective (by
    rw [h'.left i k l _ _, h'.right i j k _ _, h'.right i j l _ _, h'.left j k l _ _]
    exact pair_assoc b.middle _ _ _)
  right_right i j k l a s t := (p i l).injective (by
    rw [h'.right i k l _ _, algebraEmbedding_product X h i j k _ _,
      h'.right i j l _ _, h'.right j k l _ _]
    exact pair_assoc b.right_mul _ _ _)

theorem realizesActions : RealizesActions L R (matrixFamily p) b.left b.right :=
  ⟨h'.left, h'.right⟩

theorem naturalRealization : NaturalRealization p α h'.bimoduleLaws.scalarActions where
  toRealizesAction := h'.toRealizesAction
  natural := h'.realizesActions.natural b.left_one b.right_one h'.bimoduleLaws

end ActionRealization

def EquivariantActions (_h : EquivariantDGA F κ)
    (b : BimoduleActions F U.cx) (α : RationalRep (O.prod O) U) : Prop :=
  ∀ g, b.Tracks b (κ g.1) (κ g.2) (α g)

theorem RealizesAction.exists_actions (s : RealizesAction p .lhs .rhs α)
    {b : BimoduleActions F U.cx} (e : EquivariantActions h b α) :
    ∃ L R, ActionRealization (X := X) (h := h) L R b p α := by
  choose L hL using fun i j k =>
    ((algebraEmbedding_realizesAction X h .lhs).hasFullImage j k).exists_pairing (s.hasFullImage i j)
      (s.hasFullImage i k) b.left (fun g => (e g).left) b.left_ok
  choose R hR using fun i j k =>
    (s.hasFullImage j k).exists_pairing ((algebraEmbedding_realizesAction X h .rhs).hasFullImage i j)
      (s.hasFullImage i k) b.right (fun g => (e g).right) b.right_ok
  exact ⟨L, R, s, hL, hR⟩

namespace BimoduleLaws

variable (r : Reductive O) (x : SpansCoordinates X)
    (s : BimoduleLaws X h L R) (e : NaturalRealization p α s.scalarActions)

namespace EntryTests

variable {l : A →ₗ[ℂ] U →ₗ[ℂ] U} {t : U →ₗ[ℂ] A →ₗ[ℂ] U}
    (hl : RealizesPairings (algebraEmbedding X h) p p L l)
    (ht : RealizesPairings p (algebraEmbedding X h) p R t)

include r x s e

include hl in
theorem left_one (u : U) : l 1 u = u := by
  suffices l 1 = LinearMap.id by rw [this]; rfl
  apply (e.toRealizesAction.spansMatrices.entriesGenerate r x).ext
  rintro i j _ ⟨a, rfl⟩
  have E := hl i j j (unit X h j) a
  rw [s.left_one, algebraEmbedding_unit] at E
  exact (one_left (l := l) _).symm.trans E.symm

include ht in
theorem right_one (u : U) : t u 1 = u := by
  change t.flip 1 u = u
  suffices t.flip 1 = LinearMap.id by rw [this]; rfl
  apply (e.toRealizesAction.spansMatrices.entriesGenerate r x).ext
  rintro i j _ ⟨a, rfl⟩
  have E := ht i i j a (unit X h i)
  rw [s.right_one, algebraEmbedding_unit] at E
  exact (one_right (r := t) _).symm.trans E.symm

include hl in
theorem left_mul (a b : A) (u : U) : l (a*b) u = l a (l b u) := by
  have hp := (algebraEmbedding_realizesAction X h .lhs).spansMatrices
  have hh := hp.tensor e.toRealizesAction.spansMatrices (factorsThrough_left r x _ _ _ _)
  have hs := (hp.tensor hh (factorsThrough_left r x _ _ _ _)).entriesGenerate r x
  symm
  refine assoc_of_entries (f := LinearMap.mul ℂ A) (r := l) (g := l) (l := l)
    (.inr hs) ?_ a b u
  rintro i j k n _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
  erw [← hl i j k _ _, ← hl i k n _ _, ← algebraEmbedding_product X h j k n _ _,
    ← hl i j n _ _, s.left_left]

include ht in
theorem right_mul (u : U) (a b : A) : t u (a*b) = t (t u a) b := by
  have hp := (algebraEmbedding_realizesAction X h .rhs).spansMatrices
  have hh := e.toRealizesAction.spansMatrices.tensor hp (factorsThrough_right r x _ _ _ _)
  have hs := (hh.tensor hp (factorsThrough_right r x _ _ _ _)).entriesGenerate r x
  refine assoc_of_entries (f := t) (r := t) (g := LinearMap.mul ℂ A) (l := t)
    (.inl hs) ?_ u a b
  rintro i j k n _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
  erw [← algebraEmbedding_product X h i j k _ _, ← ht i k n _ _, ← ht j k n _ _,
    ← ht i j n _ _, s.right_right]

include hl ht in
theorem middle (a : A) (u : U) (b : A) : l a (t u b) = t (l a u) b := by
  have hh :=
    (algebraEmbedding_realizesAction X h .lhs).spansMatrices.tensor e.toRealizesAction.spansMatrices
      (factorsThrough_left r x _ _ _ _)
  have hs :=
    (hh.tensor (algebraEmbedding_realizesAction X h .rhs).spansMatrices
        (factorsThrough_right r x _ _ _ _)).entriesGenerate r x
  refine assoc_of_entries (f := l) (r := t) (g := t) (l := l) (.inl hs) ?_ a u b
  rintro i j k n _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
  erw [← ht i j k _ _, ← hl i k n _ _, ← hl j k n _ _,
    ← ht i j n _ _, s.left_right]

end EntryTests

include r x s e

theorem transpose :
    ∃ b, ActionRealization L R b p α ∧ EquivariantActions h b α := by
  obtain ⟨l, ll, lo, la⟩ := s.balancedPairing_left.transpose r
    (algebraEmbedding_realizesAction X h .lhs) (algebraEmbedding_natural X h) e.toRealizesAction e.natural
    (factorsThrough_left r x _ _ _ _) x e
  obtain ⟨t, tt, to_, ta⟩ := s.balancedPairing_right.transpose r e.toRealizesAction e.natural
    (algebraEmbedding_realizesAction X h .rhs) (algebraEmbedding_natural X h)
    (factorsThrough_right r x _ _ _ _) x e
  exact ⟨⟨l, t, lo, to_, EntryTests.left_one r x s e ll, EntryTests.right_one r x s e tt,
      EntryTests.left_mul r x s e ll, EntryTests.right_mul r x s e tt, EntryTests.middle r x s e ll tt⟩,
    ⟨e.toRealizesAction, ll, tt⟩, fun g => ⟨la g, ta g⟩⟩

end BimoduleLaws

theorem BimoduleLaws.exists_actionRealization (r : Reductive O) (x : SpansCoordinates X)
    (s : BimoduleLaws X h L R) :
    ∃ (U : Cochain) (α : RationalRep (O.prod O) U) (b : BimoduleActions F U.cx)
      (p : EmbeddingFamily X M U),
      EquivariantComplex U.cx α ∧ ActionRealization L R b p α ∧ EquivariantActions h b α := by
  obtain ⟨U, α, q, e, he, _⟩ := s.scalarActions_respectsComplex.exists_chainRealization r

  obtain ⟨b, hb, eb⟩ := s.transpose r x (q.naturalRealization he)
  exact ⟨U, α, b, q.embeddingFamily he, e, hb, eb⟩

namespace ActionRealization

variable {b : BimoduleActions F U.cx} (h' : ActionRealization L R b p α)
    (r : Reductive O) (x : SpansCoordinates X)

include h' r x

set_option backward.isDefEq.respectTransparency false in

theorem transpose {N : I → I → Cochain} {q : EmbeddingFamily X N V}
    {l : A →ₗ[ℂ] V →ₗ[ℂ] V} {t : V →ₗ[ℂ] A →ₗ[ℂ] V}
    {f : ∀ i j, M i j ⟶ N i j}
    (e : RealizesActions L R (fun i j => (q i j).matrix ∘ₗ chainMap (f i j)) l t)
    (nl : ∀ v, l 1 v = v) (nt : ∀ v, t v 1 = v) :
    ∃ g : U ⟶ V, (∀ i j, (p i j).Intertwines (q i j) (f i j) g) ∧
      (∀ a u, chainMap g (b.left a u) = l a (chainMap g u)) ∧
      (∀ u a, chainMap g (b.right u a) = t (chainMap g u) a) := by
  obtain ⟨g, hg⟩ := h'.naturalRealization.lifts r x (e.natural nl nt h'.bimoduleLaws)
  refine ⟨g, hg, ?_, ?_⟩

  · have hs :=
      ((algebraEmbedding_realizesAction X h .lhs).spansMatrices.tensor
          h'.toRealizesAction.spansMatrices
      (factorsThrough_left r x _ _ _ _)).entriesGenerate r x
    intro a u
    suffices b.left.compr₂ (chainMap g) = l.compl₁₂ LinearMap.id (chainMap g)
        from DFunLike.congr_fun (DFunLike.congr_fun this a) u
    apply hs.pair
    rintro i j k _ ⟨a, rfl⟩ _ ⟨u, rfl⟩
    have E := e.left i j k a u
    rw [LinearMap.comp_apply, LinearMap.comp_apply, (hg i k).matrix_eq, (hg i j).matrix_eq,
      h'.left i j k _ _] at E
    refine Eq.trans ?_ E
    ext s t
    simp only [Entry.pair_apply, Entry.map_apply, map_sum]
    rfl
  · have hs :=
      (h'.toRealizesAction.spansMatrices.tensor (algebraEmbedding_realizesAction X
            h .rhs).spansMatrices
      (factorsThrough_right r x _ _ _ _)).entriesGenerate r x
    intro u a
    suffices b.right.compr₂ (chainMap g) = t.compl₁₂ (chainMap g) LinearMap.id
        from DFunLike.congr_fun (DFunLike.congr_fun this u) a
    apply hs.pair
    rintro i j k _ ⟨u, rfl⟩ _ ⟨a, rfl⟩
    have E := e.right i j k u a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, (hg i k).matrix_eq, (hg j k).matrix_eq,
      h'.right i j k _ _] at E
    refine Eq.trans ?_ E
    ext s t
    simp only [Entry.pair_apply, Entry.map_apply, map_sum]
    rfl

end ActionRealization

end MatrixKernel

end

end OAI.RepresentationTheory.Graded
