module

public import OAI.CategoryTheory.Langlands.TensorAll
public import OAI.CategoryTheory.Langlands.TensorBifunctor
public import OAI.CategoryTheory.Langlands.BiexactTensor
public import OAI.NumberTheory.Langlands.Recording.Layers.LayersProd
import OAI.NumberTheory.Langlands.AbelSbBasic

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

lemma tensorBi_exact (C : Ac) [SemTensor C] [Abel C] [TensorExact C] :
    (tensorBi C).Exact :=
  ⟨tLeft_exact, tRight_exact⟩

namespace Recording.Layers

variable {C : Ac} [Tensor C] {I L : Type} [Finite I]

@[expose] def tensorAll {Y : I → C} (P : ∀ i, Layers (Y i) L) :
    Layers (tAll Y) (I → L) where
  source l := tAll fun i => (P i).source (l i)
  obj l := tAll fun i => (P i).obj (l i)
  inc l := tAllMap fun i => (P i).inc (l i)
  read l := tAllMap fun i => (P i).read (l i)

private def batch (s : Shape) {Y : s.pos → C} (P : ∀ i, Layers (Y i) L) :
    Layers (s.eval Y) (s.pos → L) where
  source l := s.eval fun i => (P i).source (l i)
  obj l := s.eval fun i => (P i).obj (l i)
  inc l := s.map fun i => (P i).inc (l i)
  read l := s.map fun i => (P i).read (l i)

section
variable {C : Ac} {J : Type}

/-- Trivial grading, for singleton label types. -/
@[expose] def trivial (X : C) (J : Type) : Layers X J :=
  ⟨fun _ => X, fun _ => X, fun _ => aid X, fun _ => aid X⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma adapted_trivial [Abel C] [PartialOrder J] [Unique J] (X : C) :
    (trivial X J).Adapted where
  top := by
    apply top_unique
    simpa [trivial] using ((trivial X J).span_le ..).mp le_rfl default (Set.mem_univ _)
  epic _ x := ⟨x, by simp [trivial]⟩
  early _ := by change (aid X).ker ≤ _; rw [Mor.ker_aid]; exact bot_le
  late j := by
    rw [show (Set.Ici j)ᶜ = ∅ from Set.eq_empty_of_forall_notMem fun k h =>
          h ((Subsingleton.elim j k).le), span_empty, Mor.pull_bot]; exact le_rfl
end

variable [Abel C] [TensorExact C] [Finite L] [PartialOrder L]

private lemma batch_adapted (s : Shape) {Y : s.pos → C} (P : ∀ i, Layers (Y i) L)
    (h : ∀ i, (P i).Adapted) : (batch s P).Adapted := by
  induction s with
  | one =>
    exact adapted_trivial (J := Empty → L) (tUnit C)
  | leaf =>
    exact (h ()).reindex (Equiv.funUnique Unit L) fun _ _ h _ => h
  | pair s t ih jh =>
    exact (adapted_prod (tensorBi_exact C) _ _ (ih _ (fun i => h (.inl i)))
      (jh _ (fun i => h (.inr i)))).reindex (Equiv.sumArrowEquivProdArrow ..) fun _ _ h => by
        rintro (i|i)
        · exact h.1 i
        · exact h.2 i

lemma adapted_tensorAll {Y : I → C} (P : ∀ i, Layers (Y i) L)
    (h : ∀ i, (P i).Adapted) : (tensorAll P).Adapted :=
  (batch_adapted (tAll.shape I) (fun i => P (tAll.index I i)) (fun _ => h _)).reindex
    (Equiv.arrowCongr (tAll.index I).symm (.refl L)) fun _ _ h _ => h _

end Recording.Layers
end OAI.NumberTheory.Langlands
