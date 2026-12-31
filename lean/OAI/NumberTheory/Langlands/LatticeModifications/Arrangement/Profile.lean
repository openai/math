module

public import OAI.NumberTheory.Langlands.LatticeModifications.Arrangement
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile

/-!
# Profile of an arrangement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Arrangement

variable {n : ℕ} {E Leg : Type} (A : Arrangement n E Leg)

/-- Profile (forget the stable names). -/
def profile : Profile n E where
  word := A.word
  m := A.aux.m
  dim := A.aux.dim

lemma length_profile : A.profile.word.length = A.order.length :=
  List.length_map A.step

/-- Leg name of each position. -/
def legEquiv : A.profile.Leg ≃ Leg :=
  (finCongr A.length_profile).trans (Equiv.ofBijective A.order.get (by
    exact ⟨A.nodup.injective_get, fun i ↦ List.mem_iff_get.mp (A.mem i)⟩))

lemma legEquiv_apply (i : A.profile.Leg) :
    A.legEquiv i = A.order.get (Fin.cast A.length_profile i) := rfl

lemma word_get (i : A.profile.Leg) :
    A.profile.word.get i = A.step (A.legEquiv i) :=
  List.getElem_map A.step

/-- Panel name of each position. -/
def panelEquiv : A.profile.Panel ≃ A.clock.Panel :=
  Equiv.sumCongr A.legEquiv (Equiv.refl _)

@[simp] lemma panelEquiv_inl (i : A.profile.Leg) :
    A.panelEquiv (.inl i) = .inl (A.legEquiv i) := rfl

@[simp] lemma panelEquiv_inr (i : A.profile.Aux) :
    A.panelEquiv (.inr i) = .inr i := rfl

@[simp] lemma panelEquiv_symm_inl (i : Leg) :
    A.panelEquiv.symm (.inl i) = .inl (A.legEquiv.symm i) := rfl

@[simp] lemma panelEquiv_symm_inr (i : A.clock.Aux) :
    A.panelEquiv.symm (.inr i) = .inr i := rfl

lemma panelDim_eq (i : A.profile.Panel) :
    A.profile.panelDim i = A.clock.dim (A.panelEquiv i) := by
  cases i with
  | inl i =>
    rw [Profile.panelDim_inl, word_get, Step.dim, A.rank_one, one_mul]
    rfl
  | inr i => exact Profile.panelDim_inr ..

lemma totalDim_eq [Fintype Leg] :
    A.profile.totalDim = A.clock.totalDim := by
  simp only [Profile.totalDim, panelDim_eq]
  exact Equiv.sum_comp _ _

lemma order_pairwise (R : Leg → Leg → Prop) :
    A.order.Pairwise R ↔
      ∀ i j : A.profile.Leg, i < j → R (A.legEquiv i) (A.legEquiv j) := by
  rw [List.pairwise_iff_get]
  constructor
  · exact fun h _ _ lt ↦ h _ _ lt
  · intro h i j lt
    exact h (Fin.cast A.length_profile.symm i) (Fin.cast A.length_profile.symm j) lt

end OAI.NumberTheory.Langlands.LatticeModifications.Arrangement
