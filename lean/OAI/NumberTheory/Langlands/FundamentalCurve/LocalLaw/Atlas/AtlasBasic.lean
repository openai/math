module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Arrays

/-!
# Atlas basics
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology

variable {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y] {A : Arrays T Y}
variable {I : Type}

namespace Atlas

variable (M : Atlas A)

lemma surj [Add T] (h : A.Good) (t : T) : ∃ x, M.s x = t := by
  obtain ⟨e, he⟩ := h.exists_array (fun _ : Unit => t)
  obtain ⟨x, hx, -⟩ := (M.possible ..).mp he
  exact ⟨_, hx ()⟩

lemma valid (x : I → M.X) : A.Valid (M.s ∘ x) (fun i j => M.k (x i) (x j)) :=
  fun _ _ f => (M.possible ..).mpr ⟨x ∘ f, fun _ => rfl, fun _ _ _ => rfl⟩

lemma tendsto {ι : Type*} {l : Filter ι} {x y : ι → M.X} {a b : M.X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => M.k (x i) (y i)) l (𝓝 (M.k a b)) :=
  M.continuous.continuousAt.tendsto.comp (hx.prodMk_nhds hy)

lemma realize [Add T] [T2Space Y] (h : A.Good) {s : I → T} {v} (hv : A.Valid s v) :
    ∃ x : I → M.X, (∀ i, M.s (x i) = s i) ∧ ∀ i j, i ≠ j → M.k (x i) (x j) = v i j := by
  classical
  choose d hd using M.surj h
  have local_realize (a : Finset I) :
      ∃ x : I → M.X, (∀ i, M.s (x i) = s i) ∧
        ∀ i ∈ a, ∀ j ∈ a, i ≠ j → M.k (x i) (x j) = v i j := by
    obtain ⟨x, hx, hk⟩ := (M.possible ..).mp (hv (⟨_, Subtype.val_injective⟩ : a ↪ I))
    refine ⟨(fun i => if hi : i ∈ a then x ⟨i,hi⟩ else d (s i)), ?_, ?_⟩
    · intro i
      beta_reduce
      split
      · exact hx _
      · exact hd _
    · intro i hi j hj hij
      beta_reduce
      rw [dite_eq_left hi, dite_eq_left hj]
      exact hk _ _ (fun e => hij (congrArg Subtype.val e))
  choose x hx hk using local_realize
  choose y hy hy' using fun i => ultra_lift (u := finUltra I) (x := fun a => x a i)
    (y := s i) M.proper (by simp only [hx]; exact tendsto_const_nhds)
  refine ⟨y, hy, fun i j hij => ?_⟩
  apply tendsto_nhds_unique_of_eventuallyEq (M.tendsto (hy' i) (hy' j)) tendsto_const_nhds
  filter_upwards [mem_finUltra i, mem_finUltra j] with a hi hj using hk a i hi j hj hij

end Atlas

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
