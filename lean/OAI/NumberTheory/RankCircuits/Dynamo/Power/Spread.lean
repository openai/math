module
public import OAI.NumberTheory.RankCircuits.Rich.Hoist
public import OAI.NumberTheory.RankCircuits.NSA.Mix
public import OAI.NumberTheory.RankCircuits.Rich.Tactic

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

set_option autoImplicit false

open Growth

open FMeasure in
private theorem expand {X : Type} (x : X) (μ : FMeasure X) (n : ℕ) (h : μ.supp.card ≤ n) :
    ∃ (u : Fin n → X) (c : Fin n → ℝ), (∀ j, 0 ≤ c j ∧ c j ≤ μ.mass) ∧
      μ = (count Finset.univ).bind (fun j => scale (c j) (dirac (u j))) := by
  classical
  let e : μ.supp ↪ Fin n := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by simpa using h))
  let u := Function.extend e (fun i => i.val) (fun _ => x)
  let c j := if j ∈ Set.range e then μ.weight (u j) else 0
  refine ⟨u,c,fun j => ?_,FMeasure.ext (funext fun f => ?_)⟩
  · unfold c
    split
    · exact ⟨μ.weight_nonneg _, μ.mono fun _ => by split <;> norm_num⟩
    · exact ⟨le_rfl,μ.mass_nonneg⟩
  · change _ = ∑ j, max (c j) 0 * f (u j)
    rw [μ.eval_eq,Finset.sum_subtype μ.supp (p:=fun i => i ∈ μ.supp) (fun _ => Iff.rfl)]
    refine Fintype.sum_of_injective e e.injective _ _ (fun j b => by simp only [c,ite_eq_right b]; simp) (fun i => ?_)
    simp [c,u,e.injective.extend_apply,max_eq_left (μ.weight_nonneg _)]

variable {G : Scale} {X : Obj.{0}}

private theorem room {I : Obj} [Testable I] [Nonempty I]
    {μ : I → Mix G X} (l : Legal μ) :
    ∃ n : ℕˢ, 0 < n ∧ G.Small (HFin n) ∧ ∀ i, HFinset.card (μ i).supp ≤ n := by
  let f i := HFinset.card (μ i).supp
  have : ∃ j, ∀ i, f i ≤ f j := by
    obtain ⟨F,e⟩ := Legal.internal (f:=f) (by unfold f; legal)
    rw [e]
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    have u := Testable.finite (A:=I)
    -- transfer witness
    suffices ∀ _ : I, ∃ j, ∀ i, F i ≤ F j from this i
    standardize with u
    classical
    let := Fintype.ofFinite I
    intro x
    obtain ⟨j,_,h⟩ := Finset.exists_max_image Finset.univ F ⟨x,by simp⟩
    exact ⟨j,by simpa using h⟩
  obtain ⟨j,h⟩ := this
  exact ⟨f j + 1, by positivity, Scale.small_hFin (by
    have b : G.Mod (f j) := (μ j).short.bound
    rw [show ((f j+1:ℕˢ):ℝˢ) = f j + 1 by generalize f j = n; standardize; norm_cast]
    trop),
    fun i => (h i).trans (by simp)⟩

private theorem expandFam {I : Obj} [Testable I] [Nonempty I] (x : X)
    {μ : I → Mix G X} (l : Legal μ) :
    ∃ (n : ℕˢ) (_ : 0 < n) (_ : G.Small (HFin n))
      (u : I → HFin n → X) (c : I → HFin n → G.R),
      Legal u ∧ Legal c ∧ (∀ i j, 0 ≤ c i j) ∧
      ∀ i (f : X → G.R), Legal f →
        (μ i).eval f = Scale.sum (fun j => c i j * f (u i j)) := by
  obtain ⟨n,p,s,h⟩ := room l
  have : ∃ (u : I ⟶ᵢ HFin n ⟶ᵢ X) (c : I ⟶ᵢ HFin n ⟶ᵢ fixed ℝ),
      (∀ i j, 0 ≤ c i j ∧ c i j ≤ HMeasure.mass (μ i).raw) ∧
      ∀ i, (μ i).raw = HMeasure.sum (fun j =>
        HMeasure.scale (c i j) (HMeasure.dirac (u i j))) := by
    obtain ⟨M,e⟩ := Legal.internal (f:=fun i => (μ i).raw) (by legal)
    simp only [congrFun e]
    simp only [Mix.supp,congrFun e] at h
    revert x
    standardize with h
    intro x
    choose u c b k using fun i => expand x (M i) _ (h i)
    refine ⟨u,c,b,?_⟩
    convert k using 1
    congr!
  obtain ⟨u,c,b,r⟩ := this
  have m (i j) : G.Mod (c i j) := by trop only [b i j,(μ i).modest]
  refine ⟨n,p,s,fun i j => u i j,fun i j => G.res' (c i j) (m i j),
    by legal,by legal,fun i j => ?_,fun i f lf => ?_⟩
  · unfold Scale.res'
    rtrop only [m i j,b i j]
  · let ν j : Mix G X := (Mix.atom (u i j)).scale (c i j) (m i j)
    rw [show μ i = Mix.sum ν (by unfold ν; legal) from Mix.ext (r i), Mix.sum_eval _ _ lf]
    congr 1
    funext j
    unfold ν; rw [Mix.scale_eval _ _ _ lf, Mix.atom_eval _ lf,
      max_eq_left (by rtrop only [b i j,m i j])]
    rfl

/-- Expand a petit family of slim mixtures in a common short list. -/
theorem Mix.expand {I : Obj} [Nonempty I] (x : X)
    {μ : I → Mix G X} (h : Petit μ) :
    ∃ (n : ℕˢ) (_ : 0 < n) (_ : G.Small (HFin n))
      (u : I → HFin n → X) (c : I → HFin n → G.R),
      Petit u ∧ Petit c ∧ (∀ i j, 0 ≤ c i j) ∧
      ∀ i (f : X → G.R), Legal f →
        (μ i).eval f = Scale.sum (fun j => c i j * f (u i j)) := by
  small_hoist μ with P r e
  have : Nonempty P := ⟨e (Classical.ofNonempty)⟩
  obtain ⟨n,p,s,u,c,l,m,b,k⟩ := expandFam x (μ:=fun j => μ (r j)) (by rich)
  exact ⟨n,p,s,_,_,l.petit.pull e,m.petit.pull e,fun _ => b _,fun _ => k _⟩

end OAI.NumberTheory.RankCircuits.NSA
