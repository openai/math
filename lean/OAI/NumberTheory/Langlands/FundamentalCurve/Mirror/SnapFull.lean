module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Snap

/-! Saturating panel ranks from a candidate tape. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle
open scoped Ac

variable {C : Ac.{0}} [Abel C] {X : C} {σ I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
lemma Tape.Reads.more {T : Tape σ X} {b : I → σ} {e : J → σ}
    (h : T.Reads b) (he : Set.range b ⊆ Set.range e) : T.Reads e := by
  intro f hf hz
  exact h _ hf (fun i => by obtain ⟨j,hj⟩ := he ⟨i,rfl⟩; rw [← hj,hz])

namespace Snap

variable {S : Snap σ X} {e : J → σ} {b : I → σ}

lemma vote_sum {y : I → J → El X} (hy : ∀ i, S.vote e (y i)) :
    S.vote e (fun j => ∑ i, y i j) := by
  choose w hw using fun i => (S.vote_iff ..).mp (hy i)
  exact (S.vote_iff ..).mpr ⟨∑ i, w i, by simp [← hw, read, funext_iff,Mor.map_sum]⟩

lemma good_sum {f : I → σ → El X} (hf : ∀ i, S.good (f i)) :
    S.good (fun s => ∑ i, f i s) :=
  fun e => vote_sum (fun i => hf i e)

variable [Measured C] {T : Tape σ X}


lemma sample_eq (h : ∀ f ∈ T, S.good f) (hr : T.Reads e)
    (hk : rk (S.cut e) ≤ T.mass) :
    T.sample (Col.copies J X) e = S.cut e :=
  eq_of_le_of_rk_ge (patch_sample h _) (by rw [hr.rk]; exact hk)

omit [Fintype I] in
lemma read_of (h : ∀ f ∈ T, S.good f) (hr : T.Reads b)
    (hk : rk (S.cut e) ≤ T.mass) : S.Reads b e := by
  rintro r rfl y ⟨z,hz,hy⟩ hy0
  rw [← sample_eq h (hr.more (Set.range_comp_subset_range ..)) hk] at hz
  obtain ⟨f,hf,he⟩ := (T.mem_sample ..).mp hz
  replace he (j) := (he j).trans (hy j)
  have hz := hr f hf (fun _ => (he _).trans (congrFun hy0 _))
  exact funext (by simp [← he,hz])

lemma Chart.patch_reads (hc : S.Chart b) (h : ∀ f ∈ T, S.good f) :
    T.Reads b := by
  intro f hf hz
  funext s
  have := hc.read (Sum.elim b (fun _ : Unit => s)) Sum.inl rfl _ (h f hf _) (funext hz)
  exact congrFun this (.inr ())

end Snap

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
