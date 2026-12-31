module

public import OAI.NumberTheory.Langlands.Law.Swap.Aligned
public import OAI.NumberTheory.Langlands.Port.Scale
public import OAI.NumberTheory.Langlands.Port.Apart

import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-! # Invariance of one-slot evaluated ranks -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac
open Port
open bipro hiding map_zero

variable {A : Ac.{0}} [Tensor A]
  {I J : Type} [Fintype I] [Finite J] {R K : A}
local notation "ν" => Length.sb (len A)

/-- Feed a bank of slot-coefficients. -/
private def batch (c : I → Mor (copies I R) (copies J R)) (x : I → Mor K K) :=
  ((tRight K).biproIso _).inv ≫ₐ (∑ i, c i ⊗ₐ x i) ≫ₐ ((tRight K).biproIso _).hom

private theorem term (c : Mor (copies I R) (copies J R)) (x : Mor K K) (j i) :
    entry (((tRight K).biproIso _).inv ≫ₐ c ⊗ₐ x ≫ₐ ((tRight K).biproIso _).hom) j i =
      entry c j i ⊗ₐ x := by
  simp [entry]
  dsimp only [tRight]; strings


open Classical in
private def col (m : J → I → Mor R R) (i : I) : Mor (copies I R) (copies J R) :=
  matrix fun j k => if k = i then m j k else 0

private theorem entries (m : J → I → Mor R R) (x : I → Mor K K) (j i) :
    entry (batch (col m) x) j i = m j i ⊗ₐ x i := by
  rw [batch,Mor.sum_seq,Mor.seq_sum,entry_sum]
  simp only [term,col,entry_matrix]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro k _ h
    simp [Ne.symm h]

variable [Abel A] [Measured A] [TensorMeasured A]

private theorem rank_batch (c : I → Mor (copies I R) (copies J R))
    (x : I → Mor K K) (U : Sb (copies I R)) :
    ν ((batch c x).push (((inl R K).array I).sub U)) =
    (len A).rk (∑ i, x i ⊗ₐ (U.incl ≫ₐ c i)) := by
  rw [array_inl, sub_mk, batch, ← Mor.seq_push, IsoA.hom_inv_seq, AF.sub, ← Mor.range_seq,
    ← Length.rk, ← Mor.seq_assoc, (len A).rk_seq_monic _ (IsoA.hom_monic _)]
  rw [← (len A).rk_seq_monic _ (tBraid ..).hom_monic,
    ← (len A).rk_epic_seq (tBraid ..).hom_epic (∑ i, x i ⊗ₐ (U.incl ≫ₐ c i)),
    Mor.seq_sum, Mor.sum_seq, Mor.seq_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  dsimp only [tRight]; strings

variable {W : A}

def Columnwise (q : Port R W) (p : Port K W) (m : J → I → Mor R R) (x : I → Mor K K)
    (f : Mor (copies I W) (copies J W)) : Prop :=
  ∀ j i, entry f j i = q.insert (m j i) ≫ₐ p.insert (x i)

private theorem column_rank {q : Port R W} {p : Port K W} {m : J → I → Mor R R}
    {x : I → Mor K K} {f : Mor (copies I W) (copies J W)}
    (ap : Apart q p) (h : Columnwise q p m x f)
    {d : ℝ} (scale : len A W = d * len A (R ⊗ₒ K)) (U : Sb (copies I R)) :
    ν (f.push ((q.array I).sub U)) =
      d * (len A).rk (∑ i, x i ⊗ₐ (U.incl ≫ₐ col m i)) := by
  obtain ⟨r,rfl,rfl⟩ := ap
  have eq : f = r.rect (batch (col m) x) := by
    refine bipro.ext fun j i => ?_
    rw [h, entry_rect, entries, insert_trans, insert_trans, ← insert_seq, insert_inl, insert_inr]
    congr 1; strings
  rw [eq, array_trans, sub_trans, ← array_push, sb_array _ scale, rank_batch]

variable {H : Bool → A} {α : Type} {x : ∀ s, α → Mor (H s) (H s)}
  {q : Port R W} {m : J → I → Mor R R} {a b : Bool}
  {f g : Mor (copies I W) (copies J W)}

theorem Aligned.mass_pair (h : Aligned x) (same : len A (H a) = len A (H b))
    {p : Port (H a) W} {p' : Port (H b) W}
    (ap : Apart q p) (ap' : Apart q p') (letter : I → α)
    (hf : Columnwise q p m (fun i => x a (letter i)) f)
    (hg : Columnwise q p' m (fun i => x b (letter i)) g) (U : Sb (copies I R)) :
    ν (f.push ((q.array I).sub U)) =
      ν (g.push ((q.array I).sub U)) := by
  obtain ⟨d,e⟩ := len_multiple ap.choose
  have e' : len A W = d * len A (R ⊗ₒ H b) := by rw [e,len_tObj,len_tObj,same]
  rw [column_rank ap hf e, column_rank ap' hg e', h I letter _ a b]

end OAI.NumberTheory.Langlands.Law.Swap
