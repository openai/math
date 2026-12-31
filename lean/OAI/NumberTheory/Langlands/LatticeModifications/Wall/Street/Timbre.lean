module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dimension
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Edge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open Polygon
variable {n : ℕ} {E : Type} {w : List (Step n E)}

lemma cardinal (s : Step n E) (e : E) (he : s.factor = e) :
    Fintype.card {j // s.High e j} = if s.down then s.rank else n - s.rank := by
  subst e
  let low (j : Fin n) := j.val < s.rank
  have hw : Fintype.card {j // low j} = s.rank := by
    let a : {j // low j} ≃ Fin s.rank :=
      ⟨fun j => ⟨j.val.val,j.property⟩, fun j => ⟨⟨j.val,j.isLt.trans_le s.rank_le⟩,j.isLt⟩,
        fun _ => rfl, fun _ => rfl⟩
    exact (Fintype.card_congr a).trans (Fintype.card_fin _)
  split
  · rename_i h
    exact (Fintype.card_congr (Equiv.subtypeEquivRight (fun j => by
      simp [Step.High,low,h]))).trans hw
  · rename_i h
    calc
      _ = Fintype.card {j // ¬ low j} := Fintype.card_congr <|
        Equiv.subtypeEquivRight fun j => by simp [Step.High,low,h]
      _ = _ := by rw [Fintype.card_subtype_compl,hw,Fintype.card_fin]

private lemma weight (b : Polygon w) (i : b.Edge) (he : b.Active i) :
    Fintype.card {j // (b.step i).High b.factor j} = b.wt i := by
  unfold Active at he
  rw [cardinal _ _ he,wt,ite_eq_left he]

lemma weight_fwd (b : Polygon w) (i : b.Edge) (he : b.Active i) (h : b.forward = true) :
    Fintype.card {j // (w.get (b.edge i)).High b.factor j} = b.wt i := by
  simpa [step,h] using weight b i he

lemma weight_rev (b : Polygon w) (i : b.Edge) (he : b.Active i) (h : b.forward = false) :
    Fintype.card {j // ¬ (w.get (b.edge i)).High b.factor j} = b.wt i := by
  rw [← weight b i he]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by simp [step,h,Step.high_rev])

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
