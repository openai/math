module

public import OAI.NumberTheory.Langlands.ThreadOps
public import OAI.NumberTheory.Langlands.Tensor.WidthDefs

/-! # Connector rules -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Tensor Bose

variable {K I J : Type} [Field K]

def outer (x : Sheet Space (I → K)) (y : Sheet Space (J → K)) :
    Sheet Space (I × J → K) := x.zipWith y vprod

structure ConnectLaw (p : Price Space K) : Prop where
  origin : ∀ {I : Type} [Fintype I] [Nonempty I] (r : ℝ),
    p.cost (connect (I := I) r (label 0 id) (label 0 id)) = ↑(|r| * logCard I)
  sew : ∀ {I : Type} [Fintype I] (r s : ℝ) (x y : Sheet Space (I → K)),
    p.cost (connect (r+s) x y) ≤
      p.cost (connect r x (label 0 id)) + p.cost (connect s (label 0 id) y)
  move : ∀ {I : Type} [Fintype I] (r s : ℝ) (x y : Sheet Space (I → K)),
    p.cost (connect s x y) ≤ p.cost (connect r x y) + ↑(|s-r| * logCard I)

/-- API assumption. -/
class ConnectAPI : Prop where
  connectLaw : ∀ {K} [Field K] {p : Price Space K} {τ}, p.MetricLaw τ → τ.side = 0 → ConnectLaw p

lemma Thermal.connectLaw [ConnectAPI] (T : Thermal K) (i : Index) (w : T.Sample i) :
    ConnectLaw (T.p i w) :=
  ConnectAPI.connectLaw (T.law i w) (T.side i w)

lemma support_outer {x : Sheet Space (I → K)} {y : Sheet Space (J → K)} {s}
    (hx : x.support ⊆ s) (hy : y.support ⊆ s) :
    (outer x y).support ⊆ s := by
  rw [outer, Sheet.zipWith, Sheet.support_mk, ←Format.on_iff]
  intro z hz a b
  exact ⟨Format.on_iff.mpr hx hz _ _, Format.on_iff.mpr hy hz _ _⟩

lemma place_outer (x : Sheet Space (I → K)) (y : Sheet Space (J → K)) (f : Space → Space) :
    (outer x y).place f = outer (x.place f) (y.place f) := by
  induction x using Sheet.inductionOn
  induction y using Sheet.inductionOn
  simp only [outer, Sheet.zipWith_mk, Sheet.place_mk]
  refine Sheet.reindex (.refl _) ?_ (fun _ => rfl) (fun _ => rfl)
  intro z a b
  exact ⟨fun h t ht => ⟨h.1 t ht,h.2 t ht⟩,
    fun h => ⟨fun t ht => (h t ht).1,fun t ht => (h t ht).2⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma outer_label [Finite I] [Finite J] (z : Space) :
    outer (K := K) (I := I) (J := J) (label z id) (label z id) = label z id := by
  unfold outer label
  rw [Sheet.zipWith_mk]
  refine Sheet.reindex (.refl _) ?_ ?_ ?_
  · rintro w ⟨i,j⟩ ⟨i',j'⟩
    simp [imp_and]
  · exact fun _ => (add_zero _).symm
  · rintro ⟨i,j⟩
    funext ⟨i',j'⟩
    simp [vprod]
    split_ifs <;> grind

lemma dot_vprod [Fintype I] [Fintype J] (v v' : I → K) (w w' : J → K) :
    dotProduct (vprod v w) (vprod v' w') = dotProduct v v' * dotProduct w w' := by
  unfold dotProduct vprod
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => mul_mul_mul_comm ..))

lemma connect_outer [Fintype I] [Fintype J] (r : ℝ)
    (x y : Sheet Space (I → K)) (x' y' : Sheet Space (J → K)) :
    connect r (outer x x') (outer y y') = connect r x y * connect r x' y' := by
  induction x using Sheet.inductionOn
  induction y using Sheet.inductionOn
  induction x' using Sheet.inductionOn
  induction y' using Sheet.inductionOn
  unfold connect
  rw [place_outer]
  simp only [outer, Sheet.place_mk, Sheet.zipWith_mk, Sheet.mk_mul]
  exact Sheet.reindex (.prodProdProdComm ..) (fun _ _ _ => and_and_and_comm)
    (fun _ => add_add_add_comm ..) (fun _ => (dot_vprod ..).symm)

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
