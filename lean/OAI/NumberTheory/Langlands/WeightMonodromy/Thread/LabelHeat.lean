module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Polygon
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Send
public import OAI.NumberTheory.Langlands.Bose.Placements

/-! # Heating labels -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor

open Matrix Classical

variable {K I J : Type} [Field K]

section
variable [Finite I] [Finite J]

private lemma outer_labels (s t : Finset Space) :
    outer (K := K) (labels s (id : I → I)) (labels t (id : J → J)) =
      labels s Prod.fst * labels t Prod.snd := by
  rw [←show id ∘ (Prod.fst : I × J → I) = Prod.fst by rfl,
      ←show id ∘ (Prod.snd : I × J → J) = Prod.snd by rfl,
      ←labels_precomp,←labels_precomp]
  symm
  change Sheet.zipWith _ _ (· * ·) = _
  rw [Sheet.zipWith_map_left, Sheet.zipWith_map_right]
  rfl

private lemma label_split (z : Space) :
    label z (Prod.fst : I × J → I) * label z Prod.snd =
      label (K := K) z id := by
  simpa [labels,outer_label] using
    (outer_labels (K:=K) (I:=I) (J:=J) {z} {z}).symm

theorem outer_heat (s : Finset Space) :
    outer (K := K) (labels s (id : I → I)) (labels s (id : J → J)) = labels s id := by
  simp only [outer_labels s s]
  simp [labels, ← Finset.prod_mul_distrib, label_split]

private lemma label_perm (z : Space) (e : Equiv.Perm I) :
    label z e = label (K := K) z id := by
  unfold label
  refine Sheet.reindex e.symm ?_ (fun _ => rfl) ?_
  · simp
  · intro i; funext j; simp [Equiv.eq_symm_apply]

private lemma clip (s : Finset Space) (hs : 0 ∈ s) :
    outer (K := K) (labels s (id : I → I)) (label 0 (id : J → J)) =
      labels (s.erase 0) Prod.fst * labels {0} id := by
  have e := outer_labels (K:=K) (I:=I) (J:=J) s {0}
  simp [labels] at e
  unfold labels
  rw [e, ← Finset.prod_erase_mul _ _ hs, mul_assoc,label_split, Finset.prod_singleton]

private lemma pre_mul {ι : Type} (x y : Sheet Space (ι → K)) (e : ι → ι) :
    (x*y).map (fun v => v ∘ e) = (x.map (fun v => v ∘ e))*(y.map (fun v => v ∘ e)) := by
  change (x.zipWith y _).map _ = Sheet.zipWith _ _ _
  rw [Sheet.map_zipWith, Sheet.zipWith_map_left, Sheet.zipWith_map_right]; rfl

end

theorem send_clip [Fintype I] [Fintype J]
    (s : Finset Space) (hs : 0 ∈ s) (e : Equiv.Perm (I × J))
    (h : ∀ i, (e i).1 = i.1) (c : ℝ) :
    let x := outer (K := K) ((labels s (id : I → I)).shift c) (label 0 (id : J → J))
    send (wire K e) x = x := by
  dsimp only
  have k : Prod.fst ∘ e.symm = Prod.fst :=
    funext fun i => by simpa using (h (e.symm i)).symm
  have p : (wire K e).mulVec = fun v => v ∘ e.symm := funext (mulVec_wire e)
  rw [outer,Sheet.zipWith_shift_left,← outer,send_shift,clip s hs]
  rw [send,p,pre_mul,labels_precomp,labels_precomp,k,Function.id_comp]
  simp [labels,label_perm]

namespace Thermal

variable (T : Thermal K) (A B : Row Wires)

private lemma factors {I J : Type} [Finite I] [Finite J] [Nonempty I] [Nonempty J] (P : Body) :
    outer (K := K)
        ((labels P.base (id : I → I)).shift (-(P.width * logCard I / 2)))
        ((labels P.base (id : J → J)).shift (-(P.width * logCard J / 2))) =
      (labels P.base id).shift (-(P.width * logCard (I × J) / 2)) := by
  rw [outer,Sheet.zipWith_shift_right, Sheet.zipWith_shift_left, ← outer,outer_heat,
      Sheet.shift_shift, logCard_prod, mul_add, add_div, neg_add]

theorem polygon_mul (P : Body) :
    (T.polygon A P).mul (T.polygon B P) = T.polygon (A*B) P := by
  ext i t <;> exact factors (I := A.Raw i.n) (J := B.Raw i.n) P

end Thermal
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
