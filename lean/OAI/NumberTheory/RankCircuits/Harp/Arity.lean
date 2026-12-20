module

public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

/-!
# Indexing books and sums

Two helpers for the spectral NS proof.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth

variable {I J K : Obj.{0}} {G : Scale}

/-- Index by a disjoint union. -/
@[internal] def UnionObj (I J : Obj.{0}) : Obj := ★(I ⊕ J)

namespace UnionObj

@[internal] def left (i : I) : UnionObj I J := ★(.inl i)
@[internal] def right (j : J) : UnionObj I J := ★(.inr j)
@[internal] def elim (a : I ⟶ᵢ K) (b : J ⟶ᵢ K) : UnionObj I J ⟶ᵢ K := ★(Sum.elim a b)

theorem cases (k : UnionObj I J) : (∃ i, k = left i) ∨ ∃ j, k = right j := by
  standardize
  cases k
  · exact .inl ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩

@[simp] theorem elim_left (a : I ⟶ᵢ K) (b : J ⟶ᵢ K) (i : I) :
    elim a b (left i) = a i := by standardize; rfl
@[simp] theorem elim_right (a : I ⟶ᵢ K) (b : J ⟶ᵢ K) (j : J) :
    elim a b (right j) = b j := by standardize; rfl

instance [fi : HFinite I] [fj : HFinite J] : HFinite (UnionObj I J) := by
  standardize with fi fj; infer_instance

instance [G.Small I] [G.Small J] : G.Small (UnionObj I J) := by
  have fi := G.small_hFinite I
  have fj := G.small_hFinite J
  have : (hcard (UnionObj I J) : ℝˢ) = hcard I + hcard J := by
    standardize with fi fj; rw [Nat.card_sum,Nat.cast_add]
  exact ⟨inferInstance, this.symm ▸ (G.small_mod I).add (G.small_mod J)⟩

theorem sum [G.Small I] [G.Small J] {f : UnionObj I J → G.R} (hf : Legal f) :
    Scale.sum f = Scale.sum (fun i => f (left i)) + Scale.sum (fun j => f (right j)) := by
  have fi := G.small_hFinite I
  have fj := G.small_hFinite J
  obtain ⟨a,ha⟩ := hf.approxRes
  have e : hsum a = hsum (fun i => a (left i)) + hsum (fun j => a (right j)) := by
    standardize with fi fj
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    simp only [FMeasure.eval_count]
    convert Fintype.sum_sum_type a using 2
    exact Finset.ext fun _ => by simp
  rtrop only [e,Scale.sum_approx (by legal) ha,
    Scale.sum_approx (by legal) (fun i => ha (left i)),
    Scale.sum_approx (by legal) (fun j => ha (right j))]

end UnionObj

/-- Repeat each index according to a count function. -/
@[internal] def Reps (k : I ⟶ᵢ ℕˢ) : Obj := ★(Σ i, Fin (k i))

@[internal] def Reps.index {k : I ⟶ᵢ ℕˢ} (p : Reps k) : I := ★(p.1)

@[internal] def repeatBy (k : I ⟶ᵢ ℕˢ) (a : I ⟶ᵢ J) : Reps k ⟶ᵢ J :=
  ★(fun p => a p.1)

@[simp] theorem repeatBy_apply (k : I ⟶ᵢ ℕˢ) (a : I ⟶ᵢ J) (p) :
    repeatBy k a p = a (Reps.index p) := by standardize; rfl

instance [fi : HFinite I] (k : I ⟶ᵢ ℕˢ) : HFinite (Reps k) := by
  standardize with fi; infer_instance

theorem small_reps [G.Small I] {k : I ⟶ᵢ ℕˢ} (m : ∀ i, G.Mod (k i)) :
    G.Small (Reps k) := by
  have fi := G.small_hFinite I
  have e : (hcard (Reps k) : ℝˢ) = hsum (fun i => k i) := by
    standardize with fi
    let := Fintype.ofFinite I
    rw [Nat.card_sigma,Nat.cast_sum]
    simp only [Nat.card_fin]
    rfl
  refine ⟨inferInstance, ?_⟩
  rw [e]
  apply heval_mod _ _ (fun i _ => m i)
  legal

theorem hsum_reps [fi : HFinite I] (k : I ⟶ᵢ ℕˢ) (a : I ⟶ᵢ ℝˢ) :
    hsum (fun p : Reps k => a (Reps.index p)) = hsum (fun i => (k i : ℝˢ) * a i) := by
  standardize with fi
  let := Fintype.ofFinite I
  simp only [FMeasure.eval_count]
  convert (show (∑ p : Σ i, Fin (k i), a p.1) = ∑ i, (k i : ℝ) * a i by
    simp [Fintype.sum_sigma]) using 2
  exact Finset.ext fun _ => by simp

theorem sum_reps [G.Small I] {k : I ⟶ᵢ ℕˢ} (m : ∀ i, G.Mod (k i))
    {f : I → G.R} (hf : Legal f) :
    letI := small_reps m
    Scale.sum (fun p : Reps k => f (Reps.index p)) =
      Scale.sum (fun i => G.res (k i) * f i) := by
  let := small_reps m
  have fi := G.small_hFinite I
  obtain ⟨a,ha⟩ := hf.approxRes
  have h i : (k i : ℝˢ) * a i =ₐ[G.v] (G.res (k i) * f i).val := by
    rw [Scale.R.val_mul]
    exact (Scale.res_approx (m i)).mul (ha i) (m i) (by rtrop only [ha i])
  rtrop only [hsum_reps k a,Scale.sum_approx (by legal) h,
    Scale.sum_approx (by legal) (fun p : Reps k => ha (Reps.index p))]

end OAI.NumberTheory.RankCircuits.Harp
