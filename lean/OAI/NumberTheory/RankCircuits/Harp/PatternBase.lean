/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.PatternSlice
public import OAI.NumberTheory.RankCircuits.Harp.Chant

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Pattern

open EC Igneous Square NSA Growth IPred
open scoped Classical
variable {E : Env} {I J C : Obj.{0}}

variable (c : ToneSpace E ⟶ᵢ C) (h : Book E J) (x : Book E I)
  (u : IPred (IPred I)) (e : Ink E I J)

@[internal] def bed (j : J) : Line E :=
  blend (overlay (stamp x u) (patchBook c)) (opack fun r => e (ipair j r))

theorem sing_unpack [a : HFinite I] [b : HFinite J] :
    sing c h x u e =
      chant (opack fun j => bed c x u e j * h j) := by
  standardize with a b
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp only [finsum_eq_sum_of_fintype,Spectral.overlays]
  funext p
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.mul_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.mul_apply]; ring

theorem soft_bed (small : alto.Small I) (cheap : CheapBook x)
    (hw : SoftInk e) (j) : Soft (bed c x u e j) := by
  unfold bed
  apply Written.soft _ ((portable_stamp u small cheap).overlay (portable_patchBook c))
  refine ⟨_,fun r => ?_, rfl⟩
  exact (show (opack fun v => e (ipair j v)) r = e (ipair j r) by standardize; rfl)
    ▸ hw _

theorem dyed_bed [a : HFinite I] (b : ∀ i, Dyed c (x i)) (j) :
    Dyed c (bed c x u e j) := by
  standardize with a b
  let := Fintype.ofFinite I
  intro p q hp
  simp only [finsum_eq_sum_of_fintype,Spectral.overlays,Pi.mul_apply,Spectral.patches,hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq (r) : Spectral.Pattern.stamp x u r p = Spectral.Pattern.stamp x u r q := by
    unfold Spectral.Pattern.stamp
    split
    swap
    · rfl
    simp only [Spectral.word, finprod_eq_prod_of_fintype, Finset.prod_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    split
    · exact b k _ _ hp
    rfl
  rw [eq]

variable {m : ℕˢ}

theorem dyed_tick (j : HFin m) : Dyed c (tick E j) := by
  standardize; intros; rfl

theorem dyed_mix_empty (p : Tab I m) (i) :
    Dyed c (mix x emptyP p i) := by
  rw [mix_apply,ite_eq_right (by standardize; simp)]; exact dyed_tick _ _

theorem recombine [a : HFinite I] [b : HFinite J] (w : Weight I) (s : IPred I)
    (n : ℕˢ) (bound : ∀ r, r ∈ u → accent w s r < n) :
    sing c h x u e =
      chant (opack fun i : HFin n => sing c h x (slice w u s (hval i)) e) := by
  standardize with a b bound
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp only [finsum_eq_sum_of_fintype,Spectral.overlays]
  funext p
  rw [Finset.sum_comm (f:=fun (i : Fin n) _ => _)]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases t : u q.2.1
  · let k : Fin n := ⟨_,bound q.2.1 t⟩
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp [k,t,Spectral.Pattern.stamp,Spectral.Pattern.slice]
    · intro i _ ne
      have : Spectral.Pattern.accent w s q.2.1 ≠ i.val := (Fin.val_ne_of_ne ne).symm
      simp [Spectral.Pattern.stamp,Spectral.Pattern.slice,this]
  · simp [t,Spectral.Pattern.stamp,Spectral.Pattern.slice]

end OAI.NumberTheory.RankCircuits.Harp.Pattern
