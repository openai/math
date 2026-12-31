module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Coat
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Mono
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Tuning

/-!
# One fee pays a mixed word
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

def tune (S : Scheme) : Strings.Tuning where
  arity := S.arity
  width Y := S.width Y

lemma net_tune : (S.net d A : ℝ) =
    S.width (S.base d A) - S.tune.debt (S.cell d A).G := by
  simp [net,tune,debit,cell,Strings.Tuning.debt,Strings.Tuning.cost]

lemma grain_stroke {Y} (m : Y ∈ S.dust d A) : S.Stroke Y := by
  obtain ⟨_,_,k⟩ := mem_biUnion.mp m
  refine ⟨?_,fun _ g => Brush.col_eq (Brush.grains_sub k g)⟩
  obtain ⟨_,_,rfl⟩ := mem_image.mp k
  exact Brush.grain_ne ..

lemma grain_pairwise : (S.dust d A : Set Badges).Pairwise Disjoint := by
  intro Y y Z z n
  obtain ⟨t,_,j⟩ := mem_biUnion.mp y
  obtain ⟨u,_,k⟩ := mem_biUnion.mp z
  rcases eq_or_ne t u with rfl|e
  · obtain ⟨_,_,rfl⟩ := mem_image.mp j
    obtain ⟨_,_,rfl⟩ := mem_image.mp k
    exact Brush.grain_disjoint _ (fun g => n (congrArg _ g))
  exact (Brush.fresh (by exact e)).mono (Brush.grains_sub j) (Brush.grains_sub k)

lemma grain_lag {Y} (k : Y ∈ S.dust d A) :
    (T.shelf S.face).Lags Y (S.base d A) := by
  obtain ⟨t,q,j⟩ := mem_biUnion.mp k
  obtain ⟨_,_,rfl⟩ := mem_image.mp j
  intro y g
  obtain ⟨_,_,rfl⟩ := mem_image.mp g
  obtain ⟨x,m⟩ := (S.brush (dials d) t).paid_ne
  have a : x ∈ S.base d A := mem_biUnion.mpr ⟨_,q,m⟩
  obtain ⟨_,_,rfl⟩ := mem_image.mp m
  refine ⟨_,a,rfl,Or.inr ⟨rfl,Request.exp_lt.mpr ?_⟩⟩
  simp [Brush.minus,Brush.plus,Request.priority,Prod.Lex.lt_iff]

lemma Legible.fee (p : S.Legible d T) (a : A ⊆ T.kit.tokens)
    (g : 0 ≤ A.width S.col) (x : S.Coat A) (n : ¬ A.Plain) :
    Strings.Fee (T.shelf S.face) S.col.1 S.face (S.cell d A)
      (S.width (S.base d A)) S.tune := by
  have h := S.stroke d (nonempty_iff_ne_empty.mpr
    (show A ≠ ∅ from fun e => n (by simp [e,Tokens.Plain])))
  refine {
    base := h.unary (p.base a)
    slots := S.face_slots
    width_base := h.width_eq
    grains := nonempty_iff_ne_empty.mpr (dust_empty_iff.not.mpr n)
    each _ m := (grain_stroke m).unary (mem_powerset.mp (p.dust a m))
    width_grains _ m := (grain_stroke m).width_eq
    lags _ m := grain_lag m
    disj _ m := clean m
    pairs := grain_pairwise
    grain_pos _ m := (grain_stroke m).pos
    surplus := ?_
  }
  rw [← sub_pos,← net_tune]
  exact Rat.cast_pos.mpr ((dials d).beta_pos.trans_le (p.surplus a g x n))

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
