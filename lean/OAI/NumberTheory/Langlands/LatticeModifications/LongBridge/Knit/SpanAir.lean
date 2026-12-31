module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Knit.Air
public import OAI.NumberTheory.Langlands.AFSq

/-! Transport of intervals through air. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT

namespace Knit

variable [Serre.Available.{0}] {I K : Type} {J : I → Type}
    {U : UFrame I} {g : ∀ i, Fog (J i)} {V : UFrame K} (w : Knit U g V)
    {X Y X' Y' : ∀ i, (g i).world}

def span (q : ∀ i, Sq (X i) (Y i)) : Sq (w.air.obj X) (w.air.obj Y) :=
  Sq.span (w.air.map fun i => (q i).hi.incl) (w.air.map fun i => (q i).proj)
    (w.map_monic (.of_forall fun i => (q i).hi.incl_monic))
    (w.map_epic (.of_forall fun i => (q i).proj_epic))

lemma span_hi (q : ∀ i, Sq (X i) (Y i)) :
    (w.span q).hi = w.air.cut (fun i => (q i).hi) := by
  rw [span, Sq.span_hi, ← Fuse.cut_range]
  simp only [Sb.range_incl]

lemma span_lo (q : ∀ i, Sq (X i) (Y i)) :
    (w.span q).lo = w.air.cut (fun i => (q i).lo) := by
  rw [span, Sq.span_lo, ← Fuse.cut_ker, ← Fuse.cut_push]
  apply congrArg
  funext i
  rw [Sq.ker_proj, Mor.push_pull, Sb.range_incl, inf_eq_left.mpr (q i).lo_le_hi]

lemma span_square {q : ∀ i, Sq (X i) (Y i)} {r : ∀ i, Sq (X' i) (Y' i)}
    {f : ∀ i, Mor (X i) (X' i)} {h : ∀ i, Mor (Y i) (Y' i)} (sq : ∀ i, (q i).Square (r i) (f i) (h i)) :
    (w.span q).Square (w.span r) (w.air.map f) (w.air.map h) := by
  have k (i) : (f i).Sends (q i).hi (r i).hi := Mor.sends_iff_push.mpr (sq i).carries.hi
  apply Sq.square_span (w.air.map fun i => (k i).restrict)
  · rw [← Fuse.map_seq, ← Fuse.map_seq]
    simp only [Mor.Sends.restrict_incl]
  · rw [← Fuse.map_seq, ← Fuse.map_seq]
    apply congrArg
    funext i
    apply Mor.ext; intro x
    rw [Mor.seq_apply, Mor.seq_apply]
    symm
    rw [← Sq.has_incl, Mor.Sends.restrict_incl_apply]
    exact sq i ((q i).has_proj x)

end Knit
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
