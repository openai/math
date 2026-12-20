/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Rolled
public import OAI.NumberTheory.RankCircuits.Harp.Slots
public import OAI.NumberTheory.RankCircuits.Harp.PatternBase

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Arc

open NSA Growth ScaleSeq EC Igneous

open Pattern Square
variable {E : Env} {I : Obj.{0}}

open IPred

lemma soft_utter {x : Book E I} (si : alto.Small I)
    (cx : CheapBook x) {e : ArcInk E I} (ce : SoftInk e) :
    Soft (utter x e) :=
  soft_sing _ _ (portable_oneBook soft_one) si cx ce

lemma dyed_utter [f : HFinite I] {x : Book E I} (e : ArcInk E I)
    (dyed : ∀ i, Dyed (tileColor E) (x i)) :
    Dyed (tileColor E) (utter x e) := by
  have h := dyed_bed (tileColor E) x fullP e dyed (std ())
  change Dyed _ (sing (tileColor E) (oneBook 1) x fullP e)
  rw [sing_unpack]
  standardize with h
  simpa [finsum_eq_sum_of_fintype] using h

variable {m : ℕˢ}

/-- Derivative for one additional letter, for pencil interpolation. -/
@[internal] def delta (x : Book E I) (s : IPred I) (p : Tab I m)
    (i : I) (e : ArcInk E I) :=
  sing (tileColor E) (oneBook 1) (light x s p i) (through i fullP) e

lemma soft_delta {x : Book E I} (si : alto.Small I) (cx : CheapBook x)
    {e : ArcInk E I} (ce : SoftInk e) (M : heightS.Mod m)
    (s : IPred I) (p : Tab I m) (i : I) :
    Soft (delta x s p i e) :=
  soft_sing _ _ (portable_oneBook soft_one) si (cheap_light cx M s p i) ce

lemma staged [HFinite I] (x : Book E I) (e : ArcInk E I)
    {s : IPred I} (p : Tab I m) {i : I} (hi : i ∉ s) (j : HFin m) :
    utter (mix x (plus i s) p) e =
      utter (mix x s (set p i j)) e +
      delta x s p i e * (x i - tick E j) := by
  rw [show delta x s p i e * (x i - tick E j) =
      (x i - tick E j) * delta x s p i e by standardize; exact mul_comm ..]
  exact stepped_plain _ _ _ _ _ _ _ hi _ _

lemma staged_diff [HFinite I] (x : Book E I) (e : ArcInk E I)
    {s : IPred I} (p : Tab I m) {i : I} (hi : i ∉ s) (j k : HFin m) :
    utter (mix x s (set p i j)) e - utter (mix x s (set p i k)) e =
      delta x s p i e * (tick E j - tick E k) := by
  rw [show delta x s p i e * (tick E j - tick E k) =
      (tick E j - tick E k) * delta x s p i e by standardize; exact mul_comm ..]
  exact tilted_plain _ _ _ _ _ _ _ hi _ _ _

end OAI.NumberTheory.RankCircuits.Harp.Arc
