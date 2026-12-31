module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.NarrowCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ColorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Laws.Away

/-!
# Width transfer for payments via offset completion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Mixed

lemma boxHop [ColorTheory] {B : Base} [B.R.Ambient]
    (hB : Palettes.Good B.pal Set.univ) {s : Spindle B.R}
    (hs : s.Valid B.pal Set.univ 1) (p : Nat.Primes) [(B.prime p).canSpec.Good] :
    BoxHop B s p := by
  intro b I hI a w w' ha hw h
  obtain ⟨q,hq⟩ := exists_ne p
  have hw₀ := (mul_pos I.len_pos ha).trans hw
  have hop : Hop w' w (Finsupp.single q (w' - w)) :=
    ⟨Finsupp.single_nonneg.mpr (sub_nonneg.mpr h.le), hw₀.le,
      by rw [Finsupp.degree_single, sub_sub_cancel]⟩
  refine ⟨_, fun _ => hs.push hop (Set.mem_univ _), fun r => ?_⟩

  let J : Box 0.54 := ⟨⟨I.lo,I.hi,I.lt,hI⟩, a, ha⟩
  have hJ : J.mass < w := (mul_comm a I.len).trans_lt hw
  have eq : stamp I (1 : (⊥ : GField).G) a = J.profile := by
    have : Subsingleton (⊥ : GField).G :=
      Fintype.card_le_one_iff_subsingleton.mp (by
        rw [← Nat.card_eq_fintype_card, bot_card])
    have : ({1} : Set (⊥ : GField).G) = Set.univ :=
      Set.eq_univ_of_forall fun _ => Subsingleton.elim ..
    rw [stamp,this]
    rfl

  have c := hs.closes hB
  have k := c.valid.away hJ h.le (B.prime p).canSpec (c.valid.coprime hq) 0 r
  rw [c.ev J (hw₀.trans h).le] at k
  rw [eq]
  exact k

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
