module

public import OAI.NumberTheory.RankCircuits.Sharp.Realize.Pad

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} {T : Tripods S} {P : Setup F S} {α β : Type}

open Real

namespace Step

variable (K T) [Angular P] {g : ℝ}

lemma compact (hg : 1 ≤ g) (x : Desk P α) (l : Line) (f : α → Pad (exp g)) :
    ∃ y, Step K T x y id (exp (-g)) ∧ Barrier T y l (-exp (32*g)) f := by
  obtain ⟨y,k,b⟩ := Barrier.buy T x l (-exp (32*g)) f
  exact ⟨y,(k.mono (Pad.compact_cost hg)).vertical,b⟩

lemma split [Grading P] (hg : 1 ≤ g) (x : Desk P α) (l : Line)
    (f : α → Pad (exp g)) (t : ℝ) :
    ∃ y : Desk P (Pad (exp (8*g)) × α),
      Step K T x y Prod.snd (exp (-g)) ∧
      Barrier T y l (t + exp (-32*g)) Prod.fst ∧
      Barrier T y (-l) (-t + exp (-32*g)) (fun a => Pad.sub (f a.2) a.1) := by
  have := Pad.ne (exp_pos (8*g)).le
  obtain ⟨p,k⟩ := Debit.fresh x (Pad (exp (8*g)))
  obtain ⟨q,m,a'⟩ := Barrier.buy T p l (t + exp (-32*g)) Prod.fst
  obtain ⟨y,n,b⟩ := Barrier.buy T q (-l) (-t + exp (-32*g)) (fun j => Pad.sub (f j.2) j.1)
  have a : Barrier T y l (t + exp (-32*g)) Prod.fst := a'.carry (n.carry.comp Prod.fst)
  refine ⟨y,(((k.post m).post n).mono (Pad.split_cost hg t)).step ?_,a,b⟩

  intro v s h frozen
  have z : s.u.Frozen h (Pad.read K ∘ Prod.fst ∘ s.sym) := by
    refine s.u.frozen_split h _ _ (by cash [exp_pos (-32*g)]) (a.slope s _) (b.slope s (Pad.read K)) ?_
    convert frozen.comp (Pad.read K ∘ f) using 1
    ext
    simp [Pad.read_sub]
  exact fun _ _ e => Prod.ext (Pad.inj (z e)) (frozen e)

private lemma tame (L : Finset Line) {a : ℝ} (ha : 0 < a) (x : Desk P α) :
    ∃ y, Step K T x y id a ∧ ∀ l ∈ L, ∃ t, Barrier T y l t id := by
  have := x.finite
  induction L using Finset.induction generalizing a with
  | empty => exact ⟨x,Step.refl.mono ha.le,by simp⟩
  | @insert l L _ ih =>
    obtain ⟨z,k,h⟩ := ih (half_pos ha)
    obtain ⟨t,tp,large⟩ : ∃ t : ℝ, 0 < t ∧ log (Nat.card α) ≤ t * (a/2) :=
      ⟨max 1 (log (Nat.card α) / (a/2)),by cash,by cash⟩
    obtain ⟨y,n,b⟩ := Barrier.buy T z l (-t) id
    have pay : Barrier.fee (-t) * log (Nat.card α) ≤ a/2 := by
      cash [Barrier.cheap tp,Barrier.fee_pos (t := -t)]
    refine ⟨y,(k.trans n.vertical).mono (by cash), ?_⟩
    intro l' hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact ⟨_,b⟩
    · obtain ⟨t',b'⟩ := h _ hl
      exact ⟨_,b'.carry n.carry⟩

lemma ground (x : Desk P α) {a : ℝ} (ha : 0 < a) :
    ∃ y, Step K T x y id a ∧ ∀ v (s : Station K T y v), s.Safe s.sym := by
  let := Fintype.ofFinite Line
  have := x.finite
  obtain ⟨y,k,h⟩ := tame K T Finset.univ ha x
  refine ⟨y,k,?_⟩
  intro v s f i hi l
  obtain ⟨t,b⟩ := h l (Finset.mem_univ _)
  simpa only [mul_zero] using! b.mark s f hi

end Step

end OAI.NumberTheory.RankCircuits.Sharp
