module

public import OAI.NumberTheory.Langlands.Recording.Console.Cue.Double
public import OAI.NumberTheory.Langlands.Recording.Console.Cue.Ready

/-! Selection on tidy cues. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

namespace Cue

open Loom

def Signal (L ε w : ℝ) (N : ℕ) : Prop :=
  ∀ {I : Type} {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
      [TensorMeasured C] [QLinear C] [Flex C]
      {m : Motion I C} {δ : ℝ} {k : ℕ} {X Y A},
      Play m L δ A → (k+1 : ℝ) * δ ≤ w → ∀ {u : Cue X Y A}, u.Snug N k →
        ∃ (W B : Room I C) (a : Plug A W B), W.Pos ∧ u.Ready m ε a

theorem signal [HasMixer] (L : ℝ) {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ w > 0, Signal L ε w N := by
  let J := Fin (2*N+1)
  let k₀ : J × J := ⟨⟨_,Nat.lt_succ_self _⟩, ⟨_,Nat.lt_succ_self _⟩⟩
  let : Nonempty J := ⟨k₀.1⟩
  obtain ⟨r,p,c⟩ := attenuate he (Nat.card (J × J) * 528)
  obtain ⟨v,q,h⟩ := double L p
  obtain ⟨t,s,b⟩ := attenuate q (10000 * N)
  refine ⟨min (r / 16) (min v t), by positivity, ?_⟩
  intro I C _ _ _ _ _ _ m δ k X Y A z low u f
  obtain ⟨l,l'⟩ := le_min_iff.mp low
  obtain ⟨w,w'⟩ := le_min_iff.mp l'
  have e : δ ≤ (k+1 : ℝ) * δ := by
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) z.bit_nonneg]
  have cheap : 16 * δ ≤ r := by linarith only [e.trans l]
  obtain ⟨W,pw,⟨x⟩,⟨y⟩⟩ := windup f.fitX f.fitY
  let B := join A W
  let a := Plug.cast A W
  let s₀ := spool B k₀
  have z' := z.patch a pw
  have z'' := z'.patch (place B J) box_pos
  have f' := f.patch (Plug.cast ..) (Plug.cast ..) a
  have g := f'.toSparse.insert x y s₀
  have d : (10000 * N) * ((k+1 : ℝ) * δ) ≤ v :=
    le_trans (mul_le_mul_of_nonneg_left w' (by positivity)) b
  obtain ⟨V,D,i,j,star⟩ := h z'' (e.trans w) _
    ((z''.controlled_sum g.g).trans d)
    ((z''.controlled_sum g.p).trans d)
    ((z''.controlled_sum g.q).trans d)
  exact ⟨_,_,a.thenPlug ((place B J).thenPlug i),join_pos pw (join_pos box_pos j),
    (ready_wound z' c cheap j star).pre⟩

theorem Signal.group {L ε w : ℝ} {N : ℕ} (h : Signal L ε w N)
    {I : Type} {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
    [TensorMeasured C] [QLinear C] [Flex C]
    {m : Motion I C} {δ : ℝ} {k : ℕ} {F : Type} [Finite F]
    {X Y : F → Room I C} {A : Room I C}
    (z : Play m L δ A) (low : (k+1 : ℝ) * δ ≤ w)
    {u : ∀ i, Cue (X i) (Y i) A} (f : ∀ i, (u i).Snug N k) :
    ∃ (W B : Room I C) (a : Plug A W B), W.Pos ∧ ∀ i, (u i).Ready m ε a := by
  classical
  let := Fintype.ofFinite F
  suffices ∀ s : Finset F,
      ∃ (W B : Room I C) (a : Plug A W B), W.Pos ∧ ∀ i ∈ s, (u i).Ready m ε a by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,_,Plug.dry A,blank_pos,by simp⟩
  | insert i s _ ih =>
    obtain ⟨W,B,a,p,r⟩ := ih
    have z' := z.patch a p
    obtain ⟨V,D,b,q,t⟩ := h z' low ((f i).patch (Plug.cast ..) (Plug.cast ..) a)
    refine ⟨_,_,a.thenPlug b,join_pos p q,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with eq|m
    · subst j
      exact t.pre
    · exact (r j m).post z' b q

end Cue

end OAI.NumberTheory.Langlands.Recording.Console
