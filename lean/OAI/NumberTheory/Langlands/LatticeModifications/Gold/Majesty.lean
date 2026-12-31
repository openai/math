module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Salary
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Aura

/-! # Economic hypotheses for chest operations -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open PIT Supply Custodian Clerk Ministry
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
  {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}
  [Serre.Available.{0}]
  {Q : Floor r h e}
  {paint : Worth.Paint S r} {x : Qty} {b : Batch M.N} {j : ℝ}

abbrev Batik (Q : Floor r h e) (x : Qty) (b : Batch M.N) :=
  BL ((dial Q).roll (voice r L (pick r L x b).a))

abbrev twine (Q : Floor r h e) (x : Qty) (d : Bool) : S.clock.Pigment → ℝ :=
  Q.color d ((wing r s d).here (x.onSlots {s.slot d}))

abbrev movie (Q : Floor r h e) (x : Qty) (b : Batch M.N) (d) (f) :=
  (chest Q d f x b).prism.film

structure Majesty (Q : Floor r h e) (paint : Worth.Paint S r)
    (x : Qty) (b : Batch M.N) (j : ℝ)
    (D : Duty s.Pair (Worth.Mask S) (Batik Q x b)) (w : Pane.Law) : Prop where
  ok : w.ok j
  pos : 0 < j
  backing : ∃ b m price, Salary Q b m price ∧ D = salary Ω price
  lust : Lustrous e.P Ω (twine Q x) D
  mirror : D.Pair Prod.snd Prod.fst
  paid {d f} : e.P.O.Valid f → Flat (e.toll d f) ∧
    D.pay (e.toll d f) = (movie Q x b d f).M
  royal {d f} : Fund Q paint d f x j →
    D.Royal (e.toll d f) (movie Q x b d f).M (movie Q x b d f).L (Worth.mass Ω) w
  bare : D.Royal 0 (movie Q x b false 0).M (movie Q x b false 0).L (Worth.mass Ω) w

structure Splendor (Q : Floor r h e) (paint : Worth.Paint S r) : Prop where
  basic : Q.Basic
  aura : Aura Q paint
  wages {x : Qty} {b : Batch M.N} {j : ℝ} : Audience r x b → Broad e r paint x j →
    ∃ D w, Majesty Q paint x b j D w

omit [Serre.Available] in
lemma valid_zero (q : Q.Basic) : e.P.O.Valid 0 :=
  ⟨(q.good false).sound.const_mem 0, fun _ ↦ le_rfl⟩

omit [Serre.Available] in
lemma fund_valid (q : Q.Basic) {d f} (fund : Fund Q paint d f x j) :
    e.P.O.Valid f := by
  rcases fund with ⟨rfl,_⟩ | ⟨_,_,_,_,h⟩
  · exact valid_zero q
  · exact h.live.valid

omit [Serre.Available] in
lemma toll_nn (q : Q.Basic) {f} (d) (hf : e.P.O.Valid f) : 0 ≤ e.toll d f :=
  fun _ ↦ hf.nonneg (q.good false).debit _

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
