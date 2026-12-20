/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Combine

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Pool

open EC Igneous NSA Growth

variable {E : Env} {I A : Obj.{0}} {g : Scale} {P : Pool E I}

/-- Size criterion for repetitions. -/
def Short (k : Counts A) := ∀ z, alto.Mod (k z)

theorem Short.onPins {k : Counts I} (h : Short k) : Short (onPins k) :=
  fun p => by rw [onPins_apply]; exact h _

theorem short_volumes {a : QPack E I A}
    {w} (hw : Fine E g w) {k : Counts A}
    (h : P.Combo g a (volumes w a k)) (ge : ∀ z, Literal E (Query.rate (a z))) : Short k := by
  intro z
  have := h.mod z
  rw [volumes_apply] at this
  trop [(h.valid z).fine,ge z]

theorem Ready.make_circuit [HFinite I] (r : P.Ready g) {u} (h : P.Valid g u) :
    ∃ (a : QPack E I (extraPages I)) (k : Counts (pins I)),
      let w := 2 * u.rate
      (∃ z, a z = u) ∧
      (∀ z, Query.rate (a z) = u.rate) ∧
      (∀ z, spans w a z = 1) ∧
      P.Combo g a (spans w a) ∧ P.Combo g P.pegs (volumes w P.pegs k) ∧
      Pays (P.lines a) (P.lines (repeatBy k P.pegs)) ∧
      (∀ b i j, P.gram a (spans w a) b i j =
        P.gram P.pegs (volumes w P.pegs k) b i j) := by
  obtain ⟨L,hL,pL⟩ : ∃ L : Counts I, (∀ b i, |(u.vec b i : ℝˢ)| ≤ L i) ∧
      (∀ i, ∃ b, |(u.vec b i : ℝˢ)| = L i) := by
    have t := tileCount_pos
    standardize with t
    let : NeZero _ := ⟨t.ne'⟩
    choose b g using fun i => Finite.exists_max (fun b => |(u.vec b i : ℝ)|)
    exact ⟨fun i => (u.vec (b i) i).natAbs,fun b i => by simpa using g i b,
      fun i => ⟨b i, by simp⟩⟩
  let w := 2 * u.rate
  have pos : 0 < w := by unfold w; trop [h.fine]
  have cost i : g.Mod ((padding L i : ℝˢ) * (2 * P.rate i / w)) := by
    obtain ⟨b,e⟩ := pL i
    unfold w
    trop only [r.small.mod,h.mod b i,e,h.fine,r.fine i]
  obtain ⟨a,hit,rates,test,pay,gram,vec⟩ := P.circuit L u hL
  let := r.small
  have unit z : spans w a z = 1 := by rw [spans_apply,span,rates,div_self pos.ne']
  have valid z : P.Valid g (a z) := by
    refine ⟨?_,?_,fun b i => ?_⟩
    · rw [rates]; exact h.fine
    · rcases test z with e | e
      · rw [e]; exact h.priced
      · rw [e]; exact Query.priced_reverse h.priced
    · have c := cost i
      unfold w at c
      rw [shape,rates]
      trop only [c,vec z b i,h.fine,r.fine i]
  have peg z : P.Valid g (P.pegs z) := by rw [pegs_apply]; exact r.peg _
  refine ⟨a,onPins (padding L),hit,rates,unit,
    ⟨inferInstance,valid,fun z => by rw [unit]; trop,fun z => by rw [unit]; trop⟩,
    ⟨inferInstance,peg,?_,?_⟩,pay,?_⟩
  · intro p
    rw [volumes_apply,pegs_apply,onPins_apply,span,peg_rate]
    exact cost _
  · intro p
    rw [volumes_apply]
    trop only [h.fine,(peg p).fine]
  · intro b i j
    rw [← rawScale_eq pos valid,← repeat_gram pos peg,rawScale,gram]
    rfl

end OAI.NumberTheory.RankCircuits.Harp.Pool
