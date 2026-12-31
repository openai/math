module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Strings.StringsCalm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Instrument
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dial.WaverProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Leaf.LeafBS

/-!
# Coupling the dial
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {p : Loom} {X Z : Reg R}

namespace Strings
variable (q : Strings T p X Z)
variable {U : Type} {W : Reg R} (d : Dial T p.Grid' U W) (x : W.Cut)

@[implicit_reducible]
def instrument : Instrument R p.s where
  n := p.N
  chime := q.chime
  watch := W
  shift := d.shift q.word x p.turn
  reading := (d.sensor x q.pair).x
  amp := q.amp
  p := p.P
  rep := p.rep

def lever (a : p.s.posn) := d.lever q.word (p.turn a)

lemma lever_one : q.lever d 1 = Link.refl _ := by
  rw [lever, show p.turn 1 = (fun _ => 1) from funext fun _ => key_one _,
    d.lever_one]

lemma lever_mul (a b : p.s.posn) :
    q.lever d (a*b) = q.lever d a ≫ᵢ q.lever d b := by
  rw [lever, show p.turn (a*b) = (fun z => p.turn a z * p.turn b z)
    from funext fun _ => key_mul .., d.lever_mul]
  rfl

lemma test (a b : p.s.posn) : (q.instrument d x).drum.test a b =
    (d.tug ((ind x).scale (2*p.s.T)) q.word (p.turn b) (q.loud a)).s := by
  rw [d.tug_ind _ _ _ (q.still_loud d a), add_s, tensor_zero_s]
  rfl

lemma push (a b : p.s.posn) (t) :
    (q.lever d b).iso.hom.push (((q.loud a).s.cyl W.b.gen).ge t) =
      ((q.loud a).s.cyl W.b.gen).ge t := by
  change (q.lever d b).iso.sub _ = _
  rw [← tensor_zero_s, ← IsoA.ge_score, ← mv_s, lever,
    q.still_loud d a (p.turn b)]


include q d in
private lemma d₁_eq (F G : BS (X ⊗ᵣ W)) :
    F.d₁ G = F.s.d1 G.s := by
  rw [d₁, Score.nd1, (q.word ⊗ₚ d.leaf).rk_top, div_one]

lemma test_bound (h : d.Calm x q.ink p.s.u) (a : p.s.posn) :
    ((q.instrument d x).drum.test a 1).d1 ((q.instrument d x).drum.test a a⁻¹) ≤
      p.s.u^4 := by
  rw [test,test,← q.d₁_eq d,Dial.tug,← lever,lever_one,mv_refl]
  exact q.soft_loud d x h a

variable {H : Axes R} {l : Lens}

lemma drum (ready : d.Ready x q.pair q.word p.digit H q.ink l) :
    (q.instrument d x).drum.Good (H p.s.A) where
  watch := W.neutral
  watch_one := d.leaf.rank
  word := X.neutral
  word_one := q.word.rank
  rational := ready.rational
  acts a b := congrArg (fun e => e.iso.hom) (q.lever_mul d a b).symm
  act_one := congrArg (fun e => e.iso.hom) (q.lever_one d)
  acts_integral a := (q.lever d a).fits.1
  inputs := (q.cell.x.scale q.amp).allowed
  range a := q.capped_loud a
  center a := (q.word.mean_eq (q.loud a)).symm.trans (q.clean_loud a).mean
  fixes := q.push d
  test := q.test_bound d x ready.calm
  small := ready.small
  cheap := ready.cheap

end Strings
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
