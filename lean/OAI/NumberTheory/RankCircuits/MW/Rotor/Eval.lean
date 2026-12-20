/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Pack
public import OAI.NumberTheory.RankCircuits.MW.Rotor.Fare
public import OAI.NumberTheory.RankCircuits.MW.Cabinet.Sum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Rotor

open NSA Growth HX HX.Obj Square Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} (R : Rotor C S)

namespace Pack
variable {R} (P : R.Pack)
open Book Stage Tariff

open EC

@[internal] def eval (x : C.Loop) (z : Ink) (s : P.Sheet) (q : P.Word) : C.Line :=
  ★[p := P.f](p.eval z s q ∘ x)
@[internal] def letter (z : Ink) (b : Bool) (q : P.Word) : Card C.E :=
  ★[p := P.f](p.letter z b q)

@[internal] def coeff (s : P.Sheet) (q : P.Word) : C.k.K :=
  ★[p := P.f](p.coeff s q)

def rawKey {E : Env} {j : Job E} (p : j.Palette) (q : p.Word) : Spectral.Test j where
  label := p.tagBase q
  den := p.dye 0 false q
  num := p.dye 0 true q
  den_sec := p.dye_zero_sec ..
  num_sec := p.dye_zero_sec ..
  cover := p.dye_cover q
  read := p.letter 0 true q
  read_ne _ := (p.letter_stamp j.paint_zero _ _ _).ne
  agree := p.dye_agree j.paint_zero _ _

@[internal] def test (q : P.Word) : Test C.E :=
  ★[p := P.f](rawKey p q)

theorem blue (q) : Blue (P.test q) := by
  standardize; intro x; exact Job.Palette.letter_blue _ _ _ _

variable (x : C.Loop)

theorem letter_zero (q) : C.draw x (P.letter 0 false q) = 1 := by
  standardize; ext; exact Job.Palette.letter_zero _ _ _
theorem letter_probe (q) : C.draw x (P.letter 0 true q) = C.probe x (P.test q) := by
  standardize; rfl


variable {z : Ink}

theorem letter_ratio (m : R.Mark z) (b q) : Ratio 2 z (P.letter z b q) := by
  have h := m.paint; standardize with h; norm_num; exact Job.Palette.letter_ratio _ h _ _

theorem letter_quiet (m : R.Mark z) (b q) :
    C.Quiet S.k.f (C.draw x (P.letter z b q)) := by
  apply Sign.gentle (m.fund.modest.add (spare_post S).modest)
  unfold stamp; rw [←post_eq]
  have h := m.paint; standardize with h
  intro i; exact (Job.Palette.letter_stamp _ h _ _ _).cost

theorem letter_works (m : R.Mark z) (b q) : C.Works (C.draw x (P.letter z b q)) :=
  ⟨(P.letter_quiet x m b q).mono (by trop), (P.letter_ratio m b q).bright _⟩

theorem eval_sign (m : R.Mark z) (s q) :
    C.Sign (stamp C z + post C.E 0) (P.eval x z s q) := by
  unfold stamp; rw [←post_eq]
  have h := m.paint; standardize with h
  intro i; exact (Job.Palette.eval_stamp _ h _ _ _).cost

theorem eval_soft (m : R.Mark z) (s q) :
    C.Soft (P.eval x z s q) :=
  (P.eval_sign x m s q).soft (m.fund.modest.add (spare_post S).modest)

theorem coeff_lite (s q) : S.Lite (P.coeff s q) := by
  have l : logHt (P.coeff s q) ≤ P.m^2 := by
    standardize; exact Job.Palette.coeff_ht _ _ _
  unfold Lite; trop only [l,P.rates,logHt_nn (P.coeff s q)]


private theorem rawRead {E : Env} {j : Job E} (p : j.Palette) (z : EC.Z) (b : Bool)
    (q k : p.Word) (x : Grid j.d) :
    let a := ∑ i : p.Word, p.coeff (reindex p b i).val q * p.eval z (reindex p b i).val k x
    (q=k → a=p.letter z b q x) ∧ (q≠k → a=0) := by
  classical
  dsimp only
  rw [(reindex p b).sum_comp
    (fun s => p.coeff s.val q * p.eval z s.val k x), Job.Palette.extract]
  constructor <;> intro e <;> simp [e]

private theorem readout (z : Ink) (b : Bool) (q k : P.Word)
    (v : P.Word ⟶ᵢ C.Line)
    (e : ∀ i, v i = C.const (P.coeff (P.wing b i) q) * P.eval x z (P.wing b i) k) :
    (q=k → C.join v = C.draw x (P.letter z b q)) ∧
    (q≠k → C.join v = 0) := by
  standardize with e
  constructor
  · intro a; funext i
    simp only [Finset.sum_apply,e,Pi.mul_apply,Function.comp_apply]
    convert! (rawRead _ z b q k (x i)).1 a
  · intro a; funext i
    simp only [Finset.sum_apply,e,Pi.mul_apply,Function.comp_apply,Pi.zero_apply]
    convert! (rawRead _ z b q k (x i)).2 a

def pitch (z : Ink) (b : Bool) (q : P.Word) : S.V.Aut :=
  C.play S.s (C.draw x (P.letter z b q))

def note (z : Ink) (s : P.Sheet) (q : P.Word) : S.V.End :=
  C.listen S.s (P.eval x z s q)

def tune (s : P.Sheet) (q : P.Word) : S.V.End :=
  C.listen S.s (C.const (P.coeff s q))

@[legal] theorem legal_pitch (z b) : Legal (P.pitch x z b) := by unfold pitch; legal
@[legal] theorem legal_note : Legal P.note := by unfold note; legal
@[legal] theorem legal_tune : Legal P.tune := by unfold tune; legal

@[simp] theorem pitch_zero (q) : P.pitch x 0 false q = 1 := by
  rw [pitch, P.letter_zero, play_one S.live]

theorem chord [DecidableEq P.Word] (m : R.Mark z) (b : Bool) (q k : P.Word) :
    (∑ₕ i, (P.tune (P.wing b i) q).comp (P.note x z (P.wing b i) k)) =
      if q=k then (P.pitch x z b q).hom else 0 := by
  obtain ⟨v,e⟩ := (show Legal (fun i =>
    C.const (P.coeff (P.wing b i) q) * P.eval x z (P.wing b i) k) by legal).internal
  have f := fun i => (congrFun e i).symm
  have r := P.readout x z b q k v f
  trans C.listen S.s (C.join v)
  · have sm : C.u.Mod (hcard P.Word) := by trop only [P.small]
    rw [listen_join S.live sm]
    · refine Hom.sum_congr (fun i => ?_)
      rw [f]
      exact (listen_mul S.live (lite_soft (P.coeff_lite ..)) (P.eval_soft x m _ k)).symm
    · intro i; rw [f]
      exact (lite_soft (P.coeff_lite ..)).mul (P.eval_soft x m _ k)
  · split
    · rename_i a; rw [r.1 a,pitch,(P.letter_works x m ..).sound S.live]
    · rename_i a; rw [r.2 a,listen_zero S.live]
