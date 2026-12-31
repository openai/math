module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style.Tranquil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Show
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Bolt
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.ListenUL
import OAI.NumberTheory.Langlands.WireSys.ULExist

/-!
# Far sensors at a pit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply _root_.Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

open FundamentalCurve ArithmeticShtukas Dawnfold
open WireSys
variable [GenericKit.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] {L : T.Lock}
  {K : LabelKit} {R : RateAtlas K} {P : Pit S L R}

variable (d : P.Mic) [Subsingleton (Eval d.C)] (gear : Gears) (b : Bolt L)

/-- Crossing before pulling back through a subwire. -/
structure Telescope where
  cross : (L.prod (Option Unit)).Junction (fun _ : ℤ => (d.outpost gear).sys)
  valid : cross.Valid Night
  shows {V} (x : (L.prod (Option Unit)).pred V) :
    cross.rel x (fun k => (b.cast d.r.F d.r.still k).sp x)

namespace Telescope

omit [GenericKit] in
private lemma escapes : Lags.Escapes Night (fun i (_ : Unit) => i) :=
  ⟨fun _ => tendsto_id'.mpr night_late, fun _ _ h => (h rfl).elim⟩

omit [Subsingleton (Eval d.C)] in
private lemma lags (k : ℤ) :
    d.r.Lags 1 (fun _ : Unit => k) (b.cast d.r.F d.r.still k) := by
  intro j X x
  change d.r.still ((b.pin _).sp _) = _
  cases j with
  | none => rw [b.none_eq]; simp [Recording.turn]
  | some _ => rw [b.some_eq]; simp [Recording.turn]


theorem nonempty [RankQuotients.{0}] [T.SecantLaws] :
    Nonempty (Telescope d gear b) := by
  obtain ⟨D,⟨Q⟩⟩ := (bdd_const Night (d.outpost gear).sys).exists_ul
  obtain ⟨f,_,h⟩ := d.r.lags_UL 1 escapes Q
  exact ⟨⟨.into Q f, Junction.valid_into Q f, fun x => (h _ (lags d b) x).symm⟩⟩

variable {d gear b} (t : Telescope d gear b)

abbrev mission (s : Style S) (x : Col → S.clock.Color) :
    Mission (L.prod (Option Unit)) (d.outpost gear) d.scope (fun _ => s.a) :=
  ⟨ℤ, Night, s.lag d.scope x, t.cross⟩

theorem meets [HaveKinematics] {s : Style S} {f x}
    (short : s.Short d.p f x) (fresh : d.p ∉ P.ban) (rep : P.rep 1 1) :
    d.Meets (.id _) s.maple f (fun c => S.dial (x c)) (s.rig d.scope Unit) () (t.mission s x) where
  fresh := fresh
  valid := t.valid
  placed := ⟨1, _, fun _ => rep, .lag _ _
    escapes (.of_forall (lags d b)) t.shows, short.weather d.scope⟩

end Telescope

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
