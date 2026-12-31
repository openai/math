module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.AirRelay
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.AirTail
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Headwind
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareBase

/-!
# Bare basic law from single emission law
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Supply Lab

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {n : T.Records} {r : ℝ}

structure Bell (K : Ac.{0}) [Tensor K] (c : Seal.Mode) : Prop where
  detects {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S} {p s F m} :
    x.Grown U p s F m → (∀ᶠ i in U.f, (x i).Wide) → (x.screen U F m).Detects c
  emits {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
      {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
      {p q s F m n r} :
    k.Air p q s F m n r →
    (k.projector F m n).Emits c (x.screen U F m) (y.screen V F n) r
      ((bareDepot K c).emit k F m n)

variable {c : Seal.Mode} {R : Wardrobe x} {R' : Wardrobe y}

def Wardrobe.Loan.key {m' w} (h : R.Loan U c F m G m' r w) :
    ((x.screen U F m).key c).post w.h ≅
      ((R.out.screen U G m').key c).pre ((widerCore h.includes).box (.id _)) :=
  Graph.Rep.isoPre h.gen.some ((x.lot U F m).take _) ≪≫
    eqToIso (congrArg ((R.out.scene U G m').gen c).pre
      (Lot.take_box (widerCore h.includes) h.includes.graph rfl (.id _)))


theorem ownLoan [BookLaw] [SealLaw] {m'}
    (h : (x.stage U).Admission c F m G m' r) :
    (Wardrobe.same x).Loan U c F m G m' r (x.next U c F m G m') :=
  ⟨h.includes,h.points.toPassport,h.gen⟩

variable [DayLaw]

theorem Years.Grown.ready (h : x.Grown U p s F m) : (x.scene U F m).Ready :=
  (h.refl.admission .direct).source.ready

variable [CastLaw] [CanvasLaw]

theorem Bell.loan_square (l : Bell K c)
    {k' : Shift R.out b R'.out} {p' q' s' m' n' r' a d X Y}
    (h : k.Air p q s F m n r) (h' : k'.Air p' q' s' G m' n' r')
    (eq : k'.projector G m' n' = R.change R' k.calendar G m' n')
    (u : R.Loan U c F m G m' a X)
    (v : R'.Loan V c F n G n' d Y)
    (ad : (R'.out.stage V).Admits c F G n')
    (w : ∀ᶠ i in U.f, (m' i).Enlarges (m i))
    (z : ∀ᶠ i in V.f, (n' i).Enlarges (n i)) :
    CommSq X ((bareDepot K c).emit k F m n)
      ((bareDepot K c).emit k' G m' n') Y := by
  have e := l.emits h'
  rw [eq] at e
  exact (l.emits h).square e (l.detects h.src h.ignited.wide)
    (h'.tgt.ready.seated c)
    (h.src.bench c) (h.tgt.bench c) (h'.src.bench c) (h'.tgt.bench c)
    ad u.passport v.passport
    ((h.matches_calendar.relay h.ignited.stable.calendar u.includes v.includes w z _ _).meld _)
    u.key v.key

variable [BookLaw]

theorem Bell.emission_square (l : Bell K c) {m' n' r' a d}
    (h : k.Air p q s F m n r) (h' : k.Air p q s G m' n' r')
    (u : (x.stage U).Admission c F m G m' a)
    (v : (y.stage V).Admission c F n G n' d)
    (w : ∀ᶠ i in U.f, (m' i).Enlarges (m i))
    (z : ∀ᶠ i in V.f, (n' i).Enlarges (n i)) :
    CommSq (x.next U c F m G m') ((bareDepot K c).emit k F m n)
      ((bareDepot K c).emit k G m' n') (y.next V c F n G n') :=
  l.loan_square (R := .same x) (R' := .same y) h h' rfl (ownLoan u) (ownLoan v) v.admits w z

theorem Bell.basic
    (l : Bell K c) : (bareDepot K c).BasicLaw where
  base := bareBaseRules c
  air := {
    passport h := (l.emits h).passport (h.src.bench c) (h.tgt.bench c)
    incl h h' i j := l.emission_square h h' (i.admission c) (j.admission c)
      i.aug.enlarges j.aug.enlarges
    enter h h' i j := l.emission_square h h' i.admission j.admission
      (Eventually.of_forall fun _ => .refl _) (Eventually.of_forall fun _ => .refl _) }

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
