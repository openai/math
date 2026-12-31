module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.WideFilm.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears.Horizontal
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Finale
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.PoolMap

/-!
# Widening square for direct shots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.WideFilm

open Supply Emission _root_.CategoryTheory

variable {E : Type} [Field E] [NumberField E] {g : FieldSetup E}
variable {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Script}

variable {R : Theme I}
variable {b : U.Branch (stage V)}

variable {q : WideFilm l K S} {P : PairYears K R} {m : Seal.Mode}
variable {e : P.yr.Buttons} {s : ℕ → ℕ}
variable {c F : Face} {T : J → Terrain l y} {w W : J → ℝ}
variable {k : Shift P.yr b (q.film.finalYears w)}
  {k' : Shift P.wide b (q.film.finalYears W)}
variable {i : R.Pad U} {a r : ℝ}

local notation "D" => bareDepot K m

open Filter Lab
variable [PairYears.HorizontalLaw]
variable (stretch : q.reel.Stretches w W r)
variable (narr : q.film.Shot e q.dials s c F T w k i a)
variable (wide : q.film.Shot (x := P.wide) e q.dials s c F T W k' i a)
include stretch narr wide

private lemma liftPassport (m : Seal.Mode) :
    ∀ᶠ j in V.f,
      (q.film.terminal (bareDepot K m) c F (T j) (w j)).Passport
        (q.film.terminal (bareDepot K m) c F (T j) (W j))
        (.id _) r (q.lift m c F (T j) (w j) (W j)) := by
  filter_upwards [narr.choir.rows, wide.choir.rows] with j nj wj
  let rows := q.reel.pair (fun _ : Index => w j) (fun _ => W j)
  have sp : rows.Spans frame r := (stretch.comp (fun _ => j)).spans _
  have both : rows.Both frame (q.reel.coupon (fun _ => w j)) s c (q.film.pad F (T j)).data :=
    ⟨nj,wj⟩
  exact (sp.shelf m).passport both

variable [BookLaw] [Price.InitialAPI]

/-- Widening square for direct shots. -/
theorem panel (src : P.Spans U r)
    (al : P.Aligned (q.finalPair w W) k k') (law : (D).Law) :
    q.Panel P m c F T w W k k' i where
  square :=
    have tgt : (q.finalPair w W).Spans (stage V) r :=
      (stretch.comp Sigma.fst).spans _
    src.sendOff tgt al narr wide m
  via := by
    have pass := liftPassport (P := P) (q := q) stretch narr wide m
    have leg : Venue.PoolLeg V
        (fun j => q.film.terminal D c F (T j) (w j))
        (fun j => q.film.terminal D c F (T j) (W j))
        (.id _) (q.lifts m c F T w W) r := by
      refine ⟨?_,?_,pass.exists.choose_spec.safe,?_⟩
      · obtain ⟨ci, fin, h⟩ := narr.choir.stock law
        exact ⟨ci, fin, c.light s, h.mono fun _ x => x.bench⟩
      · obtain ⟨ci, fin, h⟩ := wide.choir.stock law
        exact ⟨ci, fin, c.light s, h.mono fun _ x => x.bench⟩
      · exact pass.mono fun j hj => by
          intro z hz
          exact hj.quotes hz
    exact leg.via

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.WideFilm
