module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye.Strike
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Gangway

/-!
# Width transfer at Bullseye births
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Wall DG Lab Teller _root_.CategoryTheory

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}

namespace Teller.Berth

variable {A : Scene (orthant σ)}

/-- On, passbook valid, sold at par. -/
structure Loaded (b : Berth M D P) (i : A.seed.Map b.B.seeds) (c : Seal.Mode) (n : ℕ) :
    Prop extends b.On n where
  pass : (b.passbook A i).Valid c n
  one : A.SoldAt c (b.passbook A i).till.home P.dir.old (b.passbook A i).seed 1

abbrev issued (b : Berth M D P) (i : A.seed.Map b.B.seeds) (c : Seal.Mode) :=
  (b.passbook A i).issue c

end Teller.Berth

namespace PIT.Bullseye

variable [Serre.Available.{0}] {x : Bullseye M D P.ι}

abbrev Copy.dock (m : x.Copy) (j : P.E →+ D) : Berth M D P :=
  ⟨m.bill,j⟩

/-- Width-exact transfer. Here A,B are the "bare" scenes, potentially on
a common graph so that `i` can be taken to be identity. `j` is the berth
bill (same both widths); `t` is the wiring into the berth seed graph. -/
def TopUp (m n : x.Copy) (j : P.E →+ D) (r : ℝ) : Prop :=
  ∀ {A B : Scene (orthant σ)} {i : A.seed.Map B.seed}
    {t : B.seed.Map (x.grove.seeds x.head.eff)} {a b c d θ s},
  A.Ready → B.Ready → (m.dock j).Loaded (i.comp t) c a → (n.dock j).Loaded t d b →
  (A.bedplate c).Widening ((B.bedplate d).pre i) r θ → P.dir.Eligible s →
  θ.collect r ((n.dock j).issued t d s) = (m.dock j).issued (i.comp t) c s

class TopUpAPI : Prop where
  upgrade [Serre.Available.{0}] {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {x : Bullseye M D P.ι} {m n : x.Copy} {j : P.E →+ D} {r : ℝ} :
    (∀ c, ((m.bill.scene P.footing.cone).bedplate c).Widens
        ((n.bill.scene P.footing.cone).bedplate c) r) →
    TopUp m n j r

lemma top_up [StrikeAPI] [TopUpAPI] {m n : x.Copy} {j : P.E →+ D} {r : ℝ} {a b}
    (p : Print m P.footing.cone a) (q : Print n P.footing.cone b)
    (hr : 0 < r) (ex : Expands m n r) (s : Sight m n P.footing.cone) :
    TopUp m n j r :=
  TopUpAPI.upgrade (StrikeAPI.widen p q hr ex s)

end PIT.Bullseye

end OAI.NumberTheory.Langlands.LatticeModifications
