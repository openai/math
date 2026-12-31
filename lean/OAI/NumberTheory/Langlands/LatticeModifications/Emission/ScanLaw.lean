module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EchoLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Window
public import OAI.NumberTheory.Langlands.UFrame.Reindex.Spreads
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.SplitAPI

/-!
# Sampler laws of depots
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac


/-- Positive scale limit (actual value not prescribed). -/
def PosRate {I : Type} (U : UFrame I) (r : I → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ Tendsto r U.f (𝓝 a)

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable (D : Depot K)
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}

variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}

structure Years.Choir (x : Years K S) (π : (W.bind Z).Reindex U)
    (p : x.Buttons) (s : ℕ → ℕ) (F : Face) (m : S.Records) : Prop where
  ci : W.CI
  bij : Function.Bijective π
  full : x.Grown U p s F m
  rows : ∀ᶠ i in W.f,
    (x.pull (π.piece i)).Grown (Z i) (p.pull (π.piece i)) s F (m.pull (π.piece i))

namespace Depot

/-- Rules for samples into a family of rows. -/
structure ScanRules (x : Years K S) (π : (W.bind Z).Reindex U)
    (p : x.Buttons) (s : ℕ → ℕ) : Prop where
  passport {F m} : x.Choir π p s F m →
    (D.Venue U x F m).Passport (D.crowd x π F m).book (.id _) 1 (D.scan x π F m)
  incl {F m n a} {r : L → ℝ} :
    W.CI → Function.Bijective π → PosRate W r →
    x.Incl U p s F m n a →
    (∀ᶠ i in W.f, (x.pull (π.piece i)).Incl (Z i) (p.pull (π.piece i)) s F
      (m.pull (π.piece i)) (n.pull (π.piece i)) (r i)) →
    CommSq (D.incl U x F m n) (D.scan x π F m) (D.scan x π F n)
      ((D.crowd x π F m).bup.send (D.crowd x π F n).bup id
        (fun i => D.incl (Z i) (x.pull (π.piece i)) F
          (m.pull (π.piece i)) (n.pull (π.piece i))))
  enter {F G m} :
    W.CI → Function.Bijective π → Lab.Window W ((D.crowd x π G m).A) (orth F) (F.route G) →
    D.Gate U x p s F G m →
    (∀ᶠ i in W.f, D.Gate (Z i) (x.pull (π.piece i)) (p.pull (π.piece i)) s F G
      (m.pull (π.piece i))) →
    CommSq (D.enter U x F G m) (D.scan x π F m) (D.scan x π G m)
      ((D.crowd x π F m).bup.send (D.crowd x π G m).bup id
        (fun i => D.enter (Z i) (x.pull (π.piece i)) F G (m.pull (π.piece i))))
  spread {F m} {L' : Type} {W' : UFrame L'} {H' : L' → Type} {Z' : ∀ i, UFrame (H' i)}
    {r : W'.Reindex W} {f : ∀ i, (Z' i).Reindex (Z (r i))} :
    let e := π.comp (r.spreads f)
    x.Choir π p s F m →
    (x.pull e).Choir (W := W') (Z := Z') (.id _) (p.pull e) s F (m.pull e) →
    D.scan x π F m ≫
      (D.crowd x π F m).bup.send (D.crowd x e F m).bup r
        (fun i => D.echo (x.pull (π.piece (r i))) (f i) F (m.pull (π.piece (r i)))) =
          D.echo x e F m ≫ D.scan (W := W') (Z := Z') (x.pull e) (.id _) F (m.pull e)

structure HearRules (U : UFrame I) (x : Years K S) (p : x.Buttons) (s : ℕ → ℕ) : Prop where
  air {J : Type} {V : UFrame J} {T : Theme J} {y : Years K T} {q : y.Buttons}
    {b : U.Branch V} {k : Shift x b y}
    {L : Type} {W : UFrame L} {H H' : L → Type}
    {Z : ∀ i, UFrame (H i)} {Z' : ∀ i, UFrame (H' i)}
    {π : (W.bind Z).Reindex U} {π' : (W.bind Z').Reindex V}
    {c : ∀ i, (Z i).Branch (Z' i)}
    {l : ∀ i, Shift (x.pull (π.piece i)) (c i) (y.pull (π'.piece i))}
    {F m n a} {r : L → ℝ} :
    W.CI → Function.Bijective π → Function.Bijective π' → PosRate W r →
    k.Air p q s F m n a →
    (∀ᶠ i in W.f, k.Feeds (π.piece i) (π'.piece i) (l i)) →
    (∀ᶠ i in W.f, (l i).Air (p.pull (π.piece i)) (q.pull (π'.piece i)) s
      F (m.pull (π.piece i)) (n.pull (π'.piece i)) (r i)) →
    CommSq (D.emit k F m n) (D.scan x π F m) (D.scan y π' F n)
      ((D.crowd x π F m).bup.send (D.crowd y π' F n).bup id
        (fun i => D.emit (l i) F (m.pull (π.piece i)) (n.pull (π'.piece i))))
  nested {J : Type} {V : UFrame J} {J' : J → Type} {V' : ∀ j, UFrame (J' j)}
    {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {π : (V.bind V').Reindex U} {r : (W.bind Z).Reindex V} {F m} :
    let σ := π.comp (r.spreadsSample V')
    let stack : Lab.Stack W Z V (orth F) := ⟨r,(D.crowd x π F m).A⟩
    x.Choir π p s F m → x.Choir σ p s F m → (∀ᶠ i in W.f, (Z i).CI) →
    CommSq (D.scan x σ F m) (D.scan x π F m)
      ((D.crowd x σ F m).bup.send stack.N id
        (fun i => D.scan (W := Z i) (Z := fun j => V' (r ⟨i,j⟩))
          (x.pull (σ.piece i)) (.id _) F (m.pull (σ.piece i))))
      stack.split

structure ScanLaw : Prop where
  scanRules {I L : Type} {U : UFrame I} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {S : Theme I} {x : Years K S} {π : (W.bind Z).Reindex U} {p s} :
    D.ScanRules x π p s
  hear {I : Type} {U : UFrame I} {S : Theme I} {x : Years K S} {p s} :
    D.HearRules U x p s

structure Law : Prop extends D.BasicLaw, D.EchoLaw, D.ScanLaw

end Depot
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
