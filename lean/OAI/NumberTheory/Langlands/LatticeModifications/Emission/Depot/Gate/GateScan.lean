module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Slab
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Flock

/-!
Entry slab through a sample with a window. cf. Flock.enter_square.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Emission
open Supply Travel _root_.CategoryTheory Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {β : TempoBand U} {γ : TempoBand V}
  {A : S.Patch} {B : T.Patch} {c g F : Face} {i j : S.Pad U}

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {D : Depot K}
  {x : Years K S} {y : Years K T}
  {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}

namespace Depot
open Lab

variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
  {π : (W.bind Z).Reindex U}

lemma Gate.scan [Price.InitialAPI] {m} (h : D.Gate U x p s c g m)
    (l : D.Law) (ci : W.CI) (bij : Function.Bijective π)
    (win : Window W (D.crowd x π g m).A (orth c) (c.route g))
    (r : ∀ᶠ i in W.f, D.Gate (Z i) (x.pull (π.piece i)) (p.pull (π.piece i)) s
      c g (m.pull (π.piece i))) :
    Slab W (D.crowd x π c m).A (D.crowd x π g m).A (D.enter U x c g m)
      (D.scan x π c m) (D.scan x π g m)
      (fun i => D.enter (Z i) (x.pull (π.piece i)) c g (m.pull (π.piece i))) := by
  have u := crowd_stock l.toBasicLaw ci (r.mono fun _ t => t.src)
  have v := crowd_stock l.toBasicLaw ci (r.mono fun _ t => t.tgt)
  exact ⟨win.cheap u v tendsto_const_nhds (r.mono fun _ t => l.base.enter t),
    (l.scanRules.enter ci bij win h r).w⟩

end Depot
end Emission
end OAI.NumberTheory.Langlands.LatticeModifications
