module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ScanLaw
public import OAI.NumberTheory.Langlands.PiCat

/-!
# Freedom of ambient wires
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Supply Lab

variable {K : Ac.{0}} [Tensor K]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {n : T.Records} {r : ℝ}

variable {L : Type} {W : UFrame L} {H H' : L → Type}
variable {Z : ∀ i, UFrame (H i)} {Z' : ∀ i, UFrame (H' i)}
variable {π : (W.bind Z).Reindex U} {π' : (W.bind Z').Reindex V}

variable {K' : Ac.{0}} [Tensor K']

@[instance_reducible]
def Years.rewire (x : Years K S) (w : ∀ i, TFun K' (x i).bench.N) : Years K' S :=
  fun i => { (x i) with wires := w i }

namespace Years

variable (w : ∀ i, TFun K' (x i).bench.N)

theorem Equipped.rewire (e : x.Equipped U p) : (x.rewire w).Equipped U p where
  scenery := e.scenery
  lamp := e.lamp
  roomy := e.roomy
  stocks :=
    e.stocks.mono fun _ g => ⟨g.stock,g.rank,g.covers,g.replicate⟩

theorem Age.rewire {d} (e : x.Age U p s d F m) : (x.rewire w).Age U p s d F m where
  toEquipped := e.toEquipped.rewire w
  nonempty := e.nonempty
  decks := e.decks
  sound := e.sound
  bright := e.bright
  sun := e.sun

theorem Grown.rewire (e : x.Grown U p s F m) : (x.rewire w).Grown U p s F m :=
  let ⟨_,a⟩ := e
  ⟨_,a.rewire w⟩

theorem Choir.rewire (e : x.Choir π p s F m) : (x.rewire w).Choir π p s F m :=
  ⟨e.ci,e.bij,e.full.rewire w,e.rows.mono fun i g => g.rewire (fun j => w (π ⟨i,j⟩))⟩

variable (x)

abbrev piK := Ac.pi fun i => (x i).bench.N

abbrev wiresPi : ∀ i, TFun x.piK (x i).bench.N := Ac.evalT _

theorem rewire_wide (i) : (x.rewire x.wiresPi i).Wide := by
  classical
  intro a
  change (x i).bench.N at a
  refine ⟨Ac.piObj (Function.update (fun j => tUnit (x j).bench.N) i a), ?_⟩
  exact congrArg (x i).bench.rank (Function.update_self i a (fun j => tUnit (x j).bench.N))

end Years
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
