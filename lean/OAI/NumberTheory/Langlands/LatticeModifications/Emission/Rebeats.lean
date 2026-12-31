module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Feeds
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Rerun

/-!
# Sales at repeated seed arrows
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
variable {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'}

namespace Years

/-- A source seed edge (in the core) replayed on a row.
The years are carried by either an echo or a sample. -/
abbrev LocalArrow (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) :=
  (x.lot U F m).Arrow

variable {a d : Grain (fun _ : I => K)}

def replay (w : x.LocalArrow U F m a d)
    (f : I' → I) (u v : Col → ℚ)
    (h : ((x.pull f).lot U' F (m.pull f)).hedge.Legal (w.shoot.retake f u v)) :
    (x.pull f).LocalArrow U' F (m.pull f) (a.retake f u) (d.retake f v) :=
  ⟨_,h⟩

@[instance_reducible]
def encoreCore (x : Years K S) (f : U'.Reindex U) (F : Face) (m : S.Records) :
    Graph.Map (x.lot U F m).core.graph ((x.pull f).lot U' F (m.pull f)).core.graph where
  obj a := ⟨rep f a.val,(x.reprise f F m).grown a.property⟩
  map {a d} w := replay w f a.val.width d.val.width ((x.reprise f F m).legal w.legal _ _)

end Years

namespace Shift.Feeds

variable {b' : U'.Branch V'}
variable {a d : Grain (fun _ : I => K)}

theorem reissue {f : I' → I} {g : J' → J} {l : Shift (x.pull f) b' (y.pull g)}
    (h : k.Feeds f g l) {w : x.LocalArrow U F m a d}
    (r : (k.projector F m n).Sale w)
    (z : ∀ᶠ i in U'.f, r.Set (f i))
    (u v : Col → ℚ) (hw hd hn) :
    ∃ t : (l.projector F (m.pull f) (n.pull g)).Sale (Years.replay w f u v hw),
      HEq (Years.replay (U' := V') r.den g u u hd) t.den ∧
      HEq (Years.replay (U' := V') r.num g u v hn) t.num := by
  refine Projector.rerun (P := l.projector F (m.pull f) (n.pull g))
    (π := f) (σ := b.base ∘ g)
    (a := a.retake id u) (d := d.retake id v) (funext h.bridges.base)
    _ (fun j => r.peg (g j)) hd _ (fun i j => r.down i (g j)) (fun i j => r.up i (g j)) ?_ ?_ ?_
  · intro j; exact b.slice_base _ _ (g j)
  · intro j; exact b.slice_base _ _ (g j)
  · filter_upwards [z,h.feeds] with i hi hh ok
    obtain ⟨good,sail⟩ := hi
    exact hh.foot _ _ good ok _ _ _ _ _ sail

theorem relay {f : U'.Reindex U} {g : V'.Reindex V} {l : Shift (x.pull f) b' (y.pull g)}
    (h : k.Feeds f g l)
    (good : (k.projector F m n).scope.Whole)
    (ad : (k.projector F m n).Admits)
    (ad' : (l.projector F (m.pull f) (n.pull g)).Admits) :
    Projector.Relay ad ad' (x.encoreCore f F m) (y.encoreCore g F n) where
  obj i := Subtype.ext (congrArg (fun m => rep m i.val)
    (show b.base ∘ g = f ∘ b'.base from funext h.bridges.base))
  arrow i j w := by
    obtain ⟨s⟩ := ad.sale i j w
    exact ⟨s,h.reissue s (f.tendsto.eventually (s.freq good)) i.val.width j.val.width _ _ _⟩

end Shift.Feeds
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
