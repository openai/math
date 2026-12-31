module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Dawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Scenery.Stamp
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Records.Rate

/-!
# Stamps with global wires

When two stations have matching trays across a branch, we can compare
using a single choice of auxiliary on both stamps. Scaling is tracked by
the given Rate; the wire is chosen for unit normalization on the source
side.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

open PIT

variable {K : Ac.{0}} [Tensor K]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V}
variable {F : Face} {m : S.Records} {n : T.Records} {r : ℝ}

namespace Years
variable (x m F)

/-- Use a wire from K in place of the usual scenery-payment auxiliary. -/
@[instance_reducible]
def wired (a : I → K) : Stamp (x.machine m) where
  mark := m.mark F
  aux i := (x i).wires (a i)

variable {x m F}

lemma wired_scaled {a : I → K} {d : Deck U} (hx : x.scenery.Valid U) (dx : m.decks d F)
    (ha : Tendsto (fun i => (m.scale i).unit (m.mark F i) * (x i).rank (a i)) U.f (𝓝 r)) :
    (x.wired F m a).Scaled (m.station U F) r where
  tends := ha
  allowed := (hx.final dx).1.allowed
  mark := (hx.final dx).1.mark
  spare := (hx.final dx).1.spare
  scale_bound :=
    let ⟨c,lt⟩ := exists_gt r
    ⟨c,ha.eventually (ge_mem_nhds lt)⟩

end Years

namespace Calendar

variable [Serre.Available.{0}] {c : Calendar x b y}

lemma Match.mark (h : c.Match m n) (F : Face) :
    ∀ᶠ j in V.f, n.mark F j = m.mark F (b.base j) :=
  h.tray.mono fun _ e => congrArg (fun t : Tray => t.mark F) e

/-- Simultaneously scaled, with repeated wires. -/
lemma Match.wired (h : c.Match m n) (s : c.Stable)
    (rate : m.Rate b.reindex n F r)
    {d : Deck U} {e : Deck V}
    (hx : x.scenery.Valid U) (dx : m.decks d F)
    (hy : y.scenery.Valid V) (dy : n.decks e F) :
    ∃ a, (x.wired F m a).Scaled (m.station U F) 1 ∧
      (y.wired F n (a ∘ b.base)).Scaled (n.station V F) (1 / r) := by
  let q i := (m.scale i).payment (m.mark F i)
  have need : ∀ᶠ i in U.f, ∃ a : K, (x i).rank a = q i ∧
      ∀ᶠ j in (b.over i).f, (y j).rank a = q i :=
    s.changes.mono fun i v => v.coins _ ((m.scale i).payment_pos _)
  obtain ⟨a,hs⟩ := U.eventually_exists.mp need
  have one : Tendsto (fun i => (m.scale i).unit (m.mark F i) * (x i).rank (a i)) U.f (𝓝 1) := by
    refine (dx.unit_normal m.scale).congr' (hs.mono fun i p => ?_)
    dsimp only
    rw [p.1, mul_comm]
  refine ⟨a, Years.wired_scaled hx dx one, Years.wired_scaled hy dy ?_⟩
  apply ((one.comp b.tendsto).div rate.tendsto rate.pos.ne').congr'
  apply b.eventually_iff.mpr
  filter_upwards [hs,b.eventually_iff.mp (h.mark F)] with i p me
  filter_upwards [p.2,b.back i,me] with j yq e mark
  subst i
  change ((m.scale (b.base j)).unit (m.mark F (b.base j)) *
      (x (b.base j)).rank (a (b.base j))) /
      ((m.scale (b.base j)).unit (m.mark F (b.base j)) /
       (n.scale j).unit (m.mark F (b.base j))) =
    (n.scale j).unit (n.mark F j) * (y j).rank (a (b.base j))
  rw [mark, yq, p.1]
  have nz := ((m.scale (b.base j)).unit_pos (m.mark F (b.base j))).ne'
  rw [div_div_eq_mul_div]
  exact (div_eq_iff nz).mpr (by ring)

lemma Match.packet (h : c.Match m n) (a : I → K) (F : Face) :
    ∀ᶠ i in U.f, ∀ ok, ∃ p : ((c.scope m n).foot i ok).lens.Pkt Grade,
      p.left = (x.wired F m a).batch i ∧
      ∀ᶠ j in (b.over i).f, p.right j = (y.wired F n (a ∘ b.base)).batch j := by
  filter_upwards [b.eventually_iff.mp (h.mark F)] with i hi
  intro ok
  refine ⟨.single (((c.scope m n).foot i ok).atom ⟨deg (m.mark F i).word,a i⟩),rfl,?_⟩
  filter_upwards [hi,b.back i] with j e eq
  subst i
  refine congrArg (fun v : Marker => Pkt.atom (deg v.word) ((y j).wires (a (b.base j)))) e.symm

end Calendar
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
