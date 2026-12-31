module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Takes

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall
open AG Filter Lab Setting Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]

namespace WT
open Lamp Mint

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {ρ : Type} [Finite ρ]
    {a b : ℕ} {d : Dial S σ} {d' : Dial T τ}
    {i : R.I}
    {E : B.Edition ρ}
    {f : Chord (A.usingLabels B.D) σ B ρ} {g : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)}

namespace Season
variable [CarryAPI R.toGround] [ReelLegible R]
    {s : Season A B d d' i E f g a b}

variable {j : ℕ} {e : (S.profile i).Aux → ℕ} {e' : (T.profile i).Aux → ℕ}
    {x : Input S i a} {x' : Input T i b}
    {u : Plan (A.usingLabels B.D) d i j e x} {v : Plan B d' i j e' x'}

variable {I : Interval}
    (gc : E.chart.Scaffold) (cmp : s.Compares I e e' x x')
    (p : s.left.Pass u) (q : s.right.Pass v)


include gc

/-- Left offer bound in a session, using the same price aperture/etc as in the chamber
(besides whatever aperture may be obtained natively for the lifted offer).
Thus a rate constant for all menus/weights in this session. -/
theorem credit [R.Valid] (port : B.D.Portrait) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {y t r}, u.offer.q.dir.Cheap u.offer.script t r
      (u.offer.q.dir.old.vec y) →
      Offer.Credit (rx f.width y) t r K (p.place.offer.fare E.chart) := by
  obtain ⟨K,k,h⟩ := (s.coherent.offer p.place).credit gc (s.coherent.fine port _)
  exact ⟨K,k,fun c => h (p.lift.carries c)⟩

include cmp

set_option backward.isDefEq.respectTransparency.types false in
/-- Session comparison. The plates of earlier L and R charges,
loaded on any sufficiently refined joint model via the single
chosen passage each (even at different cells), compare term by term.
Uses `Carry.serve`, i.e. exactly the menu of lifted offers;
all activations work. -/
theorem acts {P : B.D.Batch} {K} (h : s.Listens u v P K) :
    ∀ᶠ Z : B.Rig in atTop, ∀ z : E.chart.shelf.Active Z,
      Nonempty (p.place.offer.House P K 0 E.chart z) ∧
      Nonempty (q.place.offer.House P K 0 E.chart z) ∧
      ∀ (l : p.place.offer.House P K 0 E.chart z) (r : q.place.offer.House P K 0 E.chart z),
      ∀ i,
        I.hears _
          (p.lift.serve h.rowsLeft l i).load
          (q.lift.serve h.rowsRight r i).load := by
  filter_upwards [s.coherent.performance gc p.place q.place (cmp j) (h.menu _)] with Z e
  intro z
  obtain ⟨hl,hr,k⟩ := e z
  refine ⟨hl,hr,fun l r i => ?_⟩
  rw [Offer.Carry.serves, Offer.Carry.serves]
  exact k l r i


variable [R.Valid] [PlateauAPI R]
    (good : (charged R).Good B) (gb : (B.alcove d').Scaffold)
    (r : B.WTReady) (hd : d'.Valid)
    (w : (B.chamber d').Into E g)

include gb good

omit cmp in
lemma enlarged (z) :
    w.enlarge r.body hd (v.offer.fare (B.alcove d') z) = q.place.offer.fare E.chart z :=
  let H := good.room d' hd i j e'
  w.enlarges r.body hd q.lift (s.right.fine v) gb gc (H.valid _ _ v.paid)
    (s.coherent.offer _) (H.fine v.paid) (s.coherent.fine r.portrait _) z

open Space

variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [ChowPointAPI R.k] [ProperCancel (Space R.k)]

include q

/-- Session loss against full chamber charge of the transported cycle.
In particular, in the same joint gauge, every such comparison respects
all relations of the transported-marked-cycle charge modulo global verticals. -/
theorem transfer (z) :
    p.place.offer.fare E.chart z - I.ratio • w.enlarge r.body hd
      (tally d' ((charged R).sign B d' i j e')
        (MarkCH.inject B.D.stepRep x' z)) ∈ (Tour.id E.chart).loss I := by
  rw [(good.room d' hd i j e').tallies gb x' v.paid, enlarged gc q good gb r hd]
  exact s.coherent.fare_loss gc r.portrait _ _ (cmp j) z

end Season
end WT
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
