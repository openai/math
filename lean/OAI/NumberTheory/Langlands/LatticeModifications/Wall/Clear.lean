module

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Dew
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fond
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Varnish
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PorticoShift
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.OnMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Gunner
public import OAI.NumberTheory.Langlands.LatticeModifications.ExchangeAdjust
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.AudibleMap

/-!
# A strengthening of vertex projection

The vertex join readout through target level can be realized on **any**
full old vertices over that (finite) source frame reading. Even on test
rings with parameter zero divisor. Works on actual fog and deployed nominal charts.

And, `across_arrival`: the gate projection for higher models really reads
the paired answer on valuation reductions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {m : ℕ} {F : R.Alg}
  {r : S.Rattle} {A : Ordnance S}
  {M : Model (Layer.plain S m) A.T}

variable [ChartedAPI R.k]

namespace Brume

variable {c : r.Brume A M}

lemma Opened.braced (hc : c.Opened) (room : Ballroom M) (u : c.U F) :
    r.Braced (c.q.app u) := by
  obtain ⟨ct, op⟩ := hc.blows.on room.total.charted
  have ho : IsOpenMap (ptMap (c.site ≫ prod.fst)) := by
    rw [ptMap_comp']
    exact room.stream.comp op
  obtain ⟨B, z, -, -, reg, un⟩ := room.valid.roof_universal ct ho hc.affine
  obtain ⟨f, rfl⟩ := un u
  rw [c.q.naturality]
  exact (hc.spaced z reg).braced.map f

/-- Any full source vertex over the chart reading lifts to through-target partner. -/
def Full (c : r.Brume A M) : Prop :=
  ∀ ⦃F : _⦄ (u : c.U F) ⦃k : ℕ∞⦄, 0 < k → k+1 ≤ m →
    ∀ x : S.atlas ⊤ F, (S.forget le_top).app x = c.x.app u →
      ∃ y : r.dst.atlas ⊤ F,
        r.Joins (c.q.app u) x y ∧
        (r.dst.forget le_top).app y = (c.showAt k).app u

lemma Opened.full (hc : c.Opened) (room : Ballroom M)
    (start : ∀ ⦃F : _⦄ (u : c.U F), ∃ x : S.atlas ⊤ F,
      (S.forget le_top).app x = c.x.app u ∧
      r.Joins (c.q.app u) x (c.y.app u)) :
    c.Full := by
  intro F u k pos le x ex
  obtain ⟨x₀, e, j⟩ := start u
  exact j.adjust (hc.braced room u) pos le le_top (ex.trans e.symm)

end Brume

variable {o : r.Spark A}

lemma Beacon.full_fog (b : Beacon o) (h : 1 ≤ m) : (b.fog h).Full :=
  (b.opened h).full (b.room h) fun _ u =>
    ⟨_, (b.good h).brume_old u, (b.good h).brume_joins u⟩

lemma Beacon.full_stack (b : Beacon o) (h : 1 ≤ m) (ex : r.Exact A.N) :
    (b.air h).stack.Full :=
  ((b.air h).stack_opened (b.room h) (b.reeds h) ex).full (b.room h) fun _ u =>
    ⟨_, (b.air h).stack_full (b.good h) ex u⟩

omit [ChartedAPI R.k] in
/-- Over a chart point with regular parameter and any pair of full
vertex presentations, arrows lift compatibly. Combine with
`Opened.spaced`, `Brume.Full`, `Pitch.lower`, `Pitch.unique`. -/
lemma Joins.pitch_top {q : S.inputs F} {q' : r.dst.inputs F}
    {x x' : S.atlas ⊤ F} {y y' : r.dst.atlas ⊤ F} {a : S.Actor ⊤ F}
    (j : r.Joins q x y) (j' : r.Joins q x' y')
    (sp : r.Spaced q) (eq : r.Matches q q') (h : Haul q x x' a) :
    ∃ b, r.Rivets a b ∧ Haul q' y y' b ∧ Pitch (k := ⊤) r q' a y y' b := by
  obtain ⟨b, hb, rb, e⟩ := exists_rivets h.fits eq sp (l := ⊤) le_top j j' h.act
  rw [Actor.lower_refl] at rb
  rw [forget_refl, forget_refl] at e
  exact ⟨b, rb, ⟨hb, e⟩, b, rb, ⟨hb, e⟩, Actor.lower_refl _⟩

end Shape.Rattle

/-! Also package stairs explicitly. -/

namespace Model

variable {R : Roster} {S : Shape R} {T : Trait S} {m n : ℕ}
  (M : Model (Layer.plain S 1) T) (h : 1 ≤ n) (l : n ≤ m)

def stairMap : (M.spool (h.trans l)).Map (M.spool h) :=
  Map.ofEquivariant _ (M.stair h l) (M.stair_action h l) (M.stair_square h l).w

end Model

namespace Shape.Rattle.Beacon

open Langlands

variable {R : Roster} [ChartedAPI R.k] {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {o : r.Spark A} (b : Beacon o)
  {B : Ordnance r.dst} (ab : r.Match A B) {m n : ℕ}
  (pos : 1 ≤ n) (ok : n + 3 ≤ m)
  {F : FieldOver R.toGround} {C : Scene S F} {D : Scene r.dst F}
  {t : unitBall F.K} (h : A.Active C t) (ag : r.Agrees C D)
  {x : C.Framed}

include h ag

/-- On a higher model as in Trundle (use `square_sp_shiftPB`),
any arriving pair-representative on the left has the actual paired
answer on the incidence model: through that port, upon reduction. -/
lemma across_arrival {O : Layer S} {M : Model O A.T}
    {V : Space R.k} {v : V ⟶ M.space} {g : Setting R} {d : g.Stone}
    {i : Reading g O} {z} (hx : M.Arrived i t x.pilot d z) :
    let p := b.roll ab pos ok
    ∀ σ : Portico.Shift M v p.spool p.src,
      IsPullback (M.gate v) σ.sp σ.map.special.map p.gate →
      ∃ (y : D.Framed) (u : M.port v R.home), r.BridgePlay h x y ∧
        (M.gate v).app u = hx.root.pt ∧
        p.label.app (σ.sp.app u) = (S.forget le_top).app x.pilot.badge.data ∧
        p.label'.app (σ.sp.app u) = (r.dst.forget le_top).app y.pilot.badge.data := by
  intro p σ sq
  let c := b.air p.one_le
  have vis : p.spool.RattleVisit t x.pilot _ := hx.rattleVisit.post _ σ.unit
  obtain ⟨y, w, play, site, label⟩ :=
    (b.good p.one_le).bed_play b.sound.valid pos (by omega) h ag x vis
  have e :
      c.brume.site.app (c.brume.U.map F.red w) =
        (p.spool.spIncl.app (σ.map.special.map.app hx.root.pt), S.inputs.map F.red h.drift) := by
    erw [c.brume.site.naturality]
    rw [show c.brume.site.app w = _ from site]
    refine Prod.ext ?_ rfl
    exact (σ.map.map.naturality F.red z).symm.trans
      (congrArg (fun f => Hom.app f hx.root.pt) σ.map.comm.symm)
  obtain ⟨⟨w', k⟩, dew, eq⟩ := c.dew_square.exists_app _
    (σ.map.special.map.app hx.root.pt, S.inputs.map F.red h.drift) e
  obtain ⟨u, hu, e'⟩ := sq.exists_app hx.root.pt w' (congrArg Prod.fst eq.symm)
  refine ⟨y, u, play, hu, ?_⟩
  obtain ⟨l, rgt⟩ := b.dew_labels ab pos ok w' k
  erw [e', ← l, ← rgt, dew,
    c.brume.x.naturality, (c.brume.showAt n).naturality,
    ← x.pilot.red, ← y.pilot.red, (S.forget _).naturality, (r.dst.forget _).naturality]
  have eqx : c.brume.x.app w = (S.forget le_top).app x.pilot.data := by
    change (p.spool.map.app (c.site.app w).1).2 = _
    rw [site]
    exact vis.data
  exact ⟨congrArg _ eqx, congrArg _ label⟩

end Shape.Rattle.Beacon

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
