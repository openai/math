module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Harbor.Slip

/-!
# Short-test decoupling

Open the atlas on the coarse trial in the double input. To do so:

* Adjust the coarse message onto the intermediate grid. This costs
a thermal drift and shifts ℓ independently of n.
* Trim n to its inner part, splitting off hot blocks.
* Slide the contribution of inner n into the offset, using `slip`.

We give the resulting canvas for evaluating entropy tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice

open EN

open Canvas Budget

variable {ι B : Type} [Fintype ι] {d : Budget} {F C : Lab finiteKit}

variable [AddCommGroup B]
  {H : Geo finiteKit} {D : ALab finiteKit} {w T : ℝ}
  {s : Job ι B d F C}

namespace Harbor
open FinLaw
variable {p : Pair s} {g : Game s H D w T} (h : Harbor g p)

def off (c : C) : V ι := h.atlas.r (h.atlas.offsets.locate (p.cx c).1)

lemma off_mem c : h.off c ∈ net (p.cb.mesh s.c.σ) := h.atlas.offsets.mem _

def address (c : C) := p.cb.loc (Pair.c_pos s) (h.off c)

/-- Message on intermediate trial. -/
def m : Msg ι B C :=
  { s.c with m := fun c => (h.L.symm ((p.cx c).1 - h.off c), (p.cx c).2) }

def big := h.m.push h.L (.refl B)

lemma big_add c : h.big.m c + (h.off c, 0) = p.cm.m c := by
  change (h.L (h.L.symm _), (p.cx c).2) + _ = p.cx c
  simp

lemma source : h.mid.Base h.m h.j := by
  refine ⟨⟨h.models.covers le_rfl h.ground, ?_, ?_⟩, h.models⟩
  · intro u e
    cases s.setup.coarse_none.symm.trans e
  · intro c
    have v := mem_grid_iff.mp (h.fit.c_valid.mem c)
    exact mem_grid_iff.mpr (mem_warp.mp (h.atlas.offsets.spec v).symm.mem)

lemma destination : p.cs.Base h.big (h.j.push h.L (.refl B)) := by
  rw [h.eq]
  refine ⟨⟨h.fit.c_valid.covers, h.fit.c_valid.supports, ?_⟩, ?_⟩
  · intro c
    rw [eq_sub_iff_add_eq.mpr (h.big_add c)]
    exact AddSubgroup.sub_mem _ (h.fit.c_valid.mem c) (mem_grid_iff.mpr (h.off_mem c))
  · change p.a.Models _ (grid (p.cb.mesh s.c.σ) B)
    rw [p.cm_mesh]
    exact h.fit.models

def input := p.cs.input h.big (h.j.push h.L (.refl B)) T g.x

private lemma msgval (c : C) :
    p.cs.msgVal h.big c + p.cs.nodeVal s.c.σ (h.address c) = p.cs.msgVal p.cm c := by
  have add := h.destination.covers.add
    _ (h.destination.mem c) (h.off c, 0) (mem_grid_iff.mpr (h.off_mem c))
  have e : p.cs.nodeVal s.c.σ (h.address c) = p.a.q (h.off c, 0) :=
    h.fit.c_valid.node_eq h.fit.c_full (h.off_mem c)
      (p.cb.loc_spec (Pair.c_pos s) (h.off_mem c))
  rw [h.big_add] at add
  rw [e]
  exact add.symm

def dockFee (d : Budget) := 128 * (d.L + 1) * (8 * d.δ) ^ (1 / 3 : ℝ)

private lemma square (a : p.A) (l : p.L) (c : C) :
    a + p.cs.msgVal h.big c + p.cs.nodeVal h.big.σ (l + h.address c) =
      a + p.cs.msgVal p.cm c + p.cs.nodeVal p.cm.σ l := by
  have add := h.destination.toValid.node_add h.fit.c_full l (h.address c)
  rw [add, ← h.msgval]
  change _+ (p.cs.nodeVal s.c.σ l + p.cs.nodeVal s.c.σ _) =
    _ + p.cs.nodeVal s.c.σ _
  abel

omit [AddCommGroup B] in
private lemma thermal [Split H] :
    p.cs.b.state H p.cm.smooth T = p.cb.thermal H T ⊗ₑ 0 := by
  rw [show p.cm.smooth = none from s.setup.coarse_none, ← Box.W_zero, Box.W_none]

variable [ReadingComparisonResults]

private lemma dock {I : Type} (a : I → p.A) (l : I → p.L) (c : I → C) :
    Close (dockFee d * T * √w)
      (tile (fun i => ((a i, l i), c i)) (p.xc g))
      (tile (fun i => ((a i, l i + h.address (c i)), c i)) h.input) := by
  let := g.good.split
  rw [Pair.xc, h.fit.c_valid.tile_input, input, h.destination.toValid.tile_input,
    show h.big.smooth = p.cm.smooth from rfl, thermal, h.eq]
  simp only [h.square]
  apply Close.mul_left
  have dp := d.δ_pos
  refine tile_motion s.setup.dim g.good g.time p.cb (Pair.c_pos s)
    (lowAll_zero H C) h.off h.off_mem (by positivity) ?_ c (fun _ => rfl)
  intro j
  rw [s.setup.coarse]
  refine expect_le _ (fun c _ => ?_)

  have k : ‖scaled s.c.σ (h.off c)‖ ≤ 8 * d.δ := h.atlas.tiny h.gentle h.inside _
  rwa [s.setup.coarse, scaled_const s.σ_pos, div_le_iff₀ s.σ_pos] at k

def route := h.atlas.route h.source h.destination

def recall (a : p.A) := (h.route.symm a).2
def r (i : p.Room) := h.recall (p.cat i)
def a (i : p.Room) := (h.route.symm (p.cat i)).1

def lo (i : p.Room) : p.L :=
  p.bridge (p.ell i) + h.address (p.wRead i)

def xyz (i : p.Room) := (h.row (h.r i)).symm (h.lo i)
def k (i : p.Room) := (h.xyz i).1
def t (i : p.Room) := (h.xyz i).2.1
def z (i : p.Room) := (h.xyz i).2.2

def block (p : Pair s) (i : p.Room) := (p.cut.symm (p.n i)).1
def seed (p : Pair s) (i : p.Room) := (p.cut.symm (p.n i)).2

abbrev New := h.mid.label C
def base := h.mid.input h.m h.j T g.x
def post (i : p.Room) : h.New := ((h.a i, h.k i), p.wRead i)

def baseTile := tile h.post h.base

def seedTile := tile (seed p) (p.lb.thermal H T)

def blockTile := tile (block p) (anchor H p.Bix T)

include h in
private lemma trim :
    Close (cutFee d * T * √w)
      (tile (fun i => ((p.cat i, p.u i), p.wRead i)) (p.xc g) *
       tile p.n (p.fb.thermal H T))
      (tile (fun i => ((p.cat i, p.bridge (p.ell i) + p.bump (seed p i)), p.wRead i)) (p.xc g) *
       (blockTile (H := H) (T := T) (p := p) * seedTile (T := T))) := by
  let := g.good.split
  let := g.good.control
  have ready := h.fit.c_valid.ready (p.mark_valid g) g.active.coarse.caps h.fit.c_full
  have cut (i) : p.cut (block p i, seed p i) = p.n i := p.cut.apply_symm_apply _
  have eq :
      blockTile (T := T) *
      tile (fun i => ((p.cat i, p.bridge (p.ell i) + p.bump (seed p i)), p.wRead i)) (p.xc g) =
      blockTile (T := T) *tile (fun i => ((p.cat i, p.u i), p.wRead i)) (p.xc g) := by
    refine ready.noise.tile_shift _ ⟨p.hop, trivial⟩ (fun i => Prod.ext (Prod.ext rfl ?_) rfl)
    have d := p.add_cut (p.ell i) (block p i) (seed p i)
    rw [cut] at d
    exact d

  rw [mul_left_comm _ (blockTile ..), ← mul_assoc, eq, mul_assoc (blockTile ..),
      mul_left_comm (blockTile ..)]
  apply Close.mul_left
  have a := p.cut_fine g.good g.time (block p) (seed p)
  rw [funext cut] at a
  exact a

def z' (i : p.Room) := h.slip (seed p i) (h.z i)

def cargo :=
    h.baseTile *
      tile h.r (0 : State H h.Z) *
      (tile h.t (anchor H _ T) * tile h.z' (anchor H _ T))

def atlasFee (d : Budget) := 640 * (d.L + 1) * d.δ ^ (1 / 3 : ℝ)

private lemma freight :
    Close (atlasFee d * T * √w)
      (tile (fun i =>
        ((p.cat i, h.row (h.r i) (h.k i, h.t i, h.z' i)), p.wRead i)) h.input)
      h.cargo := by
  have a := h.atlas.transfer h.source h.destination h.fit.c_full h.valid
    g.active.coarse.caps h.a p.wRead h.k h.t h.r h.z' g.good h.gentle h.inside
  have rt (i) : h.atlas.route h.source h.destination (h.a i, h.r i) = p.cat i :=
    h.route.apply_symm_apply _
  simp_rw [rt] at a
  refine a.mono ?_
  have := d.δ_pos
  have := g.time
  unfold atlasFee dimCost
  gcongr
  exact s.setup.dim

def dispatchFee (d : Budget) := dockFee d + slipFee d + atlasFee d

private lemma dispatch :
    Close (dispatchFee d * T * √w)
      (tile (fun i => ((p.cat i, p.bridge (p.ell i) + p.bump (seed p i)), p.wRead i))
        (p.xc g) * seedTile (T := T))
      (h.cargo * seedTile (T := T)) := by
  let := g.good.split
  let := g.good.control
  have ready := h.destination.toValid.ready (h.valid.push ..)
    g.active.coarse.caps h.fit.c_full

  have slide := h.slide h.recall h.input ready p.cat p.wRead h.k h.t h.z (seed p)
  have e (i) : h.row (h.recall (p.cat i)) (h.k i, h.t i, h.z i) + p.bump (seed p i) =
      p.bridge (p.ell i) + p.bump (seed p i) + h.address (p.wRead i) := by
    rw [show h.row (h.recall (p.cat i)) (h.k i, h.t i, h.z i) = h.lo i from
      (h.row (h.r i)).apply_symm_apply _]
    exact add_right_comm ..
  simp_rw [e] at slide
  rw [dispatchFee]
  simp only [add_mul]
  exact (((h.dock p.cat (fun i => p.bridge (p.ell i) + p.bump (seed p i)) p.wRead).mul_right
    (seedTile (T := T))).trans slide).trans (h.freight.mul_right _)

def shipmentFee (d : Budget) := cutFee d + dispatchFee d
omit [ReadingComparisonResults] in
lemma tiny_ship : Tiny shipmentFee :=
  have ded := (Tame.const 128).mul (tame_L.add (Tame.const 1))
  have add := (Tame.const 640).mul (tame_L.add (Tame.const 1))
  tiny_cutFee.add (((((tiny_δ.const_mul 8).rpow (1 / 3)).mul_left ded).add tiny_slip).add
    ((tiny_δ.rpow (1 / 3)).mul_left add))

lemma shipment :
    Close (shipmentFee d * T * √w)
      (tile id (p.X g))
      ((h.cargo * seedTile (T := T)) * blockTile (T := T) * tile p.pad (0 : State H s.P)) := by
  rw [p.tile_X, ← mul_assoc, shipmentFee, add_mul, add_mul]
  apply Close.mul_right
  refine h.trim.trans ?_
  rw [mul_comm (blockTile ..) (seedTile ..), ← mul_assoc _ (seedTile ..)]
  exact h.dispatch.mul_right _

end Harbor
end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice
