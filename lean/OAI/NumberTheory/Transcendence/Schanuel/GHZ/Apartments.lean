module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Metric
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Contraction
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Wall
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Rates

/-!
# Surveying template apartments

We prove the assembly node MetricLaw (metric and centered consequences
of cold straightness, and preservation by warming with the axial
and control hypotheses).

See Tent for the geometry.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartment

open Figure Circuit Presentation
open scoped unitInterval

variable {ι : Type} {s : Season ι} [Sound] [Frames]

def wallMap (m : Model s) {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i)) :
    Tent (Space m.W (m.post X)) (Space m.W (m.post (X ◇ X))) where
  rate := X.rate
  single p := (signed hX c p.1 p.2).pt m
  pair p := (west hX c p.1.1 p.2.1 p.1.2 p.2.2).pt m
  roof p := (chart hX c p.1.1 p.2.1 p.1.2 p.2.2).pt m

structure ColdMetric (m : Model s) : Prop extends Tie m where
  cold {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i)) :
    (wallMap m hX c).Cold

structure FullMetric (m : Model s) : Prop extends Tie m where
  full {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i)) :
    (wallMap m hX c).Full

variable {X : ThermalReg s.thermalScale} {m : Model s}

lemma FullMetric.coldMetric (s : FullMetric m) : ColdMetric m :=
  ⟨s.toTie, fun h c => (s.full h c).cold⟩

def Edges (m : Model s) : Prop :=
  ∀ ⦃X : ThermalReg s.thermalScale⦄ (hX : X.Warm) (c : ∀ i, Config (X i)) (a b : ℝ),
    dist ((signed hX c a a).pt m) ((signed hX c b b).pt m) ^ 2 = X.rate * (a-b)^2

lemma coldMetric (l : GHZ.Straight m) (e : Edges m) : ColdMetric m where
  toTie := l.toTie
  cold hX c := {
    single := fun x y p => (l.chord_signed hX c x.1 x.2 y.1 y.2 p).symm
    roof := fun x y hx hy _ _ p =>
      (l.chord_chart hX c hx hy x.1.2 x.2.2 y.1.2 y.2.2 p).symm
    wire := e hX c }

lemma ColdMetric.edges (f : ColdMetric m) : Edges m :=
  fun _ hX c => (f.cold hX c).wire

lemma edges_surface (g : Surface m) : Edges m := by
  intro X hX c a b
  rw [g.dist_signed_sq]
  ring

variable [HasCellAction] [Basic m]

lemma edges_wire (w : WireMetric m) : Edges m := by
  intro X hX c a b
  rw [Basic.pt_signed_diag, Basic.pt_signed_diag]
  exact w ..

lemma wallMap_base (k : Tie m) (hX : X.Warm) (c : ∀ i, Config (X i)) :
    (wallMap m hX c).Base where
  reversal a b p q := by
    have h := Basic.dist_wing (m := m) (signed hX c a b) (signed hX c p q) c
    rwa [Basic.pt_wing_signed, Basic.pt_wing_signed] at h
  left _ _ _ := Basic.dist_prod_right ..
  right _ _ _ := Basic.dist_prod_left ..
  west x _ sx := by
    simp only [wallMap]
    rw [chart, ite_eq_left sx]
  east x y hx hy sx sy := by
    simp only [wallMap]
    rw [k.chart_east hX c hx sx, k.chart_east hX c hy sy]
    exact Basic.dist_relabel _ _ _

/-! ## Core membership -/

lemma Edges.core_wire (e : Edges m) (hX : X.Warm) (c : ∀ i, Config (X i))
    (a : ℝ) : Core m (signed hX c a a) := by
  let p (b : ℝ) := signed hX c b b
  let o := cellO m.W (m.post X)
  let x : Cell m.W (m.post X) := ⟨_, Basic.small_wire hX a⟩
  have ho : (p 0).pt m = o.point :=
    (Basic.pt_signed_diag hX c _).trans (Basic.pt_wire_zero hX)
  have hx : (p a).pt m = x.point := Basic.pt_signed_diag hX c _
  refine ⟨x, hx, ?_⟩
  change dist (o ⊠ o).point (x ⊠ x).point ^ 2 = 2 * dist o.point x.point ^ 2
  rw [← Basic.pt_cell_prod ho ho, ← Basic.pt_cell_prod hx hx, ← ho, ← hx]
  dsimp only [p]
  rw [e, Basic.pt_prod_signed, Basic.pt_prod_signed, e, (hX.hasRate.pair hX.hasRate).rate]
  ring

lemma ColdMetric.core_double (f : ColdMetric m) (hX : X.Warm) (c : ∀ i, Config (X i))
    (u v : ℝ) : Core m (west hX c u u v v) := by
  refine (f.cold hX c).duplicate (wallMap_base f.toTie hX c) (Passing (m.post (X ◇ X)))
    (fun _ _ hx hy => hx.chord hy _) ?_ ?_ ?_ ?_ u v
  · intro x y h
    let p := signed hX c x.1 x.2
    let q := signed hX c y.1 y.2
    change Core m (p.prod q) at h
    exact (h.relabel _).congr (Basic.pt_swap p q)
  · intro x a d h
    let p := signed hX c x.1 x.2
    let q := signed hX c a d
    change Core m (p.prod q) at h
    exact (h.prod_wing c).congr (Basic.prod_congr rfl (Basic.pt_wing_signed hX c ..))
  · intro a d
    exact (f.edges.core_wire hX c a).prod (f.edges.core_wire hX c d)
  · intro a d h
    simp only [wallMap]
    rw [f.toTie.chart_east hX c h h]
    exact ((f.edges.core_wire hX c a).prod (f.edges.core_wire hX c d)).relabel _

lemma ColdMetric.core (f : ColdMetric m) (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b : ℝ) : Core m (signed hX c a b) := by
  obtain ⟨Y, Z, d, e, hY, hZ, hz, hn⟩ := Width.halves hX c
  have dup := (f.core_double hY d a b).congr (Basic.pt_prod_signed hY hY d d a b)
  have rest : Core m (signed hZ e a b) :=
    .of_origin (Basic.pt_signed_zero hZ hz e a b)
  let dd := fun i => (d i).prod (d i)
  have both := (dup.prod rest).congr (Basic.pt_prod_signed (hY.pair hY) hZ dd e a b)
  obtain ⟨l, hl⟩ := Basic.exists_signed_relabel (m := m)
    ((hY.pair hY).pair hZ) hX (fun i => (dd i).prod (e i)) c (fun i => (hn i).symm)
  exact (both.relabel l).congr (hl a b)

lemma ColdMetric.shine (f : ColdMetric m) : FullMetric m where
  toTie := f.toTie
  full hX c := by
    apply (f.cold hX c).full (wallMap_base f.toTie hX c)
    intro x y
    exact Core.dist_prod_sq (f.core hX c ..) (f.core hX c ..)
      (f.core hX c ..) (f.core hX c ..)

lemma FullMetric.ridge (g : FullMetric m) : Ridge m where
  toTie := g.toTie
  signed_core := g.coldMetric.core
  dist_signed_sq hX c a b a' b' := by
    have h := (g.full hX c).single (a,b) (a',b')
    rwa [mul_add]
  dist_chart_sq {X} hX c a b a' b' hx hy u v u' v' := by
    let x : Four := ((a,u),(b,v))
    let y : Four := ((a',u'),(b',v'))
    refine ((g.full hX c).roof (x := x) (y := y) hx hy).trans ?_
    simp only [Tent.volume_d, Tent.area_d, x, y, wallMap]
    ring
  chord_signed hX c a b a' b' p :=
    ((g.coldMetric.cold hX c).single (a,b) (a',b') p).symm
  chord_chart {X} hX c a b a' b' hx hy u v u' v' p := by
    let x : Four := ((a,u),(b,v))
    let y : Four := ((a',u'),(b',v'))
    have h : Cheap domain (wallMap m hX c).volume (wallMap m hX c).roof :=
      fun _ _ hx hy => le_of_eq ((g.full hX c).roof hx hy)
    exact (h.chord (a := x) (b := y) hx hy ((g.full hX c).roof hx hy)
      p (blend_mem hx hy p)).symm

/-! ## Warm transverse test

Apply the opposite control: preserves W and sends E (= shear of W)
to the swap of W.
-/

def counter {A : Type} (c : Config A) : A × A ≃ A × A :=
  (Equiv.prodComm ..).trans (c.shear.trans (Equiv.prodComm ..))

omit [Sound] [Frames] [HasCellAction] in
lemma counter_shear {A : Type} (c : Config A) :
    c.shear.trans (counter c) = (counter c).trans (Equiv.prodComm ..) := by
  apply Equiv.ext
  rintro ⟨x,y⟩
  change (c.xor (c.xor x y) x, c.xor x y) = (y, c.xor y x)
  rw [c.xor_comm (c.xor x y) x, c.xor_xor, c.xor_comm x y]

lemma transverse (u : Control m) (hX : X.Warm) (c : ∀ i, Config (X i)) :
    dist ((wallMap m hX c).roof Tent.probe) ((wallMap m hX c).roof (turn Tent.probe)) =
      dist ((wallMap m hX c).pair Tent.probe) ((wallMap m hX c).pair (turn Tent.probe)) := by
  simp only [wallMap, turn, Tent.probe]
  rw [chart, ite_eq_left zero_le_one, chart, ite_eq_right zero_lt_one.not_ge]
  let w := west hX c 0 0 0 1
  let g : ∀ i, (X ◇ X) i ≃ (X ◇ X) i := fun i => counter (c i)
  let l : ∀ i, (X ◇ X) i ≃ (X ◇ X) i := fun i => (c i).shear
  let t : ∀ i, (X ◇ X) i ≃ (X ◇ X) i := fun _ => Equiv.prodComm ..
  have hfix : (w.relabel (Y := X ◇ X) g).pt m = w.pt m :=
    u hX c g (fun _ _ => rfl)
  have hg : (fun i => (l i).trans (g i)) = (fun i => (g i).trans (t i)) :=
    funext fun i => counter_shear (c i)
  change dist (w.pt m) ((w.relabel (Y := X ◇ X) l).pt m) = _
  rw [← Basic.dist_relabel (Y := X ◇ X) w _ g, hfix,
    Basic.pt_relabel_trans, hg,
    ← Basic.pt_relabel_trans (Y := X ◇ X), Basic.relabel_congr hfix]
  exact congrArg (dist (w.pt m)) (Basic.pt_swap ..)

omit [Basic m] in
lemma FullMetric.warm {n : Model s} [Basic n]
    (g : FullMetric m) (h : DistanceContracts m n) (a : Axial n) (u : Control n) :
    FullMetric n where
  toTie := h.push_tie g.toTie
  full hX c := by
    apply Tent.Warm.full _ (wallMap_base (h.push_tie g.toTie) hX c)
    refine ⟨?_, ?_, ?_, a hX c, transverse u hX c⟩
    · intro x y _ _
      refine le_trans ?_ (le_of_eq ((g.full hX c).single x y))
      exact pow_le_pow_left₀ dist_nonneg (h ..) _
    · intro x y _ _
      refine le_trans ?_ (le_of_eq ((g.full hX c).pair x y))
      exact pow_le_pow_left₀ dist_nonneg (h ..) _
    · intro x y hx hy
      refine le_trans ?_ (le_of_eq ((g.full hX c).roof hx hy))
      exact pow_le_pow_left₀ dist_nonneg (h ..) _

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Apartment

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ
open Apartment

public theorem MetricLaw.of_estimates : MetricLaw where
  cold l w := (coldMetric l (edges_wire w)).shine.ridge
  warm r h a u :=
    ((coldMetric r.toStraight (edges_surface r.toSurface)).shine.warm h a u).ridge

end OAI.NumberTheory.Transcendence.Schanuel.GHZ
