module

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plant
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Viewport
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Laser
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Radiance
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-! # Horizontal ray arithmetic via positive readings -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

open _root_.CategoryTheory Filter


namespace Square
variable {C D E : Type} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    [Preadditive C] [Preadditive D] [Preadditive E]
    {F : C ⥤ E} {G : D ⥤ E} [obs : F.Additive] [G.Additive]
    {x y z : C} {u v w : D}
    {i : F.obj x ⟶ G.obj u} {j : F.obj y ⟶ G.obj v} {k : F.obj z ⟶ G.obj w}

def Holds (i : F.obj x ⟶ G.obj u) (j : F.obj y ⟶ G.obj v)
    (f : x ⟶ y) (g : u ⟶ v) := F.map f ≫ j = i ≫ G.map g

theorem zero {g} (e : g = 0) : Holds i j 0 g := by simp [Holds,e]

omit [Preadditive C] [Preadditive D] [Preadditive E] obs [G.Additive] in
theorem id {g} (e : g = 𝟙 _) : Holds i i (𝟙 _) g := by simp [Holds,e]

theorem add {f g f' g' m} (a : Holds i j f g) (b : Holds i j f' g') (e : m = g + g') :
    Holds i j (f + f') m := by
  unfold Holds at *
  rw [e,Functor.map_add,Functor.map_add,Preadditive.add_comp,Preadditive.comp_add,a,b]

omit [Preadditive C] [Preadditive D] [Preadditive E] obs [G.Additive] in
theorem comp {f g f' g' m} (a : Holds i j f g) (b : Holds j k f' g') (e : m = g ≫ g') :
    Holds i k (f ≫ f') m := by
  unfold Holds at *
  rw [e,Functor.map_comp,Functor.map_comp,Category.assoc,b,← Category.assoc,a,Category.assoc]
end Square

-- Reduce PIT defeq cost
set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {B : Playbill M D ι} {o : Office M D}
  {x y : B.seeds.Obj}

theorem edge_within (s : B.Setup) (e : B.seeds.edge x y) : B.Within (B.grove.mx _ e) := by
  -- As in ../Gust
  rw [Within,← s.station]
  cases e with
  | horizontal e _ => exact e.legal.supports.mono (fun _ h _ _ _ => h)
  | vertical x _ =>
    refine .of_forall (fun i _ _ _ => ?_)
    exact (Guard.coherent_ofRegion B.grove.hedge.region).identity ((B.grove.grain x).atom i)

variable [CastLaw] {b : ℕ} (s : B.Stocked b)
include s

theorem facet_of [Serre.Available.{0}] [OpenWater] (v : B.Sent o) :
    B.Facet := by
  have w := v.fluent.aboard.sail.ward _ _ v.fluent.heading
    v.fluent.regular.toRates v.fluent.regular.stretch
  have r : (o.lease B.edict.st).Reads B.reader B.edict.st B.edict.head := by
    rw [v.reader]
    exact (o.monitor _ v.laws.rules).reads (fun x => x.valuable w.pad s.basic.heading)
  constructor
  · exact fun e a => ⟨edge_within s.toSetup e,a⟩
  · intro _ _ _ i j
    rw [pays,stampMX,MX.wl_zero,MX.wr_zero]
    exact (r.zero _ _ (s.lit i) (s.lit j)).2
  · intro _ _ i
    rw [pays,stampMX,MX.wl_id,MX.wr_id]
    exact (r.id _ (s.lit i)).2
  · intro _ _ f g _ a b i j
    rw [pays,stampMX,MX.wl_add,MX.wr_add]
    exact (r.add (s.lit i) (s.lit j)
      (across_leases s w f a.2 _ i j) (across_leases s w g b.2 _ i j)).2
  · intro _ _ _ f g _ a b i j k
    rw [pays,stampMX,MX.wl_seq,MX.wr_seq]
    exact (r.seq (s.lit i) (s.lit j) (s.lit k)
      (across_leases s w f a.2 _ i j) (across_leases s w g b.2 _ j k)).2


variable [CanvasLaw] {Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.reader.heart} {p : B.PrintFrame Y}

def Angle (p : B.PrintFrame Y) {x y : B.seeds.Obj} (f : B.Multiplier x y)
    (g : (B.studio.shadow Y).obj x ⟶ (B.studio.shadow Y).obj y)
    (t : B.edict.Packet) :=
  ∀ (a : B.roll.live x t) (b : B.roll.live y t),
    ((B.test.observe Y.metal.C).map g).app t ≫ ((p.vertex y).iso t b).hom =
      ((p.vertex x).iso t a).hom ≫ Y.up.map (B.pays f t)

omit s [CastLaw] [CanvasLaw] in
private theorem strip {C : Type} [SmallCategory C] {u v w : C} {f g : u ⟶ v} (i : v ≅ w) :
    f ≫ i.hom = g ≫ i.hom → f = g := (cancel_mono _).1

theorem act_eq {f : B.Multiplier x y}
    (e : ∃ g, B.Performs Y p f g) {g}
    (h : ∀ᶠ t in B.test.high, Angle p f g t) :
    B.act Y p f = g := by
  have a : B.Performs Y p f (B.act Y p f) := Classical.epsilon_spec e
  have c := Test.clean (M := Y.metal) s.rich.resolves
  have l := s.correct.positive (Y := Y)
  refine c.faithful (c.lit l (p.vertex _)) (c.lit l (p.vertex _)) _ _ ?_
  filter_upwards [l.live x,l.live y,h] with t i j b
  exact strip ((p.vertex y).iso t j)
    ((a t i j).trans (b i j).symm)

theorem Performs.act_eq {f : B.Multiplier x y} {g} (h : B.Performs Y p f g) :
    B.act Y p f = g :=
  Playbill.act_eq s ⟨g,h⟩ (.of_forall h)

abbrev Rect (p : B.PrintFrame Y) (f : B.Multiplier x y)
    (g : (B.studio.shadow Y).obj x ⟶ (B.studio.shadow Y).obj y)
    {t} (i : B.roll.live x t) (j : B.roll.live y t) :=
  Square.Holds (F := B.test.observe Y.metal.C ⋙ (evaluation _ _).obj t) (G := Y.up)
    ((p.vertex x).iso t i).hom ((p.vertex y).iso t j).hom g (B.pays f t)

theorem laser_of (k : B.Glint o Y b) (d : B.Facet) : B.Laser Y p := by
  have perf {x y} {f : B.Multiplier x y} (a : B.Ray f) :
      B.Performs Y p f (B.act Y p f) :=
    Classical.epsilon_spec (k.bonus p f a.1 (k.across f a.2)).exists
  have obs (t) : (B.test.observe Y.metal.C ⋙ (evaluation _ _).obj t).Additive :=
    ⟨fun {_ _ f g} => DG.atV_add f g (B.test.gen.obj t)⟩
  refine ⟨d,perf,fun _ h => h.act_eq s,?_,?_,?_,?_,?_⟩
  · intro x y e
    apply Performs.act_eq s
    exact p.naturality e
  · intro x y
    apply Performs.act_eq s
    intro t i j
    change Rect p 0 0 i j
    exact Square.zero (obs := obs t) (d.zero i j)
  · intro x
    apply Performs.act_eq s
    intro t i j
    change Rect p (.id _ _) (𝟙 _) i j
    exact Square.id (d.id i)
  · intro x y f g a b
    apply Performs.act_eq s
    intro t i j
    change Rect p _ _ i j
    exact Square.add (obs := obs t) (perf a t i j) (perf b t i j) (d.add a b i j)
  · intro x y z f g a b
    refine act_eq s ⟨_,perf (a.seq b)⟩ ?_
    filter_upwards [(s.correct.positive (Y := Y)).live y] with t j
    intro i l
    have u : Rect p f _ i j := perf a t i j
    have v : Rect p g _ j l := perf b t j l
    exact Square.comp u v (d.seq a b i j l)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
