module

public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Cove
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReedOrientation

/-! # Triangular comb on the duo atlas -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen
open _root_.CategoryTheory AG Space Wall Shape Lintel Twin
attribute [local instance_reducible] Roster.duo

variable {R : Roster} {S : Shape R} {l : ℕ}

local instance {m : ℕ∞} {A : R.Alg} : Group (S.atlas m A) :=
  inferInstanceAs (Group (S.Matrices _))

namespace Split
variable {m : ℕ∞} {A : R.Alg}

def part (k : Bool) : S.duo.atlas m ⟶ S.atlas m where
  app := side k
  naturality _ _ := rfl

def actor (k : Bool) : GD.Map (S.duo.gd m) (S.gd m) (part k) :=
  { arr := {
      app := fun y => ⟨side k y.src, fun i => y.actor (k, i), fun i j => y.fits (k, i) j⟩
      naturality := fun _ _ => rfl }
    src := fun _ => rfl
    tgt := fun _ => rfl
    comp := fun _ _ _ => rfl }

lemma twig {b : Badge S (baseAlg R.k)} {b' : Badge S.duo (baseAlg R.k)}
    {k : Bool} (e : side k (b'.low l) = b.low l)
    {y} (t : y ∈ b'.twigs l) : ratPt (side k y) ∈ b.canopy l := by
  have r := GD.mapsTo_hull (actor (S := S) (m := l) k)
    (s := {bpt (here (b'.low l))}) (u := {bpt (here (b.low l))}) (by
      rintro _ rfl
      rw [← bpt_comp, Basket.here_comp]
      rw [← e]; rfl)
  have s := r (x := bpt (here y)) t
  rw [← bpt_comp, Basket.here_comp] at s
  rw [← Basket.here_bpt]
  exact s

lemma ext {x y : S.duo.atlas m A}
    (h : side false x = side false y) (g : side true x = side true y) :
    x = y :=
  funext (fun | (false, i) => congrFun h i | (true, i) => congrFun g i)

lemma side_map {B} (x : S.duo.atlas m A) (j : A ⟶ B) (k) :
    side k ((S.duo.atlas m).map j x) = (S.atlas m).map j (side k x) := rfl

set_option backward.isDefEq.respectTransparency.types false in
def knot : S.atlas m ×ₛ S.atlas m ⟶ S.duo.atlas m where
  app y
    | (false, i) => y.1 i
    | (true, i) => y.2 i
  naturality _ _ := ext (by rw [side_map]; rfl) (by rw [side_map]; rfl)

instance : IsIso (knot (S := S) (m := m)) :=
  ⟨prod.lift (part false) (part true), rfl, hom_ext fun _ _ => ext rfl rfl⟩

lemma side_riser {x : S.duo.atlas m (baseAlg R.k)} (z : R.meadow S.duo.Rung A) (k) :
    side k ((riser x).app z) = (riser (side k x)).app ((pick S k).app z) := rfl

lemma side_mul (x y : S.duo.atlas m A) (k) :
    side k (x*y) = side k x * side k y := rfl

end Split

namespace Cove

variable [NeZero l] {b : Badge S (baseAlg R.k)}
    (d : Cove b l) {A : R.Alg}

def space := R.line ×ₛ (d.U ×ₛ S.atlas l)

def raw : d.space ⟶ R.line ×ₛ S.duo.atlas l :=
  prod.map (𝟙 _) (prod.map d.mat (shoveIso (b.low _)).hom ≫ Split.knot)

lemma raw_open : OpenImm d.raw := by
  unfold raw
  refine OpenImm.base (?_ : OpenImm (_ ≫ Split.knot)) (prod.map_snd_pb ..)
  exact (prod.map_stable OpenImm OpenImm.comp (fun h s => h.base s)
    d.op (.of_isIso (shoveIso _).hom)).comp (.of_isIso _)

abbrev dial (R : Roster) := R.meadow Unit

/-- Contract the drift. -/
def scale : d.U ×ₛ dial R ⟶ R.meadow S.Rung where
  app y i := (d.drift.app y.1 i) * y.2 ()
  naturality f y := by
    funext i
    change d.drift.app (d.U.map f y.1) i * _ = _
    rw [d.drift.naturality]
    exact (map_mul (core.map R.p f).hom _ _).symm

def reach : d.U ×ₛ dial R ⟶ S.atlas l :=
  d.scale ≫ S.reedRise _

def swing : d.space ×ₛ dial R ⟶ d.space where
  app y :=
    (y.1.1, y.1.2.1, d.reach.app (y.1.2.1, y.2) * y.1.2.2)
  naturality f y := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change d.reach.app ((d.U ×ₛ dial R).map f (y.1.2.1, y.2)) * _ = _
    erw [d.reach.naturality]
    exact (map_mul (Matrices.map _) _ _).symm

instance : IsIso (totalMap d.swing) := by
  refine (Space.isIso_iff_bijective _).mpr fun A => ⟨?_, ?_⟩
  · rintro ⟨⟨t, y, v⟩, a⟩ ⟨⟨s, z, w⟩, b⟩ h
    obtain ⟨h, rfl⟩ := Prod.mk.inj h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    cases mul_left_cancel h; rfl
  · rintro ⟨⟨t, y, v⟩, a⟩
    exact ⟨((t, y, (d.reach.app (y, a))⁻¹ * v), a),
      Prod.ext (Prod.ext rfl (Prod.ext rfl (mul_inv_cancel_left ..))) rfl⟩

def one (R : Roster) : pt R.k ⟶ dial R where
  app _ _ := 1
  naturality f _ := funext fun _ => (map_one (core.map _ f).hom).symm

lemma still : insertParam _ (R.meadowZero _) ≫ d.swing = 𝟙 _ := by
  refine hom_ext (fun A y => Prod.ext rfl (Prod.ext rfl ?_))
  change (S.reedRise l).app (A := A) (fun i => d.drift.app y.2.1 i * 0) * _ = _
  simp only [mul_zero]
  change Shape.jet (S := S) (A := A) l (rise 0) * _ = _
  rw [rise_zero, Shape.jet, map_one]
  exact one_mul y.2.2

def spin := insertParam _ (one R) ≫ d.swing

lemma spin_open : OpenImm d.spin :=
  (OpenImm.of_isIso (totalMap d.swing)).base (totalMap_pb ..)

def comb (x : S.duo.atlas l (baseAlg R.k)) : Comb x where
  X := d.space
  inc := d.spin ≫ d.raw
  site := ((0 : R.Coord _), d.center, 1)
  shift := prod.lift (prod.fst ≫ Comb.pin (b.low _))
    (prod.snd ≫ prod.fst ≫ d.drift ≫ riser (b.low _)) ≫ Split.knot

variable {x : S.duo.atlas l (baseAlg R.k)}
  (e : ∀ k, side k x = b.low l)

lemma base_right (y : d.space A) :
    side true ((d.comb x).base.app y) =
      (riser (b.low _)).app (d.drift.app y.2.1) * y.2.2 := by
  change (S.atlas l).map (fromBase A) (b.low l) *
    ((S.reedRise l).app (fun i => d.drift.app y.2.1 i * 1) * y.2.2) = _
  simp only [mul_one]
  exact (mul_assoc _ ((S.reedRise _).app (d.drift.app y.2.1)) y.2.2).symm

include e

lemma vRaw :
    (d.comb x).v = d.raw ≫ prod.snd ≫ (shoveIso x).inv := by
  apply hom_ext
  intro A y
  have pin (k) : side k ((S.duo.atlas l).map (fromBase A) x) =
      (S.atlas l).map (fromBase A) (b.low l) := by rw [Split.side_map, e]
  have i : (S.duo.atlas l).map (fromBase A) x⁻¹ = ((S.duo.atlas l).map (fromBase A) x)⁻¹ :=
    map_inv (Matrices.map _) x
  change ((d.comb x).shift.app y)⁻¹ * (d.comb x).base.app y =
    (S.duo.atlas l).map (fromBase A) x⁻¹ * (d.raw.app y).2
  rw [i]
  apply Split.ext
  · change ((S.atlas l).map (fromBase A) (b.low l))⁻¹ * (d.mat.app y.2.1) =
      (side false ((S.duo.atlas l).map (fromBase A) x))⁻¹ * (d.mat.app y.2.1)
    rw [pin]
  · change ((riser (b.low l)).app (d.drift.app y.2.1))⁻¹ * side true ((d.comb x).base.app y) =
      (side true ((S.duo.atlas l).map (fromBase A) x))⁻¹ *
        ((S.atlas l).map (fromBase A) (b.low l) * y.2.2)
    erw [pin, d.base_right]
    exact (inv_mul_cancel_left ..).trans (inv_mul_cancel_left ..).symm

lemma joint :
    (d.comb x).jointRaw = d.raw ≫ prod.map (𝟙 _) (shoveIso x).inv :=
  prod.hom_ext rfl (d.vRaw e)

lemma full :
    (d.comb x).full = d.raw ≫ prod.snd ≫ reeds x := by
  rw [Comb.full, d.vRaw e]
  rfl

lemma split (y : d.space A) (hy : (d.comb x).W.app y = (earth _ _).app ()) :
    let z := (d.comb x).z.app y
    let v := (riser (b.low _)).app ((pick S false).app z)
    side false ((d.comb x).base.app y) = v ∧
    side true ((d.comb x).base.app y) = v * (S.reedRise _).app ((pick S true).app z) := by
  intro z v
  have hz : z = (rung x).app (d.raw.app y).2 := by
    unfold z; rw [Comb.z, d.full e]; rfl
  have hw : (wing x).app (d.raw.app y).2 = fun _ => 0 := by
    erw [Comb.W, d.full e, earth_zero] at hy; exact hy
  have eq (k) : side k (d.raw.app y).2 =
      (riser (b.low l)).app ((pick S k).app z) := by
    rw [← e k, ← Split.side_riser, hz, riser_of_wing _ _ hw]
  have h : d.mat.app y.2.1 = v := eq false
  have w : d.drift.app y.2.1 = (pick S false).app z := by
    rw [d.move, h]
    · exact riser_rung ..
    · rw [h]; exact riser_wing ..
  refine ⟨h, ?_⟩
  rw [d.base_right, w, mul_right_inj]
  apply mul_left_cancel (a := (S.atlas l).map (fromBase A) (b.low l))
  exact eq true

omit e in
lemma sound {b' : Badge S.duo (baseAlg R.k)}
    (e : ∀ k, side k (b'.low l) = b.low l) :
    (d.comb (b'.low l)).Sound (b'.twigs l) := by
  let c := d.comb (b'.low l)
  have calm := d.calm d.center (by rw [d.root, ← Basket.here_bpt]; exact Basket.mem_canopy b l)
  have sit (y : d.space (baseAlg R.k)) (hy : d.drift.app y.2.1 = fun _ => 0) :
      c.shift.app y = b'.low l := by
    apply Split.ext
    · change (S.atlas l).map (fromBase _) (b.low _) = _
      rw [fromBase_baseAlg, Space.map_id, e]
    · change (riser (b.low _)).app (d.drift.app y.2.1) = _
      rw [hy, riser_zero, e]
  refine ⟨d.spin_open.comp d.raw_open, ?_, ?_, sit _ calm, rfl, fun y _ t =>
    sit y (d.calm _ (Split.twig (e false) t))⟩
  · rw [d.joint e]
    apply d.raw_open.comp
    exact (OpenImm.of_isIso _).base (prod.map_snd_pb ..)
  · apply Split.ext
    · rw [e]
      exact d.root
    · erw [d.base_right, e]
      change (riser _).app (d.drift.app d.center) * 1 = _
      rw [calm, riser_zero, mul_one]

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [R.Basis] [FlatAPI R.k] [Good (pt R.k)] [ChowPointAPI R.k]
  [OpenSurjAPI R.k] [LocalDegreeAPI R.k] [AngleLaw R.duo]

lemma oriented : (d.comb x).Oriented := by
  have hf := reeds_open x
  refine Comb.oriented_of_chart _ d.raw d.raw_open _ hf rfl (d.full e) ?_
  have hh := R.heading_open hf
  have g := d.raw_open.comp hh
  have := R.chart_good g
  have i := OpenImm.of_isIso (𝟙 (dial R))
  have := R.chart_good i
  rw [Shape.strand, AngleLaw.reeds x]
  change (R.river (R.chartOp _ (@Shape.reeds R.duo S.duo l _ x))).chain (flatOp (d.spin ≫ d.raw)) =
    (R.river (R.chartOp _ (@Shape.reeds R.duo S.duo l _ x))).chain (flatOp d.raw)
  rw [R.river_heading hf]
  rw [R.chart_comp hh (d.spin_open.comp d.raw_open), R.chart_comp hh d.raw_open,
    Category.assoc, ← R.chart_comp g d.spin_open]
  exact total_rigid (R.chart_cyclic g) (here (d.comb x).site)
    (R.chart_cyclic i) d.still (one R)

end Cove

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
    [Good (pt R.k)] [ChernAPI R.k]
    [ChartDimAPI R.k] [WingIsolation R] [RoomLaw R] [MeadowQP R.toGround] [R.Basis]
    [ECyAPI R.k] [QPFlatAPI R.k] [FlatAPI R.k] [Slick R.k]
    [BrookeAPI R] [BrookeAPI R.duo] [ChowPointAPI R.k]
    [CycleAPI R.k] [TotalChowAPI R.k] [CarrierAPI R.k]
    [OpenSurjAPI R.k] [LocalDegreeAPI R.k] [AngleLaw R.duo]
    [TouchAPI R.k] [Well.Inputs R.k] [EulerOnAPI R.k]

theorem matchLaw (S : Shape R) [PlumbLaw S] [RunAPI S] [RunAPI S.duo] :
    MatchLaw S where
  exists_pair := by
    intro O P _ _ b b' ho e
    obtain ⟨d⟩ := cove ho
    let c : Fork O b := ⟨.plumb _, Comb.plumb_sound .., PlumbLaw.oriented _⟩
    have up : Upright c := by
      intro A y w
      erw [earth_zero] at w
      change y.2 = (riser _).app ((Comb.plumb _).z.app y)
      change (Comb.plumb _).W.app y = _ at w
      rw [Comb.plumb_z]
      rw [Comb.plumb_W] at w
      exact (riser_of_wing (b.low O.level) y.2 w).symm
    let t : Fork P b' := ⟨_, d.sound e, d.oriented e⟩
    have ob : Oblique b t := by intro A a w; exact d.split e a w
    refine ⟨c, t, ?_⟩
    intro f j hj X W hw X' W' hw' u u' x x' y y' q q' h d₁ d₂
    exact twin h hj up ob hw hw' d₁ d₂

end OAI.NumberTheory.Langlands.LatticeModifications.Canteen

