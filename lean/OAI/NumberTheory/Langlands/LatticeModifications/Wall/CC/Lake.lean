module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Tilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Trace
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.EigerBody
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Vista

/-!
# Graph closure on a peak
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} (X : D.PeakBody f) {A B : R.Alg}

namespace Lake

abbrev shore := X.O.space ×ₛ R.meadow S.Rung
abbrev air := X.P.space ×ₛ R.meadow S.Rung

def drop : air X ⟶ shore X :=
  prod.lift (prod.fst .. ≫ X.port) (prod.snd ..)

def bright : Set (shore X).Pt := ptMap (prod.fst ..) ⁻¹' X.O.generic
abbrev day := (shore X).onSet (bright X)

def temp (z : X.P.space A) : R.Coord A := X.P.sil.t.app z

lemma day_mem (y : shore X A) :
    (day X).mem y ↔ IsUnit (M:=R.Coord A) (X.O.t.app y.1 : R.Coord A) :=
  generic_unit (R:=R) (X.O.t.app y.1)

/-- On the open, set the direction. -/
def dest : (day X).space ⟶ X.O.space ×ₛ f.land where
  app y := (y.val.1, sail f (X.O.t.app y.val.1) y.val.2)
  naturality φ y := by
    refine Prod.ext rfl ?_
    change sail f (X.O.t.app (X.O.space.map φ _)) _ = f.land.map φ (sail f _ _)
    erw [sail_map _ _ ((day_mem X _).mp y.property), X.O.t.naturality]; rfl

lemma base_iso (y : (day X).space A) :
    ∃! x, X.P.base.app x = (dest X).app y :=
  X.sound.iso _ y.property

def here : (day X).space ⟶ X.P.space where
  app y := (base_iso X y).exists.choose
  naturality φ y := (base_iso X _).unique (base_iso X _).exists.choose_spec (by
    rw [X.P.base.naturality, (base_iso X y).exists.choose_spec, (dest X).naturality])

def road : (day X).space ⟶ air X :=
  prod.lift (here X) ((day X).ι ≫ prod.snd ..)

lemma dropped : road X ≫ drop X = (day X).ι := by
  ext A y : 2
  have h := congrArg Prod.fst (base_iso X y).exists.choose_spec
  exact Prod.ext h rfl

def lake : Subsp (air X) := trace (road X)
abbrev Y := (lake X).space
def incl : Y X ⟶ air X := (lake X).ι
def proj : Y X ⟶ X.P.space := incl X ≫ prod.fst ..
def vec : Y X ⟶ R.meadow S.Rung := incl X ≫ prod.snd ..
def port : Y X ⟶ X.O.space := proj X ≫ X.port
def time : Y X ⟶ R.line := port X ≫ X.O.t
def land : Y X ⟶ shore X := incl X ≫ drop X
def blue : Set (Y X).Pt := ptMap (land X) ⁻¹' bright X

structure Calm : Prop where
  charted : Charted (Y X)
  closed : ClosedImm (incl X)
  proper : PQPProper (land X)
  dense : Dense (blue X)
  iso : IsoAbove (land X) (bright X)
  on {A : _} (y : (day X).space A) : (lake X).mem ((road X).app y)

lemma proper_drop [ChartedAPI R.k] [VistaAPI S] : PQPProper (drop X) := by
  have hp : PQPProper X.port := X.sound.proper.comp
    ((VistaAPI.vista f).proper.base (prod.isPullback X.O.space _).flip)
  apply hp.base (u:= prod.fst ..) (v:= prod.fst ..)
  exact .of_bot (prod.isPullback ..) rfl (prod.isPullback ..)

lemma calm [ChartedAPI R.k] [VistaAPI S] (m : Charted (R.meadow S.Rung)) : Calm X := by
  have o : IsOpen (bright X) :=
    (generic_open.preimage (continuous_ptMap _)).preimage (continuous_ptMap _)
  obtain ⟨a,b,c,d,e,g⟩ := trace_spec o (X.sound.charted.prod m)
    (X.sound.layer.charted.prod m) (proper_drop X) (dropped X)
  exact ⟨a,b,c,d,e,g⟩

variable {X}

lemma Calm.mem (w : Calm X) (x : X.P.space A) (hx : IsUnit (temp X x)) (v) :
    (lake X).mem (x,v) ↔ X.P.dir.app x = sail f (temp X x) v := by
  let y : (day X).space A := ⟨(X.port.app x,v), (day_mem X _).mpr hx⟩
  let z : Y X A := ⟨_, w.on y⟩
  have eq : (land X).app z = y.val := congrArg (fun g : _ ⟶ _ => Hom.app g y) (dropped X)
  have h : X.P.base.app ((proj X).app z) = (dest X).app y :=
    (base_iso X y).exists.choose_spec
  constructor
  · intro g
    have e : z = ⟨(x,v),g⟩ := (w.iso y.val y.property).unique eq rfl
    rw [e] at h
    have := congrArg Prod.snd h
    exact this
  intro g
  have e : x = (proj X).app z := (base_iso X y).unique (Prod.ext rfl g) h
  rw [e]
  exact z.property

lemma Calm.marker (w : Calm X) [PerfectRing A R.p] (x : X.P.space A)
    (hx : IsUnit (temp X x)) (v) :
    (lake X).mem (x,v) ↔ f.Represents (beacon f (temp X x) v) (X.P.dir.app x) := by
  erw [sail_eq f hx]
  exact w.mem x hx v

lemma blue_point {y : Y X A} :
    (∀ p, point y p ∈ blue X) ↔ IsUnit (temp X ((proj X).app y)) :=
  day_mem X ((land X).app y)

lemma lake_inj (z : air X A) (φ : A ⟶ B) (h : Function.Injective φ)
    [IsReduced A] :
    (lake X).mem z ↔ (lake X).mem ((air X).map φ z) := by
  have d : DenseRange (primeMap φ) := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
    φ.hom.toRingHom).mpr (by
      rw [(RingHom.injective_iff_ker_eq_bot φ.hom.toRingHom).mp h]
      exact bot_le)
  refine ⟨(lake X).map φ,fun k => (mem_red_iff z).mpr fun p => ?_⟩
  refine closure_minimal ?_ (isClosed_closure.preimage (continuous_point z)) (d p)
  rintro _ ⟨q,rfl⟩
  apply Set.mem_preimage.mpr
  rw [← point_map]
  exact red_subset k q

lemma temp_map (φ : A ⟶ B) (x : X.P.space A) :
    temp X (X.P.space.map φ x) = R.line.map φ (temp X x) :=
  X.P.sil.t.naturality ..

set_option backward.isDefEq.respectTransparency.types false in
lemma Calm.buoy (w : Calm X) (φ : A ⟶ B) (h : Function.Injective φ)
    [IsReduced A] [PerfectRing B R.p] (x : X.P.space A)
    (hx : IsUnit (φ (CC.proj A (temp X x)))) (v) :
    (lake X).mem (x,v) ↔
      f.Represents ((beacon f (temp X x) v).map φ rfl)
        (f.land.map φ (X.P.dir.app x)) := by
  erw [lake_inj _ φ h,beacon_map,← X.P.dir.naturality,← temp_map]
  refine w.marker _ ?_ _
  have ht : IsUnit (CC.proj B (temp X (X.P.space.map φ x))) := by rwa [temp_map,proj_map]
  refine (generic_unit _).mp fun p => (generic_point _ p).mpr fun m =>
    p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem m ht)

end Lake
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
