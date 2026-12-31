module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Needle.Compass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fort
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Spotlight
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Permit
public import OAI.NumberTheory.Langlands.AG.HeightModel
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Assembling the peak fort
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Space Crewed

lemma Fan.portal_noble [TerrainAPI S] [VistaAPI S] [AirAPI S] [ChartedAPI R.k]
    (f : Fan S) {O : Layer S} {T : Trait S} {M : Model O T} (m : M.Nice) :
    (f.portal M).Noble := by
  have x := (VistaAPI.vista f).charted
  have y := m.noble
  have sq : IsPullback prod.fst (f.portal M).map M.jobLift.map prod.fst :=
    IsPullback.of_bot (prod.isPullback ..) rfl (prod.isPullback ..)
  refine ⟨⟨y.charted.prod x, TerrainAPI.normal f y.charted y.normal, ?_⟩, ?_, ?_, ?_⟩
  · have h := TerrainAPI.dense (S := S) y.charted x y.dense
    rw [TerrainAPI.nz (S := S)] at h ⊢
    rw [← Set.preimage_comp, ← ptMap_comp'] at h
    exact h
  · exact y.proper.base sq
  · rw [base_nz]
    exact m.iso.base sq
  · obtain ⟨L, hL⟩ := y.ample
    exact ⟨L.pull (GD.fromDiscrete ..)
      ((f.portal M).job.away_of_t _ prod.fst rfl), hL.base sq⟩

namespace Ordnance

structure Hilltop (A : Ordnance S) (f : Fan S) where
  K : f.Kit
  spire : K.Spire A.T A.N
  pos : 1 ≤ A.floor
  gild {O : Layer S} : O.Valid → A.floor ≤ O.level → O.Gilded

variable {A : Ordnance S} {f : Fan S}

namespace Hilltop

variable (D : A.Hilltop f) {O : Layer S}
include D

lemma high (h : A.floor ≤ O.level) : 0 < (O.level:ℕ∞) := by
  exact_mod_cast (show 0 < O.level from D.pos.trans h)

/-- All whole bodies are stocked. -/
abbrev Stack := {X : A.PeakBody f // D.K.Whole A.N X.P}

def add (r : Reading A.D O) (h : A.floor ≤ O.level)
    (P : Needle O (D.high h) A.T f) (w : D.K.Whole A.N P) : D.Stack :=
  ⟨⟨O, r, _, h, P, w.sound⟩, w⟩

/-- Dock choices. -/
structure Ports where
  port : A.Rig → D.Stack
  dock (M : A.Rig) : M.Dock (port M).val
  cardinal (M) : (dock M).Cardinal

def tower (g : D.Ports) : A.Fort f where
  I := D.Stack
  X := Subtype.val
  port := g.port
  dock := g.dock

lemma realize {h : 0 < (O.level:ℕ∞)} (ho : O.Valid)
    {Y} (y : (D.K O h).Aloft Y) :
    ∃ P : Needle O h A.T f, D.K.Whole A.N P ∧
      ∃ u : P.space ≅ Y.space, u.hom ≫ Y.map = P.base := by
  obtain ⟨P, rfl, w⟩ := D.spire.realizes ho _ y
  exact ⟨P, w, Iso.refl _, rfl⟩

variable [ChartedAPI R.k] [TerrainAPI S] [VistaAPI S]
    [LiftAPI R.toGround] [ClimateAPI S] [LoftAPI S]

lemma dock [AirAPI S] (M : A.Rig) :
    ∃ X : D.Stack, ∃ d : M.Dock X.val, d.Cardinal := by
  have y := D.spire.portal (h := D.high M.high) M.M M.nice M.loose (f.portal_noble M.nice)
  obtain ⟨P, w, u, e⟩ := D.realize M.nice.layer y
  let q : P.Gangway M.M :=
    ⟨u.hom ≫ prod.fst, congrArg (· ≫ prod.fst) e⟩
  refine ⟨D.add M.r M.high P w,
    ⟨(q.fits w.sound M.nice).farmMap, q.over, rfl, .refl _⟩, ?_, ?_⟩
  · exact inferInstanceAs (IsIso (𝟙 _))
  · have e' : u.hom = prod.lift q.map P.dir :=
      prod.hom_ext rfl (by
        have z := congrArg (· ≫ prod.snd) e
        exact z)
    show IsIso (prod.lift q.map P.dir)
    rw [← e']
    infer_instance

lemma ports [AirAPI S] : Nonempty D.Ports := by
  choose p d h using D.dock
  exact ⟨⟨p, d, h⟩⟩

variable [LandAPI S]

lemma arrow (X Y : D.Stack) (l : Y.val.O.Map X.val.O) (le : l.e = 1)
    (r : l.Reads Y.val.r X.val.r) (g : Y.val.P.space ⟶ X.val.P.space)
    (eg : g ≫ X.val.P.base = Y.val.P.base ≫ f.changeLayer l) :
    ∃ a : X.val.Arrow Y.val, a.phi.layer = l ∧ a.phi.map = g := by
  let q : Y.val.P.Bearing X.val.P := ⟨l, le, g, eg⟩
  have p := q.fits Y.2.spun X.2.spun Y.2.sound X.2.sound
  exact ⟨⟨p.farmMap, q.fst, q.dir, le, r, Needle.xi_pull _ _ _
    Y.2.spun X.2.spun q.dir⟩, rfl, rfl⟩

lemma harvest (g : D.Ports) : (D.tower g).bunker.Harvest where
  climate X := LoftAPI.climate X.2.sound
  control := by
    intro X
    change D.Stack at X
    refine (D.spire.toWorks.control X.1.sound.layer X.2.takes X.2.tested).mono (fun _ => id) ?_
    intro Z _ z
    obtain ⟨P, w, u, e⟩ := D.realize X.1.sound.layer z
    let Y := D.add X.1.r X.1.high P w
    have em : (u.hom ≫ Z.map) ≫ X.1.P.base =
        P.base ≫ f.changeLayer (.refl _) := by
      rw [f.change_id]
      exact e
    obtain ⟨a, -, m⟩ := D.arrow X Y (.refl _) rfl (.refl _) _ em
    exact ⟨Y, a.phi, u, ⟨a, rfl⟩, rfl, m.symm⟩

lemma upper [ScreenAPI R] (X Y : D.Stack) :
    ∃ Z : D.Stack, Nonempty (X.1.Arrow Z.1) ∧ Nonempty (Y.1.Arrow Z.1) := by
  have vx := X.1.sound.layer
  have vy := Y.1.sound.layer
  obtain ⟨Z, vz, l, m⟩ := ScreenAPI.join (X := X.1.screen) (Y := Y.1.screen) vx vy
  have high := X.1.high.trans (Screen.level_le l)
  obtain ⟨a⟩ := Screen.le_iff.mp l
  obtain ⟨b⟩ := Screen.le_iff.mp m
  have ready := D.spire.ready (h := D.high high) vz
  obtain ⟨V, v, w, c⟩ := (D.spire.sim vz vx a.map a.unit).pull ready (f.base_clean vx)
    (Job.away_of_t _ _ _ (f.change_t _ a.unit)) X.2.takes
  obtain ⟨W, t, -, s, d⟩ := (D.spire.sim vz vy b.map b.unit).join ready (f.base_clean vy)
    (Job.away_of_t _ _ _ (f.change_t _ b.unit)) w Y.2.takes
  obtain ⟨P, p, u, e⟩ := D.realize vz s
  let U := D.add Z.reading high P p
  have ex : (u.hom ≫ W.map ≫ v) ≫ X.1.P.lift.map = P.base ≫ f.changeLayer a.map := by
    rw [Category.assoc, Category.assoc, c.over, ← e]
    rfl
  have ey : (u.hom ≫ t) ≫ Y.1.P.lift.map = P.base ≫ f.changeLayer b.map := by
    rw [Category.assoc, d.over, ← e]
    rfl
  exact ⟨U, ⟨(D.arrow X U _ a.unit a.reads _ ex).choose⟩,
    ⟨(D.arrow Y U _ b.unit b.reads _ ey).choose⟩⟩

end Hilltop

lemma PeakBody.Arrow.base {X Y : A.PeakBody f} (a : X.Arrow Y) :
    a.phi.map ≫ X.P.lift.map = Y.P.base ≫ f.changeLayer a.phi.layer :=
  prod.hom_ext a.over a.dir

section

variable [LoftAPI S] [ClimateAPI S] [ScanAPI R] [LiftAPI R.toGround]

lemma Rig.Dock.unique [AirAPI S] {M : A.Rig} {X : A.PeakBody f} (a b : M.Dock X) :
    a.transplant = b.transplant := by
  have l := a.reads.uniq b.reads X.sound.layer M.nice.layer (a.unit.trans b.unit.symm)
  have x := LoftAPI.climate X.sound
  refine x.transplant M.nice.climate (M.nice.noble.unique
    (M.nice.layer.fleet_ready A.T A.N).toClean x.toClean
    (Job.away_of_t _ _ _ ?_) a.over ?_)
  · change (X.port ≫ _) ≫ M.O.t = _
    rw [Category.assoc, a.phi.layer.job_t a.unit]
    rfl
  · rw [l]; exact b.over

variable [ChartedAPI R.k] [TerrainAPI S] [VistaAPI S] [LandAPI S]

lemma PeakBody.Arrow.unique {X Y : A.PeakBody f} (a b : X.Arrow Y) :
    a.transplant = b.transplant := by
  have l := a.reads.uniq b.reads Y.sound.layer X.sound.layer (a.unit.trans b.unit.symm)
  refine (LoftAPI.climate Y.sound).transplant (LoftAPI.climate X.sound)
    (X.sound.noble.unique (f.base_clean X.sound.layer) Y.sound.clean
      (Job.away_of_t _ _ _ ?_) a.base ?_)
  · erw [Category.assoc, f.change_t _ a.unit]; rfl
  · rw [l]; exact b.base

set_option backward.isDefEq.respectTransparency.types false in
lemma Hilltop.filtered [ScreenAPI R] (D : A.Hilltop f) (g : D.Ports) :
    (D.tower g).bunker.Filtered where
  id i := ⟨.refl _, PeakBody.Arrow.transplant_refl⟩
  comp := by
    rintro i j k _ _ ⟨b, rfl⟩ ⟨a, rfl⟩
    exact ⟨a.trans b, a.transplant_trans b⟩
  uniq := by
    rintro i j _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact a.unique b
  inhabited := by
    obtain ⟨X, v⟩ := ScreenAPI.any A.D S
    obtain ⟨Y, y, -, l⟩ := ScreenAPI.raise (X := X) v (le_max_left _ A.floor)
    have high : A.floor ≤ Y.level := by rw [l]; exact le_max_right ..
    obtain ⟨P, w, -⟩ := D.realize (h := D.high high) y (Crew.aloft_root _ (f.base_clean y))
    exact ⟨D.add Y.reading high P w⟩
  upper i j := by
    simp only [Fort.below_iff]
    exact D.upper i j

end
end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Space Crewed Topology Filter

namespace Ordnance

variable {A : Ordnance S} {f : Fan S}

abbrev PeakBody.rate (X : A.PeakBody f) (w : S.Panel → ℝ) (ε : ℝ) :=
  X.farm.hrz w + ε • X.P.xi

/-- Width for the peak **base** (before blowups). -/
class FloorAPI (S : Shape R) : Prop where
  base {A : Ordnance S} {f : Fan S} (X : A.PeakBody f) :
    X.O.Gilded → IsIso X.P.base →
    X.G.Tiled ∧ ∀ ⦃w⦄, S.ValidWidth w →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, X.rate w ε ∈ X.G.positive

namespace PeakBody

variable (X : A.PeakBody f)

structure Funded : Prop where
  tiled : X.G.Tiled
  credit {w} : S.ValidWidth w → ∀ᶠ ε : ℝ in 𝓝[>] 0, X.farm.Charged (X.rate w ε)

lemma airy [LandAPI S] : X.G.Airy :=
  (LandAPI.fresh X.farm.special.act).toAiry

lemma day [LandAPI S] [LoftAPI S] [ClimateAPI S] [CrownAPI S]
    (x : X.Funded) : X.farm.Day (2*S.dim) := by
  have c := X.sound.climate
  refine c.day X.airy (LandAPI.flat _) x.tiled
    (CrownAPI.short _ (by exact_mod_cast X.pos) c.sp ?_)
  have e : S.overhead X.O.level + ↑(2*S.dim) = ↑(X.O.raw + S.dim) := by
    push_cast
    linarith [X.O.overhead_eq]
  rw [e]
  exact c.dim_sp X.sound.pure

variable {X} {Y : A.PeakBody f}

lemma Arrow.rate (a : X.Arrow Y) (w ε) :
    EPicR.pull a.phi.special.gdMap (X.rate w ε) = Y.rate w ε := by
  change EPicR.pull a.transplant.map (_ + _ • _) = _
  rw [map_add, map_smul, a.pull_hrz, a.pull_xi]

variable [ChartedAPI R.k] [LandAPI S] [VistaAPI S] [TerrainAPI S]
    [HeightTransportAPI R.k]

lemma transport (X : A.PeakBody f) :
    (f.baseJob X.O).param.Transport X.P.lift.map :=
  X.sound.proper.transport X.sound.charted (f.base_clean X.sound.layer).charted X.sound.noble.iso

variable [AscendAPI S]

lemma Arrow.lift (a : X.Arrow Y) : a.phi.LiftsVal := by
  refine a.phi.liftsVal a.base X.transport Y.transport (fun _ _ h => h) ?_
  intro V hv x hx
  obtain ⟨y, e⟩ := a.reads.lift Y.sound.layer X.sound.layer V hv x.1
  refine ⟨(y, x.2), Prod.ext e rfl, ?_⟩
  have t : Y.O.t.app y = X.O.t.app x.1 := by
    erw [← e, a.phi.layer.t, a.unit, R.ram_one]
  exact Ne.symm (Ne.trans_eq (Ne.symm hx) (congrArg (core.proj R.p V.R) t.symm))

lemma Arrow.transfer [PermitAPI S] [LoftAPI S] (a : X.Arrow Y) (y : Y.Funded) :
    a.transplant.Transfer A.depth A.depth := by
  obtain ⟨w, hw⟩ := S.hasWidth
  obtain ⟨ε, h⟩ := (y.credit hw).exists
  refine a.lift.transfer X.sound.climate Y.sound.climate (X.rate w ε) ?_ ?_
  · rw [a.rate]; exact h
  · rw [a.unit]
    exact (by norm_num)

end PeakBody

variable [ChartedAPI R.k] [LandAPI S] [VistaAPI S] [TerrainAPI S]
    [ClimateAPI S] [LoftAPI S] [LiftAPI R.toGround] [PermitAPI S] [FloorAPI S]

namespace Hilltop

variable (D : A.Hilltop f)

lemma funded (Y : D.Stack) : Y.1.Funded := by
  have v := Y.1.sound.layer
  obtain ⟨P, w, u, e⟩ := D.realize (h := Y.1.pos) v (Crew.aloft_root _ (f.base_clean v))
  let X := D.add Y.1.r Y.1.high P w
  have eq : u.hom = X.1.P.base := e
  have i : IsIso X.1.P.base := eq ▸ inferInstanceAs (IsIso u.hom)
  have sq : (Y.1.P.base ≫ u.inv) ≫ X.1.P.base = Y.1.P.base := by
    erw [← eq, Category.assoc, Iso.inv_hom_id]
    rfl
  obtain ⟨a, -, m⟩ := D.arrow X Y (.refl _) rfl (.refl _) (Y.1.P.base ≫ u.inv)
    (sq.trans (by erw [f.change_id]; rfl))
  have s : a.phi.special.map ≫ X.1.farm.spIncl ≫ X.1.P.base =
      Y.1.farm.spIncl ≫ Y.1.P.base := by
    erw [← Category.assoc, a.phi.comm, Category.assoc, m]
    exact congrArg _ sq
  obtain ⟨tiles, c⟩ := FloorAPI.base X.1 (D.gild v X.1.high) i
  have climate := X.1.sound.climate
  have closed := ClosedImm.of_isIso X.1.P.base
  obtain ⟨tiles', c'⟩ := Y.1.sound.climate.cultivate
    Y.1.sound.noble.ample climate.sp X.1.airy tiles
    (climate.closed.comp closed)
    _ (a.phi.special.cart_of_level rfl) s
  refine ⟨tiles', fun {w} h => (c h).mono fun ε hε => ?_⟩
  rw [← a.rate]
  exact c' _ hε

end Hilltop

variable [ScanAPI R] [ScreenAPI R] [AirAPI S] [CrownAPI S] [AscendAPI S]
    [HeightTransportAPI R.k] [HarvestAPI S]

lemma Hilltop.solid (D : A.Hilltop f) (g : D.Ports) : (D.tower g).Solid where
  high := D.pos
  policy := (D.harvest g).policy (D.filtered g) (fun _ => A.positive)
    (fun x => x.1.day (D.funded x)) (by
      rintro x y _ ⟨a, rfl⟩
      exact a.transfer (D.funded y))
  cardinal := g.cardinal
  dock_uniq := Rig.Dock.unique
  ok M := (g.dock M).phi.ok
    (g.port M).1.sound.climate.good.toRegular
    M.nice.climate.good.toRegular
  width x _ hw := (D.funded x).credit hw
  coordinates x := PeakBody.Dorsal.coordinates (x.1.dorsal_of_spun x.2.spun)
  dorsal x := x.1.dorsal_of_spun x.2.spun
  resilient x := x.2.resilient

theorem fortAPI [SpireAPI S] : FortAPI S where
  high := by
    obtain ⟨n, g⟩ := (CrownAPI.eventually_gilded (S := S)).exists
    refine ⟨max 1 n, fun A h f => ?_⟩
    obtain ⟨K, k⟩ := SpireAPI.kit A.T A.N f
    obtain ⟨pos, l⟩ := max_le_iff.mp h
    let D : A.Hilltop f := ⟨K, k, pos, fun v e => g v (l.trans e)⟩
    obtain ⟨p⟩ := D.ports
    exact ⟨D.tower p, D.solid p⟩

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
