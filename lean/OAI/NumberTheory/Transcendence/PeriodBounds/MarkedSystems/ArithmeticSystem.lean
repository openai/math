module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedBase
public import OAI.NumberTheory.Transcendence.Curves.Paths.EtalePathMap
public import Mathlib.Topology.Instances.Matrix
import OAI.NumberTheory.Transcendence.Geo.An.EtaleStep

/-!
# Arithmetic transport in a marking

Over an affine base (Hall), `ArithmeticSystem` records an arithmetic p-adic
local system and rational Betti form, in a Betti marking on the universal
cover. We give some API, including functoriality under maps of bases.

Uses/adapts the corresponding material in IteratedPeriods (e.g. the étale constructions, OAI.NumberTheory.Transcendence.Curves.Paths,
OAI.NumberTheory.Transcendence.PeriodSystems.Level). Ports with changes: `mapEtalePath_comp_of_eq` (`send_send` from
OAI.NumberTheory.Transcendence.PeriodSystems/System/Seedling), `mapEtalePath_id_of_eq` (`send_id` from OAI.NumberTheory.Transcendence.PeriodSystems/Gnomon/Wire);
inline versions here to streamline dependencies.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence.Curves.Paths
open CategoryTheory

/-- For using the analytification map on paths. -/
lemma etaleAnFacts : EtaleAnFacts := EtaleAnFacts.assemblyStep

attribute [local instance] etaleAnFacts

theorem mapEtalePath_comp_of_eq {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (i : X ⟶ Z) (h : i = f ≫ g)
    {a b : X.pt ℂ} {c d : Y.pt ℂ} {e k : Z.pt ℂ} (w : ComplexEtalePath a b)
    (p : f.pt a = c) (q : f.pt b = d) (r : g.pt c = e) (s : g.pt d = k)
    (t : i.pt a = e) (u : i.pt b = k) :
    mapEtalePath g r s (mapEtalePath f p q w) = mapEtalePath i t u w := by
  subst i c d
  refine eq_of_heq ((mapEtalePath_heq ..).trans (HEq.trans ?_ (mapEtalePath_heq ..).symm))
  change (EtSite.map g).sendPath ((EtSite.map f).sendPath w) ≍ _
  rw [← Geom.sendPath_comp]
  exact Geom.sendPath_heq (EtSite.map_comp f g).symm w

theorem mapEtalePath_id_of_eq {X : Scheme.{0}} {x y : X.pt ℂ} (i : X ⟶ X) (h : i = 𝟙 X)
    (e : i.pt x = x) (d : i.pt y = y) (w : ComplexEtalePath x y) :
    mapEtalePath i e d w = w := by
  subst i
  exact eq_of_heq ((mapEtalePath_heq _ _ _ _).trans
    ((Geom.sendPath_heq EtSite.map_id w).trans (heq_of_eq (Geom.sendPath_id w))))

namespace Hall

variable (H : Hall)

def seat : C(H.Pt, (Sp H.A).pt ℂ) :=
  ⟨fun x => Sp.pt x.toRingHom, Sp.continuous_pt fun _ => Sol.continuous_apply _⟩

abbrev port (x : H.Pt) : (Sp H.A).GeomPt := Arch.toGeomPt (H.seat x)

abbrev Route (x y : H.Pt) := OAI.NumberTheory.Transcendence.Curves.Paths.ComplexEtalePath (H.seat x) (H.seat y)

variable {x y : H.Pt}

/-- Analytic continuation on finite étale covers. -/
def sail (p : Path.Homotopic.Quotient x y) : H.Route x y :=
  Arch.path H.seat p

/-- A field embedding sending x to y. -/
def carrier (σ : ℂ →+* ℂ) (h : ∀ a, σ (x a) = y a) :
    EtEmbedding (H.port x) (H.port y) where
  hom := σ
  comm := by
    change Sp.map σ ≫ Sp.map x.toRingHom = Sp.map y.toRingHom
    rw [← Sp.map_comp]
    congr 1
    exact RingHom.ext h

def via (σ : ℂ →+* ℂ) (h : ∀ a, σ (x a) = y a) : H.Route x y :=
  (H.carrier σ h).path

/-- The identity, endpoints identified by a supplied equality. -/
def dock (e : x = y) : H.Route x y := H.via (.id ℂ) fun a => by cases e; rfl

variable {z : H.Pt}

lemma via_comp (τ σ : ℂ →+* ℂ) (h : ∀ a, σ (x a) = y a) (k : ∀ a, τ (y a) = z a) :
    H.via (τ.comp σ) (x := x) (y := z) (fun a => by rw [RingHom.comp_apply, h, k]) =
      (H.via σ h).trans (H.via τ k) :=
  EtEmbedding.comp_path (H.carrier σ h) (H.carrier τ k)

lemma via_id (h : ∀ a, RingHom.id ℂ (x a) = x a) :
    H.via (RingHom.id ℂ) h = .refl _ :=
  EtEmbedding.id_path

@[simp] lemma dock_rfl : H.dock (rfl : x = x) = .refl _ := H.via_id _

lemma dock_trans (e : x = y) (d : y = z) :
    H.dock (e.trans d) = (H.dock e).trans (H.dock d) := by
  cases e; cases d
  rw [dock_rfl, Site.FPath.refl_trans]

@[simp] lemma sail_refl : H.sail (.refl x) = .refl _ := Arch.path_refl _

lemma sail_trans (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    H.sail (p.trans q) = (H.sail p).trans (H.sail q) := Arch.path_trans _ _ _

end Hall

variable {H J K : Hall}

namespace Hom

variable (f : Hom H J)

abbrev spec : Sp H.A ⟶ Sp J.A := Sp.map f.ψ

lemma seat (x : H.Pt) : f.spec.pt (H.seat x) = J.seat (f.pt x) := by
  ext
  exact (Sp.map_comp x.toRingHom f.ψ).symm

lemma seatOfEq {x : H.Pt} {a : J.Pt} (e : f.pt x = a) :
    f.spec.pt (H.seat x) = J.seat a := e ▸ f.seat x

variable {x y : H.Pt} {a b : J.Pt}
  (e : f.pt x = a) (d : f.pt y = b)

include e d

/-- Send an étale path, identifying endpoints by the given equations. -/
def send : H.Route x y → J.Route a b :=
  OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath f.spec (f.seatOfEq e) (f.seatOfEq d)

lemma continuous_send : Continuous (f.send e d) :=
  OAI.NumberTheory.Transcendence.Curves.Paths.continuous_mapEtalePath _ (f.seatOfEq e) (f.seatOfEq d)

lemma send_trans {z : H.Pt} {c : J.Pt} (k : f.pt z = c) (r : H.Route x y) (s : H.Route y z) :
    f.send e k (r.trans s) = (f.send e d r).trans (f.send d k s) :=
  OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath_trans ..

lemma send_via (σ : ℂ →+* ℂ) (h : ∀ t, σ (x t) = y t) :
    f.send e d (H.via σ h) = J.via σ (x := a) (y := b) (fun t => by
      rw [← e, ← d]; exact h _) :=
  OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath_embedding _ _ _ _ _ rfl

lemma send_dock (h : x = y) :
    f.send e d (H.dock h) = J.dock (by rw [← e, ← d, h]) :=
  f.send_via ..

lemma comp_send (g : Hom J K) {u v : K.Pt}
    (i : g.pt a = u) (j : g.pt b = v) (r : H.Route x y) :
    (g.comp f).send ((congrArg g.pt e).trans i) ((congrArg g.pt d).trans j) r =
      g.send i j (f.send e d r) :=
  (mapEtalePath_comp_of_eq _ _ _ (Sp.map_comp ..) _ _ _ _ _ _ _).symm

omit e d

@[simp] lemma id_send (r : H.Route x y) :
    (id H).send rfl rfl r = r :=
  mapEtalePath_id_of_eq _ (Sp.map_id ..) _ _ _

lemma send_sail (p : Path.Homotopic.Quotient x y) :
    f.send rfl rfl (H.sail p) = J.sail (p.map f.pt) :=
  (OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath_arch (i := J.seat.comp f.pt) _ (f.seat ·) p).trans
    (Arch.path_map ..).symm

end Hom

namespace Pass

variable (f : Pass H J) {x y : H.Mark}

/-- Send a route between locations to a route between locations of lifts. -/
def sendLift (x y : H.Mark) :
    H.Route (H.loc x) (H.loc y) → J.Route (J.loc (f.lift x)) (J.loc (f.lift y)) :=
  f.send (f.loc_lift x).symm (f.loc_lift y).symm

lemma sendLift_sail (p : Path.Homotopic.Quotient x y) :
    f.sendLift x y (H.sail (p.map H.loc)) =
      J.sail ((p.map f.lift).map J.loc) := by
  unfold Hall.sail
  rw [Arch.path_map, Arch.path_map, Arch.path_map]
  exact OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath_arch f.spec (g := H.seat.comp H.loc)
    (i := (J.seat.comp J.loc).comp f.lift)
    (fun z => f.seatOfEq (f.loc_lift z).symm) p

lemma comp_sendLift (g : Pass J K) (x y : H.Mark) (r : H.Route (H.loc x) (H.loc y)) :
    (g.comp f).sendLift x y r =
      g.sendLift (f.lift x) (f.lift y) (f.sendLift x y r) :=
  f.toHom.comp_send _ _ g.toHom _ _ _

lemma id_sendLift (x y : H.Mark) (r : H.Route (H.loc x) (H.loc y)) :
    (id H).sendLift x y r = r :=
  Hom.id_send _

lemma overlaps (e : H.loc x = H.loc y) : J.loc (f.lift x) = J.loc (f.lift y) := by
  rw [f.loc_lift, f.loc_lift, e]

end Pass

open GeneralLinearGroup

/-- Betti rational local system (marked upstairs), even with varying
coefficient field if needed: here the arithmetic transport is at p.

* `tr` maps coordinates in the marking `s` to those in `t`.
* `shift` does the same in rational Betti coordinates between two markings
  of the *same point*. Local constancy on overlap is forced by `sail`. -/
@[ext]
structure ArithmeticSystem (p : ℕ) [Fact p.Prime] (H : Hall) (n : Type) [DecidableEq n] [Fintype n] where
  tr (s t : H.Mark) : H.Route (H.loc s) (H.loc t) → GL n ℚ_[p]
  shift (s t : H.Mark) (e : H.loc s = H.loc t) : GL n ℚ
  continuous_tr (s t) : Continuous (tr s t)
  tr_trans (s t u) (r : H.Route (H.loc s) (H.loc t)) (r' : H.Route (H.loc t) (H.loc u)) :
     tr s u (r.trans r') = tr t u r' * tr s t r
  tr_sail (s t) (q : Path.Homotopic.Quotient s t) : tr s t (H.sail (q.map H.loc)) = 1
  tr_dock (s t) (e : H.loc s = H.loc t) :
    tr s t (H.dock e) = GeneralLinearGroup.map (algebraMap ℚ ℚ_[p]) (shift s t e)

namespace ArithmeticSystem

variable {p : ℕ} [Fact p.Prime] {n : Type} [DecidableEq n] [Fintype n]
variable (X : ArithmeticSystem p J n)

/-- In standard coordinates, arithmetic integrality. -/
def Integral : Prop :=
  ∀ s t r, ∃ g : GL n ℤ_[p], GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) g = X.tr s t r

/-- In standard coordinates, Betti integrality. -/
def BettiIntegral : Prop :=
  ∀ s t e, ∃ g : GL n ℤ, GeneralLinearGroup.map (algebraMap ℤ ℚ) g = X.shift s t e

@[simp] lemma tr_refl (s) : X.tr s s (.refl _) = 1 := by
  simpa using X.tr_sail s s (.refl _)

lemma tr_symm (s t) (r : J.Route (J.loc s) (J.loc t)) :
    X.tr t s r.symm = (X.tr s t r)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← X.tr_trans, Site.FPath.trans_symm, X.tr_refl])

def pull (f : Pass H J) : ArithmeticSystem p H n where
  tr s t r := X.tr (f.lift s) (f.lift t) (f.sendLift s t r)
  shift s t e := X.shift (f.lift s) (f.lift t) (f.overlaps e)
  continuous_tr s t := (X.continuous_tr _ _).comp
    (f.continuous_send (f.loc_lift s).symm (f.loc_lift t).symm)
  tr_trans s t u r r' := by
    unfold Pass.sendLift
    rw [f.send_trans _ (f.loc_lift t).symm, X.tr_trans]
  tr_sail s t q := by rw [f.sendLift_sail, X.tr_sail]
  tr_dock s t e := by
    unfold Pass.sendLift
    rw [f.send_dock, X.tr_dock]

@[simp] lemma pull_tr (f : Pass H J) (s t) (r) :
    (X.pull f).tr s t r = X.tr (f.lift s) (f.lift t) (f.sendLift s t r) := rfl

@[simp] lemma pull_shift (f : Pass H J) (s t) (e) :
    (X.pull f).shift s t e = X.shift (f.lift s) (f.lift t) (f.overlaps e) := rfl

@[simp] lemma pull_id : X.pull (.id _) = X := by
  apply ArithmeticSystem.ext
  · funext s t r
    refine (pull_tr ..).trans ?_
    rw [Pass.id_sendLift]
    rfl
  · funext s t e
    refine (pull_shift ..).trans ?_
    rfl

lemma pull_comp (g : Pass H J) (f : Pass K H) :
    X.pull (g.comp f) = (X.pull g).pull f := by
  apply ArithmeticSystem.ext
  · funext s t r
    simp only [pull_tr, Pass.comp_sendLift, Pass.comp_lift, ContinuousMap.comp_apply]
  · rfl

variable {X}

lemma Integral.pull (h : X.Integral) (f : Pass H J) : (X.pull f).Integral :=
  fun s t r => h _ _ (f.sendLift s t r)

lemma BettiIntegral.pull (h : X.BettiIntegral) (f : Pass H J) :
    (X.pull f).BettiIntegral :=
  fun _ _ e => h _ _ (f.overlaps e)

variable (X)

-- Cf the étale constructions for iterated periods
private lemma inj : Function.Injective
    (GeneralLinearGroup.map (n := n) (algebraMap ℚ ℚ_[p])) :=
  Units.map_injective (Matrix.map_injective (algebraMap ℚ ℚ_[p]).injective)

@[simp] lemma shift_rfl (s) : X.shift s s rfl = 1 :=
  inj (p := p) (by rw [← X.tr_dock, Hall.dock_rfl, X.tr_refl, map_one])

lemma shift_trans (s t u) (e : J.loc s = J.loc t) (d : J.loc t = J.loc u) :
    X.shift s u (e.trans d) = X.shift t u d * X.shift s t e := by
  apply inj (p := p)
  rw [map_mul, ← X.tr_dock, ← X.tr_dock, ← X.tr_dock, J.dock_trans e d, X.tr_trans]

end ArithmeticSystem

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
