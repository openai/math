module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Fiber
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Calibration
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.CellModels
public import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Operations
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.BettiSpec
import OAI.NumberTheory.Transcendence.Geo.Deligne.CompareMaps

/-!
# Spreading Betti frames and soft resolutions

Over a sufficiently large model of a function field:

* rank is constant, Betti markings available;
* cohomology computed via smooth cells (soft resolutions);
* any algebraic frame is ordinary.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked

open AlgebraicGeometry CategoryTheory Module
open Cell Geo Tame Filter

/-- Input for spreading. -/
class SpreadKit : Prop extends Core, Tameness, Comparison, Frames.Existence,
  LogFam.EvalFacts, Refine.SmoothAffineResolution, OAI.NumberTheory.Transcendence.Spread.BasicFacts.{0}

theorem SpreadKit.of_hypotheses [Core] [Tameness] [Comparison] [Frames.Existence]
    [LogFam.EvalFacts] [Refine.SmoothAffineResolution] [OAI.NumberTheory.Transcendence.Spread.BasicFacts.{0}] :
    SpreadKit := { }

variable {A B : Type} [CommRing A] [CommRing B]
variable {k : Type} [Field k]

namespace Fiber
variable {X Y : Cell (SchFT A)} {t : A →+* B} (x : Fiber X t) (y : Fiber Y t)

lemma finrank_B (s : (Sp B).pt ℂ) (i : ℤ) :
    finrank ℚ (x.cell.HB s ℚ i) = finrank ℚ (X.HB ((Sp.map t).pt s) ℚ i) :=
  (x.cart.pullBEquiv ℚ i rfl).finrank_eq.symm

lemma pullB_bijective (s : (Sp B).pt ℂ) (i : ℤ) (f : X ⟶ Y) :
    Function.Bijective (pullB s ℚ i (x.map y f)) ↔
      Function.Bijective (pullB ((Sp.map t).pt s) ℚ i f) := by
  have sq : (pullB s ℚ i (x.map y f)) ∘ (y.π.pullB ℚ i rfl) =
      (x.π.pullB ℚ i (s := s) rfl) ∘ (pullB ((Sp.map t).pt s) ℚ i f) :=
    funext fun z => (x.comm y f).pullB _ _ _ _
  rw [← Function.Bijective.of_comp_iff _ (y.cart.bijective_pullB ℚ i (s := s) rfl), sq]
  exact (x.cart.bijective_pullB ℚ i rfl).of_comp_iff' _

variable {u : A →+* k}

lemma finrank_D [Frames.Existence] (x : Fiber X u) (s : k →+* ℂ) (i : ℤ) :
    finrank k (x.cell.HD i) = finrank ℚ (X.HB (Sp.pt (s.comp u)) ℚ i) := by
  obtain ⟨n,⟨r⟩⟩ := x.cell.exists_frames s i
  rw [← hol_pt_comp (rfl : s.comp u = _), ← x.finrank_B,
    finrank_eq_card_basis r.d, finrank_eq_card_basis r.b]

lemma pullD_bijective [Comparison] (x : Fiber X u) (y : Fiber Y u)
    (s : k →+* ℂ) (i : ℤ) (f : X ⟶ Y) :
    Function.Bijective (pullD i (x.map y f)) ↔
      Function.Bijective (pullB (Sp.pt (s.comp u)) ℚ i f) := by
  rw [← hol_pt_comp (rfl : s.comp u = _), pullD_bijective_iff s, pullB_bijective]

end Fiber

variable [CharZero k]
open ModelQ

namespace ModelQ
variable {M : ModelQ k} {X Y : Cell (SchFT M)}

theorem eventually_step [Tameness] {p : (Sp M).pt ℂ → Prop} (h : Step p)
    (hp : ∀ s : k →+* ℂ, p (Sp.pt (s.comp M.inc))) :
    ∀ᶠ N in atTop, ∀ e : M ≤ N, ∀ t : (Sp N).pt ℂ, p ((Sp.map (into e)).pt t) := by
  have gen : ∀ t : (Sp M).pt ℂ, Function.Injective t.toRingHom → p t := by
    intro t ht
    let s : k →+* ℂ := IsFractionRing.lift ht
    have eq : s.comp M.inc = t.toRingHom := RingHom.ext (IsFractionRing.lift_algebraMap ht)
    simpa only [eq, Sp.pt_toRingHom] using hp s
  obtain ⟨a,ha,hh⟩ := GenericTransfer.generic p (step_iff_sa.mp h) gen
  filter_upwards [eventually_unit a ha] with N hu e t
  apply hh
  have eq := hol_pt_comp (rfl : t.toRingHom.comp (into e) = _)
  rw [Sp.pt_toRingHom] at eq
  rw [eq, Sp.toRingHom_pt]
  exact ((hu e).map t.toRingHom).ne_zero

variable [SpreadKit]

theorem eventually_dim (x : Fiber X M.inc) (i : ℤ) :
    ∀ᶠ N in atTop, ∀ (e : M ≤ N) (x' : Fiber X (into e)) (t : (Sp N).pt ℂ),
      finrank ℚ (x'.cell.HB t ℚ i) = finrank k (x.cell.HD i) := by
  filter_upwards [eventually_step ((step_finrank X ℚ i).map (· = finrank k (x.cell.HD i)))
    (fun s => (x.finrank_D s i).symm)] with N h e x' t
  rw [x'.finrank_B]
  exact h e t

theorem eventually_BFrame (x : Fiber X M.inc) (i : ℤ) {n : Type} [Finite n]
    (h : finrank k (x.cell.HD i) = Nat.card n) :
    ∀ᶠ N in atTop, ∀ (e : M ≤ N) (x' : Fiber X (into e)),
      Nonempty (BFrame x'.cell i n) := by
  filter_upwards [eventually_dim x i] with _ h' e x'
  exact exists_BFrame _ _ _ fun t => (h' e x' t).trans h

theorem eventually_iso
    (x : Fiber X M.inc) (y : Fiber Y M.inc) (f : X ⟶ Y) (i : ℤ)
    (h : Function.Bijective (pullD i (x.map y f))) :
    ∀ᶠ N in atTop, ∀ (e : M ≤ N) (x' : Fiber X (into e)) (y' : Fiber Y (into e))
      (t : (Sp N).pt ℂ), Function.Bijective (pullB t ℚ i (x'.map y' f)) := by
  filter_upwards [eventually_step (step_bijective_pull f ℚ i)
    (fun s => (x.pullD_bijective y s i f).mp h)] with N h' e x' y' t
  exact (x'.pullB_bijective y' t i f).mpr (h' e t)

end ModelQ

def Resolvable (U : Cell (SchFT A)) (i : ℤ) : Prop :=
  ∃ c : DChart U i, Soft c.roof

namespace ModelQ

theorem eventually_resolvable [SpreadKit] {M : ModelQ k}
    (X : Cell (SchFT M)) (i : ℤ) :
    ∀ᶠ N in atTop, ∀ (e : M ≤ N) (x' : Fiber X (into e)), Resolvable x'.cell i := by
  have : Nonempty (ModelQ k) := ⟨M⟩
  let x := Fiber.std X M.inc
  obtain ⟨U,f,-,su,h⟩ := Refine.SmoothAffineResolution.resolve x.cell i
  obtain ⟨P,Y,y,rfl,sy⟩ := (Soft.spread su).exists
  obtain ⟨Q,a,b,hg⟩ := ((eventually_ge_atTop M).and ((eventually_ge_atTop P).and
    (spread_map y x f))).exists
  let X' := Fiber.std X (into a)
  let Y' := Fiber.std Y (into b)
  obtain ⟨g,eg⟩ := hg b a Y' X'
  have hz : Function.Bijective (pullD i f) :=
    (pullD_bijective_iff (Classical.choice M.complex) ..).mpr (h _ ℚ i le_rfl)
  filter_upwards [eventually_ge_atTop Q,
    eventually_iso (Y'.gen y) (X'.gen x) g i (by rwa [eg])] with N c hc e x'
  let xx := X'.lift x' (into c) rfl
  let yy := Fiber.std Y'.cell (into c)
  refine ⟨⟨yy.cell, yy.map xx g, ?_⟩, (sy.std _).std _⟩
  intro _ _ s _ v w
  exact (w.pullD_bijective v s ..).mpr (hc c yy xx _)

end ModelQ

namespace DFrame

variable {X Y : Cell (SchFT A)} {i : ℤ} {n : Type}
    {r : DFrame X i n} {f : Y ⟶ X} {η : n → Y.HN i}

lemma shown (r : DFrame X i n) : ∃ (Y : Cell (SchFT A)), ∃ f η, r.Shows (Y := Y) f η := by
  obtain ⟨c,η,h⟩ := r.lifted
  exact ⟨_, c.map, η, c.computes, h⟩

lemma Shows.restrict (h : r.Shows f η) {u : A →+* B} (x : Fiber X u) (y : Fiber Y u) :
    (r.restrict x).Shows (y.map x f) (fun j => y.π.pullN i (η j)) where
  computes s _ x' y' := by
    rw [← Fiber.comp_map]
    exact h.computes s _ _
  eqn s _ x' y' j := by
    rw [← Fiber.comp_map, ← Fiber.evalN_comp]
    exact h.eqn ..

lemma Shows.comp (h : r.Shows f η) (c : DChart Y i) :
    r.Shows (c.map ≫ f) (fun j => pullN i c.map (η j)) where
  computes s t x z := by
    let y := Fiber.std Y t
    rw [Fiber.map_comp _ y, pullD_comp]
    exact (c.computes s y z).comp (h.computes s x y)
  eqn s t x z j := by
    let y := Fiber.std Y t
    rw [Fiber.map_comp _ y, pullD_comp, LinearMap.comp_apply, h.eqn, Fiber.pullD_map_evalN]

lemma Ordinary.restrict (h : r.Ordinary) {u : A →+* B} (x : Fiber X u) :
    (r.restrict x).Ordinary := by
  obtain ⟨Y,hy,f,η,h⟩ := h
  exact ⟨_, Soft.std hy u, _, _, h.restrict x _⟩

lemma eventually_ordinary [SpreadKit] {M : ModelQ k} {U : Cell (SchFT M)}
    (r : DFrame U i n) :
    ∀ᶠ N in atTop, ∀ (e : M ≤ N) (x : Fiber U (into e)), (r.restrict x).Ordinary := by
  obtain ⟨Y,f,η,h⟩ := r.shown
  filter_upwards [eventually_resolvable Y i] with N h' e x
  obtain ⟨c,hc⟩ := h' e (Fiber.std _ _)
  exact ⟨_, hc, _, _, (h.restrict x _).comp c⟩

end DFrame

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
