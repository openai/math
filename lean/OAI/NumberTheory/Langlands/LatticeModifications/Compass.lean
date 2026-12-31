module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Login
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
public import OAI.NumberTheory.Langlands.LatticeModifications.TillLink
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Painting
public import OAI.NumberTheory.Langlands.LatticeModifications.Angle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Footing

@[expose] public noncomputable section

/-!
# Passage to a ticket
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Lab Probe

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false
namespace Welcome

variable {I D E ι κ : Type} {M : Machine I} {R : M.Revision}
    [AddCommGroup D] [AddCommGroup E]
    {B : Playbill M D ι} {C : Playbill (M.revise R) E κ} {φ : D →+ E}
    {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Stencil σ ι} {t : Stencil σ κ}
    {a : Abacus M D (Line ℚ d)} {b : Abacus (M.revise R) E (Line ℚ d)}
    {f : B.seeds.Map C.seeds} {L : Lab ι} {p : Route ι κ} {r : ℝ} {n k : ℕ}

def link (w : Welcome B C φ)
    (l : Slider B C φ f a b) (h : a.Valid B s 1 (.id _)) (g : b.Valid C t (r⁻¹) f)
    (u : B.Stocked n) (v : C.Stocked k)
    (cover : s.Covers L) (enters : s.route.Enters (orthant σ) B.test.cone)
    (route : ∀ x, t.route x = p (s.route x)) :
    TillLink B C f L p r where
  σ := σ
  d := d
  s := s
  t := t
  route := route
  covers := cover
  a := a
  b := b
  x := 1
  y := r⁻¹
  src := h
  tgt := g
  high := h.high u enters
  faired := by
    have z := w.slides l u.basic v.basic (h.loaded u.toSetup) (g.loaded v.toSetup)
    simpa using! Roll.Faired.along (x := 1) (y := r⁻¹) w.login.scales one_pos z

end Welcome

variable {σ ι κ : Type} [Finite σ]

lemma matching_route [Finite ι] (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ))
    {s : Stencil σ ι} {t : Stencil σ κ}
    (o : f s.origin = t.origin) (c : ∀ x, f (s.dir x) = t.dir x)
    (w) :
    t.route w = (Route.ofRat f) (s.route w) := by
  have m : f.comp s.mat = t.mat := by
    let := Fintype.ofFinite σ
    apply LinearMap.ext
    intro z
    rw [← Euler.map_axis_expansion, ← Euler.map_axis_expansion t.mat]
    simp [c]
  rw [Stencil.route_apply,Stencil.route_apply, ← m, ← o,Route.ofRat_apply,map_sub]
  congr 1
  · exact congrArg (fun p => (p : Route _ _) w) (Route.ofRat_comp ..)
  · simp

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Painting

open PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {T : Theme I}
    {D E ι κ : Type} [AddCommGroup D] [AddCommGroup E]
    {x : Years K T} {U : UFrame I} {F G : Face} {m n : T.Records}

lemma skid {p : x.Painting U F m D ι} (h : p.bill.Setup) (q : x.Painting U G n E κ)
    (i : (x.stage U).Includes F m G n) (φ : D →+ E) (eff) :
    Playbill.Skid (M := x.machine m) (R := (x.machine n).R) p.bill q.bill φ (p.slide q i φ eff) :=
  Playbill.skid φ h i.slated _ (fun _ => rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Painting

/-!
# Routing a family of rays
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Wall Supply Lab

variable {I D E ι σ : Type} [AddCommGroup D] [AddCommGroup E]

def compass (h : Heading D ι) (θ : σ → ℚ →+ Entry I D) : Stencil σ ι where
  origin := h.label 0 0
  dir i := h.lab (θ i 1)

/-- Reading the same rays in the second tester. -/
def forward (φ : D →+ E) (θ : ℚ →+ Entry I D) : ℚ →+ Entry I E :=
  (Entry.relabel φ).comp θ

lemma forward_path (φ : D →+ E) (w : Qty) :
    forward (I := I) φ w.path = w.path :=
  AddMonoidHom.ext fun _ => Entry.ext rfl rfl (map_zero φ)

lemma forward_rate [Module ℚ D] [Module ℚ E]
    (φ : D →+ E) (w : Qty) (a : D) :
    forward (I := I) φ (rate w a) = rate w (φ a) :=
  AddMonoidHom.ext fun _ => Entry.ext rfl rfl (map_rat_smul φ _ _)

variable {F G : Face} {R R' : Roster} {S : Wall.Shape R} {S' : Wall.Shape R'}
    (P : Counter S F) (Q : Counter S' G)

/-- The standard rays for a counter. -/
def spokes (I : Type) (P : Counter S F)
    (v : P.footing.Ray) : ℚ →+ Entry I P.Yaw :=
  rate (P.ledger.width v.1) (P.ledger.yaw v.1)

lemma at_spokes :
    compass P.ledger.heading (spokes I P) = P.footing.stencil := by
  refine Stencil.ext P.ledger.label_zero (funext fun v => ?_)
  change P.ledger.label (1 • _) (1 • _) = _
  rw [one_smul,one_smul,Ledger.label_self]; rfl

structure Spans [Finite σ] (s : Stencil σ ι) (K L : Lab ι) : Prop where
  covers : s.Covers K
  enters : s.route.Enters (orthant σ) L

lemma spans_spokes (p : P.Healthy) :
    Spans (compass P.ledger.heading (spokes I P)) P.footing.cone P.ledger.heading.cone := by
  rw [at_spokes]
  exact ⟨P.full_footing.stencil.covers, .of_maps (fun _ h =>
    p.tube_footing (P.full_footing.stencil.enters.maps h))⟩

lemma width_route [Finite σ] (θ : σ → ℚ →+ Entry I Idle) (z) :
    (compass P.ledger.heading (fun i => forward 0 (θ i))).route z =
    P.dir.old ((compass F.plainHead θ).route z) :=
  matching_route P.hor rfl (fun _ => rfl) _

variable {P Q}

lemma fee_route [Finite σ] {g : Counter.Map P Q} (l : g.Incl) (q : Q.Healthy)
    (θ : σ → ℚ →+ Entry I P.Yaw) (a : ∀ i, F.supports (θ i 1).width) (z) :
    (compass Q.ledger.heading (fun i => forward g.yaw.toAddMonoidHom (θ i))).route z =
    (l.good.deskHom q).route ((compass P.ledger.heading θ).route z) := by
  change _ = g.route ((compass P.ledger.heading θ).route z)
  rw [l.good.route_eq q]
  refine matching_route g.mat ?_ ?_ z
  swap; · exact fun i => l.mat_label q (a i) _
  change g.mat (P.ledger.label 0 0) = Q.ledger.label 0 0
  rw [Ledger.label_zero,Ledger.label_zero,map_zero]

lemma supports_spokes (v : P.footing.Ray) :
    F.supports (spokes I P v 1).width := by
  change F.supports ((1:ℚ) • _)
  rw [one_smul]
  exact P.ledger.supports_width _

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
