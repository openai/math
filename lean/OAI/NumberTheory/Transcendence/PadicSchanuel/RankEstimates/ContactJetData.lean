module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.InterpolationInput
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalJets.JetSpecialization

/-!
# Jet data for polynomial contact

Contact data include coordinate jets, parameter jets, and the jets of a
polynomial arc. We also formulate the reduction of the data and their
discrepancies to a residue field.
-/

@[expose] public noncomputable section
open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open PolyAction LocalJets RZ OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Calibration MvPolynomial

abbrev CoordinateJet (r : FilteredTestSystem) (F : Type) [Field F] := Jet (Coord r.n) (r.R - 1) F
abbrev ParameterJet (r : FilteredTestSystem) (F : Type) [Field F] := Jet Unit (r.R - 1) F

structure ContactJetData (r : FilteredTestSystem) (F : Type) [Field F] where
  /-- Coordinates at a prototype center. -/
  x : Coord r.n → F
  t : F
  /-- Logarithms divided by τ. -/
  ℓ : ThetaLimit r.n → F
  τ : F
  /-- PolynomialContact jets. -/
  G : Fin r.w → CoordinateJet r F
  /-- The multiplier vanishing in the common case. -/
  m : ParameterJet r F
  /-- Jets of the arc. -/
  path : Coord r.n → ParameterJet r F
  /-- To match contact-restricted divided by multiplier. -/
  divide : Fin r.w → ParameterJet r F

variable {r : FilteredTestSystem}

def centeredCoordinateJet (r : FilteredTestSystem) (x : Coord r.n → ℂ) (j : Coord r.n) : CoordinateJet r ℂ :=
  Jet.expCoordinate _ tatePeriod x j

def centeredParameterJet (r : FilteredTestSystem) (t : ℂ) : ParameterJet r ℂ :=
  Jet.expCoordinate _ tatePeriod (fun _ => t) ()

/-- Use log-increment jets of the page polynomials. -/
def InterpolationInput.contactJetData (p : InterpolationInput r) (F : TorusCenters r.n) (arc : Bool) : ContactJetData r ℂ where
  x := F.x arc
  t := F.t arc
  ℓ := F.ℓ arc true arc
  τ := tatePeriod
  G j := aeval (centeredCoordinateJet r (F.x arc)) (p.f j)
  m := aeval (fun _ => centeredParameterJet r (F.t arc)) p.g ^ r.R
  path j := aeval (fun _ => centeredParameterJet r (F.t arc)) (p.path j)
  divide j := aeval (fun _ => centeredParameterJet r (F.t arc)) (p.divide j)

variable {F : Type} [Field F]

namespace ContactJetData

variable (c : ContactJetData r F)

def X [CharZero F] (j : Coord r.n) : CoordinateJet r F :=
  Jet.expCoordinate _ c.τ c.x j

def T [CharZero F] : ParameterJet r F :=
  Jet.expCoordinate _ c.τ (fun _ => c.t) ()

def N (arc : Bool) (j : r.Mons) : ParameterJet r F :=
  if arc then monoEval j.val c.path else 0

def q (arc : Bool) (j : Fin r.w × r.Mons) : ParameterJet r F :=
  c.divide j.1 * c.N arc j.2

lemma N_common (j) : c.N false j = 0 := rfl

lemma q_common (j) : c.q false j = 0 := by simp only [q, N_common, mul_zero]

end ContactJetData

/-- Log-increments along an arc. -/
structure ArcJet (r : FilteredTestSystem) (F : Type) [Field F] where
  W : Coord r.n → ParameterJet r F
  no_constant (j) : Jet.constant (W j) = 0

instance : Inhabited (ArcJet r F) := ⟨⟨fun _ => 0, fun _ => map_zero _⟩⟩

def ArcJet.along (b : ArcJet r F) : CoordinateJet r F →ₐ[F] ParameterJet r F :=
  Jet.subst b.W b.no_constant

namespace ContactJetData

variable (c : ContactJetData r F) (b : ArcJet r F)

def graph [CharZero F] (j : Fin r.n) :=
  c.τ • (b.W (.inl j) + algebraMap F _ (c.ℓ (.x (.inl j)))) -
    (b.along (c.X (.inr j)) - 1)

def marked [CharZero F] (j : Coord r.n) :=
  c.path j - b.along (c.X j)

def charge (j : Fin r.w) :=
  c.m * c.divide j - b.along (c.G j)

/-- ArithmeticArcs equations exact. -/
structure Match [CharZero F] : Prop where
  graph (j) : c.graph b j = 0
  marked (j) : c.marked b j = 0
  charge (j) : c.charge b j = 0

end ContactJetData

/-! ## Place reduction -/

variable {I : Type} {u : Ultrafilter I}

structure ContactJetData.Maps (p : Place (UltraGerm u ℂ) F) (c : I → ContactJetData r ℂ) (a : ContactJetData r F) : Prop where
  x (j) : MapsSeq p (fun i => (c i).x j) (a.x j)
  t : MapsSeq p (fun i => (c i).t) a.t
  ℓ (k) : MapsSeq p (fun i => (c i).ℓ k) (a.ℓ k)
  τ : MapsSeq p (fun i => (c i).τ) a.τ
  G (j) : MapsJetSeq p (fun i => (c i).G j) (a.G j)
  m : MapsJetSeq p (fun i => (c i).m) a.m
  path (j) : MapsJetSeq p (fun i => (c i).path j) (a.path j)
  divide (j) : MapsJetSeq p (fun i => (c i).divide j) (a.divide j)

def ArcJet.Maps (p : Place (UltraGerm u ℂ) F) (b : I → ArcJet r ℂ) (w : ArcJet r F) : Prop :=
  ∀ j, MapsJetSeq p (fun i => (b i).W j) (w.W j)

variable {p : Place (UltraGerm u ℂ) F} {b : I → ArcJet r ℂ} {w : ArcJet r F}

lemma ArcJet.Maps.along (h : ArcJet.Maps p b w) {x : I → CoordinateJet r ℂ} {a : CoordinateJet r F}
    (hx : MapsJetSeq p x a) :
    MapsJetSeq p (fun i => (b i).along (x i)) (w.along a) :=
  hx.subst h (fun i => (b i).no_constant) w.no_constant

lemma mono_maps {σ κ : Type*} [Finite σ] {m : ℕ} {x : I → κ → Jet σ m ℂ} {y : κ → Jet σ m F}
    (h : ∀ j, MapsJetSeq p (fun i => x i j) (y j)) (d : κ →₀ ℕ) :
    MapsJetSeq p (fun i => monoEval d (x i)) (monoEval d y) := by
  obtain ⟨X, rfl, rfl⟩ := MapsJetSeq.lift_family h
  simpa only [map_monoEval] using maps_jetResidue p (monoEval d X)

namespace ContactJetData.Maps

variable {c : I → ContactJetData r ℂ} {a : ContactJetData r F} (h : Maps p c a)
include h

lemma X [CharZero F] (j) : MapsJetSeq p (fun i => (c i).X j) (a.X j) :=
  MapsJetSeq.expCoordinate h.τ h.x _ j

lemma T [CharZero F] : MapsJetSeq p (fun i => (c i).T) a.T :=
  MapsJetSeq.expCoordinate h.τ (fun _ => h.t) _ ()

lemma N (arc j) : MapsJetSeq p (fun i => (c i).N arc j) (a.N arc j) := by
  cases arc
  · simp only [N_common]
    exact .zero
  · exact mono_maps h.path j.val

lemma q (arc j) : MapsJetSeq p (fun i => (c i).q arc j) (a.q arc j) :=
  (h.divide j.1).mul (h.N arc j.2)

lemma graph [CharZero F] (hw : ArcJet.Maps p b w) (j) :
    MapsJetSeq p (fun i => (c i).graph (b i) j) (a.graph w j) :=
  (((hw _).add (.scalar (h.ℓ _))).smul h.τ).sub ((hw.along (h.X _)).sub .one)

lemma marked [CharZero F] (hw : ArcJet.Maps p b w) (j) :
    MapsJetSeq p (fun i => (c i).marked (b i) j) (a.marked w j) :=
  (h.path j).sub (hw.along (h.X j))

lemma charge (hw : ArcJet.Maps p b w) (j) :
    MapsJetSeq p (fun i => (c i).charge (b i) j) (a.charge w j) :=
  (h.m.mul (h.divide j)).sub (hw.along (h.G j))

end ContactJetData.Maps

/-! ## Formulas on the page -/

namespace InterpolationInput

variable (p : InterpolationInput r) (F : TorusCenters r.n)

lemma vanishing (h : aeval (fun _ => F.t false) p.g = 0) : (p.contactJetData F false).m = 0 := by
  let T (_ : Unit) := centeredParameterJet r (F.t false)
  have e : Jet.constant (aeval T p.g) = aeval (fun j => Jet.constant (T j)) p.g :=
    comp_aeval_apply T (Jet.constant.restrictScalars ℤ) p.g
  have he : Jet.constant (aeval T p.g) = 0 := by
    rw [e]
    simpa only [T, centeredParameterJet, Jet.constant_expCoordinate] using h
  change aeval T p.g ^ r.R = 0
  simpa only [Nat.sub_add_cancel r.R_pos] using Jet.pow_eq_zero he

lemma graph_eq (b : ArcJet r ℂ) (j) :
    (p.contactJetData F true).graph b j =
      (tatePeriod • b.W (.inl j) + algebraMap ℂ _ (Complex.log (F.x true (.inl j)))) -
        (b.along ((p.contactJetData F true).X (.inr j)) - 1) := by
  unfold ContactJetData.graph
  have e : (p.contactJetData F true).τ * (p.contactJetData F true).ℓ (.x (.inl j)) =
      Complex.log (F.x true (.inl j)) :=
    mul_div_cancel₀ _ tatePeriod_ne_zero
  rw [smul_add, ← e, map_mul, ← Algebra.smul_def]
  rfl

lemma along_X (b : ArcJet r ℂ) (j) :
    b.along ((p.contactJetData F true).X j) =
      F.x true j • IsNilpotent.exp (tatePeriod • b.W j) := by
  rw [ContactJetData.X, Jet.algHom_expCoordinate, ArcJet.along, Jet.subst_X]
  rfl

lemma along_G (b : ArcJet r ℂ) (j) :
    b.along ((p.contactJetData F true).G j) =
      aeval (fun k => b.along ((p.contactJetData F true).X k)) (p.f j) :=
  comp_aeval_apply _ (b.along.restrictScalars ℤ) (p.f j)

end InterpolationInput

namespace ContactJetData.Match

variable [CharZero F] {c : ContactJetData r F} {b : ArcJet r F}

lemma N (h : c.Match b) (j) :
    c.N true j = b.along (monoEval j.val c.X) := by
  have e : c.path = fun i => b.along (c.X i) :=
    funext fun i => sub_eq_zero.mp (h.marked i)
  simp only [ContactJetData.N, map_monoEval, e, ↓reduceIte]

lemma q (h : c.Match b) (j) :
    c.m * c.q true j = b.along (c.G j.1 * monoEval j.2.val c.X) := by
  have e : c.m * c.divide j.1 = b.along (c.G j.1) :=
    sub_eq_zero.mp (h.charge j.1)
  rw [ContactJetData.q, ← mul_assoc, e, h.N, map_mul]

end ContactJetData.Match

namespace InterpolationInput
variable (p : InterpolationInput r) (F : TorusCenters r.n)

lemma cue_N (j) :
    (p.contactJetData F true).N true j = aeval (fun _ => (p.contactJetData F true).T) (p.N j) := by
  rw [N, map_monoEval]
  rfl

lemma cue_q (j) :
    (p.contactJetData F true).q true j = aeval (fun _ => (p.contactJetData F true).T) (p.q j) := by
  rw [ContactJetData.q, cue_N, q, map_mul]
  rfl

end InterpolationInput

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
