module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Meter
public import OAI.NumberTheory.Langlands.WeightMonodromy.Echo.EchoAPI
public import OAI.Analysis.Langlands.Square.Measure

/-!
# Echo calculus on the ideal meter

Interface: in addition to `Echo.API B.geo`, assume `Echo.MeterAPI B`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open EN MT Analysis.Langlands.Square
open scoped MeasureTheory

namespace Echo

variable {R : Type} [AddCommGroup R] {B : Bank}

/-- Model laws for an echo. -/
structure Heard (m : Model B) (P : Echo B.geo R) : Prop where
  sup {P' f} : m.Ear (P ⊔ P') f ↔ m.Ear P f ∧ m.Ear P' f
  const (c : R) : m.Ear P (fun _ => c)
  add {f g} : m.Ear P f → m.Ear P g → m.Ear P (fun i => f i + g i)
  sub {f g} : m.Ear P f → m.Ear P g → m.Ear P (fun i => f i - g i)

/-- Laws for an angularly localized echo. -/
structure LitFacts (B : Bank) (P : Echo B.geo R) (s : Cut) (h : ℝ) : Prop where
  bound : P.Bound h
  pull {S : Type} [AddCommGroup S] (p : S →+ R) : Lit B (P.pull p) s h
  up {s' h'} : MeasurableSet s' → s ≤ᵐ[ω] s' → h ≤ h' → Lit B P s' h'
  disjoint {P' s' h'} : Lit B P' s' h' → s ≤ᵐ[ω] (s'ᶜ : Cut) →
    ∀ δ, (P ⊔ P').fee δ = P.fee δ + P'.fee δ
  overlay {Q : Type} [AddCommGroup Q] [Finite Q]
    {p : R →+ Q} : P.Fits p → ∀ {t : ℝ}, 0 ≤ t → ∀ δ,
    (P ⊔ lamp B p s t).fee δ =
      (lamp B p s t).fee δ + (P.fee δ - (P.trim t).fee δ)

/-- Laws for the shutter at a finite precision. -/
structure LampFacts (B : Bank) {Q : Type} [AddCommGroup Q] [Finite Q]
    (p : R →+ Q) (s : Cut) (h : ℝ) : Prop where
  rep : Function.Surjective p → (lamp B p s h).Rep p (B.screen (labOf Q) s h)
  lit {P} : P ≤ lamp B p s h → Lit B P s h
  fee : Function.Surjective p → ∀ δ, (lamp B p s h).fee δ =
    Real.log (Nat.card Q) * ω.real s * (h + δ * h^2)
  tap : s = Set.univ → lamp B p s h = Echo.tap B.geo p h

/-- Interface. -/
class MeterAPI (B : Bank) : Prop where
  heard {X : Type} [AddCommGroup X] (m : Model B) (P : Echo B.geo X) : Heard m P
  lit {X : Type} [AddCommGroup X] {P : Echo B.geo X} {s : Cut} {h : ℝ} :
    Lit B P s h → LitFacts B P s h
  lamp_ok {X : Type} [AddCommGroup X] {Q : Type} [AddCommGroup Q] [Finite Q]
    (p : X →+ Q) {s : Cut} {h : ℝ} : MeasurableSet s → 0 ≤ h → LampFacts B p s h
  bot {X : Type} [AddCommGroup X] {m : Model B} {f : Ω → X} :
    m.Tap (fun _ => 0) f → m.Ear ⊥ f
  test_iff {X : Type} [AddCommGroup X] {m : Model B} {f : Ω → X}
    {Q : Type} [AddCommGroup Q] [Finite Q] {p : X →+ Q} {e} :
    m.Tap (fun _ => 0) f → (m.Ear (test p e) f ↔ m.Read e (fun i => p (f i)))
  low {X : Type} {f : Ω → X} {S} (m : Model B) :
    Uses S f → m.Tap (fun _ => 0) f

export MeterAPI (heard)

variable {P P' : Echo B.geo R} {s : Cut} {h : ℝ} [MeterAPI B]
variable {Q : Type} [AddCommGroup Q] [Finite Q] {p : R →+ Q}

lemma lamp_facts (B : Bank) [MeterAPI B] (p : R →+ Q) (hs : MeasurableSet s) (hh : 0 ≤ h) :
    LampFacts B p s h := MeterAPI.lamp_ok p hs hh

lemma Lit.facts (l : Lit B P s h) : LitFacts B P s h := MeterAPI.lit l

lemma lit_lamp (B : Bank) [MeterAPI B] (p : R →+ Q) (hs : MeasurableSet s) (hh : 0 ≤ h) :
    Lit B (lamp B p s h) s h :=
  (lamp_facts B p hs hh).lit le_rfl

lemma Lit.up {s' : Cut} {h' : ℝ} (l : Lit B P s h)
    (hs' : MeasurableSet s') (hs : s ≤ᵐ[ω] s') (hh : h ≤ h') :
    Lit B P s' h' := l.facts.up hs' hs hh

lemma Lit.up_h {h' : ℝ} (l : Lit B P s h) (hh : h ≤ h') : Lit B P s h' :=
  l.up l.meas Filter.EventuallyLE.rfl hh

variable [API B.geo]

lemma Lit.down (l : Lit B P s h) (le : P' ≤ P) : Lit B P' s h :=
  (lamp_facts B _ l.meas l.nonneg).lit (le.trans (l.le_lamp P.display_rep.fits))

omit [MeterAPI B] in
lemma Lit.sup (l : Lit B P s h) (l' : Lit B P' s h) : Lit B (P ⊔ P') s h :=
  ⟨l.meas,l.nonneg, fun f => sup_le
    (l.le_lamp (f.down le_sup_left)) (l'.le_lamp (f.down le_sup_right))⟩

lemma Bound.lit_univ (b : P.Bound h) : Lit B P Set.univ h :=
  ⟨.univ,b.1,fun f => by rw [(lamp_facts B _ .univ b.1).tap rfl]; exact f.le_tap b⟩

end Echo

namespace MT.Model
variable {R : Type} [AddCommGroup R] {B : Bank} [Echo.MeterAPI B]
variable {P P' : Echo B.geo R} {m : Model B} {f g : Ω → R}
variable {Q : Type} [AddCommGroup Q] [Finite Q] {p : R →+ Q} {e : Probe B Q}

lemma ear_bot :
    m.Ear ⊥ f ↔ m.Tap (fun _ => 0) f := ⟨Ear.low,Echo.MeterAPI.bot⟩

lemma ear_test (hf : m.Tap (fun _ => 0) f) :
    m.Ear (Echo.test p e) f ↔ m.Read e (fun i => p (f i)) :=
  Echo.MeterAPI.test_iff hf

lemma ear_rep (r : P.Rep p e) (hf : m.Tap (fun _ => 0) f) :
    m.Ear P f ↔ m.Read e (fun i => p (f i)) := by
  rw [← r.eqn, ear_test hf]

lemma Ear.read (x : m.Ear P f) (r : P.Rep p e) :
    m.Read e (fun i => p (f i)) :=
  (ear_rep r x.low).mp x

lemma ear_const (m : Model B) (P : Echo B.geo R) (c : R) :
    m.Ear P (fun _ => c) := (Echo.heard m P).const c

lemma ear_sup :
    m.Ear (P ⊔ P') f ↔ m.Ear P f ∧ m.Ear P' f := (Echo.heard m P).sup

lemma Ear.sup (x : m.Ear P f) (y : m.Ear P' f) : m.Ear (P ⊔ P') f :=
  ear_sup.mpr ⟨x,y⟩

lemma Ear.mono (x : m.Ear P f) (le : P' ≤ P) : m.Ear P' f :=
  (ear_sup.mp (show m.Ear (P' ⊔ P) f by rwa [sup_eq_right.mpr le])).1

lemma Ear.add (x : m.Ear P f) (y : m.Ear P g) :
    m.Ear P (fun i => f i + g i) := (Echo.heard m P).add x y

lemma Ear.sub (x : m.Ear P f) (y : m.Ear P g) :
    m.Ear P (fun i => f i - g i) := (Echo.heard m P).sub x y

lemma ear_finset_sup {ι : Type*} (s : Finset ι) (P : ι → Echo B.geo R)
    (hf : m.Tap (fun _ => 0) f) :
    m.Ear (s.sup P) f ↔ ∀ i ∈ s, m.Ear (P i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ear_bot, hf]
  | insert _ _ _ ih =>
    rw [Finset.sup_insert, ear_sup, Finset.forall_mem_insert, ih]

lemma ear_lamp {s : Cut} {t : ℝ} (hf : m.Tap (fun _ => 0) f) :
    m.Ear (Echo.lamp B p s t) f ↔ m.Read (B.screen (labOf Q) s t) (fun i => p (f i)) :=
  ear_test hf

lemma ear_tap {t : ℝ} (hf : m.Tap (fun _ => 0) f) :
    m.Ear (Echo.tap B.geo p t) f ↔
    m.Read (Em.c B.geo (labOf Q) t) (fun i => p (f i)) :=
  ear_test hf

variable [Echo.API B.geo] {S : Type} [AddCommGroup S]

lemma ear_pull {a : R →+ S} {W : Echo B.geo S} (hf : m.Tap (fun _ => 0) f) :
    m.Ear (W.pull a) f ↔ m.Ear W (fun i => a (f i)) := by
  have hh := (ear_test (p := W.display.map.comp a) (e := W.display.e) hf)
  rw [← Echo.pull_test, W.display_rep.eqn] at hh
  rw [ear_rep W.display_rep (hf.map a)]
  exact hh

lemma Ear.map {a : R →+ S} {W : Echo B.geo S} (x : m.Ear P f) (h : W.pull a ≤ P) :
    m.Ear W (fun i => a (f i)) :=
  (ear_pull x.low).mp (x.mono h)

lemma Glow.ear {s : Cut} {h : ℝ} (g : m.Glow s h f) (l : Echo.Lit B P s h) :
    m.Ear P f :=
  ((ear_lamp g.low).mpr (g.read _)).mono (l.le_lamp P.display_rep.fits)

lemma ear_of_patch {s : Cut} {h : ℝ}
    (hf : m.Tap (fun _ => 0) f) (t : m.Tap (patch s h) f)
    (l : Echo.Lit B P s h) : m.Ear P f :=
  Glow.ear (s := s) (h := h) ⟨hf, fun {Q} _ _ p => t.read (labOf Q) p⟩ l

lemma TypeOn.ear {s : Cut} {h : ℝ} (hf : m.TypeOn s f)
    (l : Echo.Lit B P sᶜ h) : m.Ear P f := by
  have h0 := hf 0 le_rfl
  rw [show patch sᶜ 0 = fun _ => 0 by ext; simp [patch]] at h0
  exact ear_of_patch h0 (hf _ l.nonneg) l

lemma ear_of_tap {h : ℝ}
    (hf : m.Tap (fun _ => 0) f) (t : m.Tap (fun _ => h) f)
    (b : P.Bound h) : m.Ear P f :=
  ear_of_patch hf (by simpa [patch] using t) b.lit_univ

lemma Hot.ear (t : m.Hot f) (P : Echo B.geo R) : m.Ear P f := by
  obtain ⟨h,b⟩ := (Echo.facts P).bound
  exact ear_of_tap (t 0) (t h) b

end MT.Model

end OAI.NumberTheory.Langlands.WeightMonodromy
