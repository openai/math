module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Audition
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Arrangement

/-!
# Extending comparison along lanes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory Sites Forms Via

variable {k : Type} [Field k] [Points k]
variable {ι ν μ : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]

namespace Canvas

open Songbook Shape Filter Topology
variable {C : Canvas k} {i j l : Timed}
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]


theorem reverb_comp {U : C.Scorebook} {L : C.Card}
    {f : i ⟶ j} {g : j ⟶ l} {k' : i ⟶ l} {τ : C.Co l ι} {ρ σ}
    (u : Echoes f ρ σ) (v : Echoes g τ ρ) (w : Echoes k' τ σ) (e : f ≫ g = k') x :
    reverb U L u (reverb U L v x) = reverb U L w x :=
  play_comp _ _ _ e x

def lo : Timed → Timed
  | ⟨right S⟩ => ⟨mid S⟩
  | ⟨mid S⟩ => ⟨mid S⟩
  | ⟨left⟩ => ⟨left⟩

def lifts (i : Timed) : lo i ⟶ i :=
  ⟨⟨by obtain ⟨(_|_|_)⟩ := i <;> simp [lo,ok]⟩,1⟩

theorem lo_bare : Bare (lo i).obj := by obtain ⟨(_|_|_)⟩ := i <;> trivial

def below (f : i ⟶ j) : lo i ⟶ lo j :=
  ⟨⟨by
    have h := f.base.ok
    obtain ⟨(_|_|_)⟩ := i <;> obtain ⟨(_|_|_)⟩ := j <;>
      first | exact h | cases h⟩, f.tag⟩

theorem below_square (f : i ⟶ j) :
    below f ≫ lifts j = lifts i ≫ f := by
  have e : (below f ≫ lifts j).tag = (lifts i ≫ f).tag := (one_mul _).trans (mul_one _).symm
  exact congrArg (fun t => (⟨(below f ≫ lifts j).base,t⟩ : lo i ⟶ j)) e

abbrev low (ρ : C.Co i ι) : C.Co (lo i) ι :=
  ρ.comp (C.send (lifts i).base.ok)
omit [Points k] in
theorem liftEcho (ρ : C.Co i ι) : Echoes (lifts i) ρ (low ρ) :=
  fun _ => rfl

omit [Points k] in
theorem interLow {ρ : C.Co i ι} {σ : C.Co i ν} {a} (h : ρ.Intertwines σ a) :
    (low ρ).Intertwines (low σ) a :=
  fun _ => h _

variable (U : C.Scorebook) (L : C.Card) (p : C.G.Z → H →L[ℂ] H)

abbrev lower (ρ : C.Co i ι) := reverb U L (liftEcho ρ)

/-- Lane comparison property. -/
structure Balanced (ρ : C.Co i ι) : Prop where
  bij : Function.Bijective (lower U L ρ)
  reflects x : Lines.Small (fun n => lower U L ρ (x n)) → Lines.Small x

section
variable {U L} {ρ : C.Co i ι} {σ : C.Co i ν}

theorem lower_via {a} (h : ρ.Intertwines σ a) (x) :
    lower U L σ (via h x) = via (interLow h) (lower U L ρ x) :=
  play_via ..

theorem snap {a b} (ha : ρ.Intertwines σ a) (hb : σ.Intertwines ρ b) (e : b*a = 1)
    (x : Sections U L ρ) :
    via hb (via ha x) = x := by
  have k : ρ.Intertwines ρ 1 := fun g => by simp
  rw [via_comp ha hb k e, via_one]

theorem Balanced.retract [HaveOmega k] (s : Balanced U L σ)
    {a b} (ha : ρ.Intertwines σ a) (hb : σ.Intertwines ρ b) (e : b*a = 1) :
    Balanced U L ρ := by
  refine ⟨⟨fun x y h => ?_,fun x => ?_⟩, fun x h => ?_⟩
  · have e' : via ha x = via ha y := s.bij.1 (by rw [lower_via, lower_via,h])
    rw [← snap ha hb e x, ← snap ha hb e y, e']
  · obtain ⟨y,k⟩ := s.bij.2 (via (interLow ha) x)
    exact ⟨via hb y, by rw [lower_via,k,snap _ _ e]⟩
  · have j : Lines.Small (fun n => via ha (x n)) :=
      s.reflects (fun n => via ha (x n)) (by rw [funext (fun n => lower_via ha (x n))]; exact small_via _ h)
    have u := small_via hb j
    simpa only [snap ha hb e] using u
theorem Balanced.bare (hi : Bare i.obj) : Balanced U L ρ := by
  have b (j : Timed) (τ : C.Co j ι) (h : Echoes (𝟙 j) τ τ) :
      Function.Bijective (reverb U L h) ∧
      ∀ x, Lines.Small (fun n => reverb U L h (x n)) → Lines.Small x := by
    have e : (reverb U L h : _ → _) = id := funext (play_id _)
    rw [e]
    exact ⟨Function.bijective_id, fun _ h => h⟩
  obtain ⟨(_|_|_)⟩ := i
  · exact ⟨(b _ ρ (liftEcho ρ)).1, (b _ ρ (liftEcho ρ)).2⟩
  · exact ⟨(b _ ρ (liftEcho ρ)).1, (b _ ρ (liftEcho ρ)).2⟩
  · cases hi
end

structure Rehearsal where
  forms {i : Timed} (hi : Bare i.obj) {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : C.Co i ι) :
    Sections U L ρ ≃ₗ[ℂ] Tones p ρ
  small {i : Timed} (hi : Bare i.obj) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : C.Co i ι} (x) :
    Lines.Small x ↔ Tendsto (fun n => (forms hi ρ (x n)).val) atTop (𝓝 0)
  via_rule {i : Timed} (hi : Bare i.obj) {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {ρ : C.Co i ι} {σ : C.Co i ν} {m} (h : ρ.Intertwines σ m) (x) :
    (forms hi σ (via h x)).val = mix m (forms hi ρ x).val
  pull_rule {i j : Timed} (hi : Bare i.obj) (hj : Bare j.obj) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : C.Co j ι} {σ}
    (f : i ⟶ j) (h : Echoes f ρ σ) (x) :
    (forms hi σ (reverb U L h x)).val = lines (p (f.tag,1)) (forms hj ρ x).val
variable {U L p}

namespace Rehearsal

variable (r : Rehearsal U L p)

def expanded (ρ : C.Co i ι) (h : Balanced U L ρ) :
    Sections U L ρ ≃ₗ[ℂ] Tones p ρ :=
  (((LinearEquiv.ofBijective _ h.bij).trans (r.forms lo_bare (low ρ))).trans
    (LinearEquiv.ofEq _ _ ((liftEcho ρ).tones)))

def audition [HaveOmega k]
    (b : ∀ {i : Timed} {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : C.Co i ι), Balanced U L ρ) :
    Audition U L p where
  forms ρ := r.expanded ρ (b ρ)
  small {i ι _ _ ρ} x :=
    (⟨small_play _, (b ρ).reflects x⟩ : Lines.Small x ↔ Lines.Small (fun n => lower U L ρ (x n))).trans
      (r.small lo_bare _)
  via_rule {i _ _ _ _ _ _ ρ σ _} h x := by
    change (r.forms lo_bare _ (lower U L σ (via h x))).val = _
    rw [lower_via, r.via_rule]; rfl
  pull_rule {i j _ _ _ ρ σ} f h x := by
    have c : Echoes (lifts i ≫ f) ρ (low σ) :=
      echoes_iff.mpr (fun g =>
        ((echoes_iff.mp (liftEcho σ)) g).trans (echoes_iff.mp h g))
    have d : Echoes (below f) (low ρ) (low σ) :=
      echoes_iff.mpr (fun g =>
        ((echoes_iff.mp c) g).trans ((echoes_iff.mp (liftEcho ρ)) g).symm)
    have e : lower U L σ (reverb U L h x) = reverb U L d (lower U L ρ x) :=
      (reverb_comp (liftEcho σ) h c rfl x).trans (reverb_comp d (liftEcho ρ) c (below_square f) x).symm
    change (r.forms lo_bare _ (lower U L σ (reverb U L h x))).val = _
    rw [e,r.pull_rule lo_bare lo_bare]; rfl


theorem audition_bare [HaveOmega k]
    (b : ∀ {i : Timed} {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : C.Co i ι), Balanced U L ρ)
    (hi : Bare i.obj) (ρ : C.Co i ι) x :
    (r.audition b).forms ρ x = r.forms hi ρ x := by
  obtain ⟨(_|_|_)⟩ := i
  · exact congrArg (r.forms hi ρ) (play_id _ x)
  · exact congrArg (r.forms hi ρ) (play_id _ x)
  · cases hi
end Rehearsal
end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
