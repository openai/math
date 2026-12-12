module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.AlgebraicFrame
public import OAI.NumberTheory.Transcendence.Groups.RSys.StrictCompact
import OAI.NumberTheory.Transcendence.PeriodRelations.BlockSystems.Density
import OAI.NumberTheory.Transcendence.Geo.Gauge.Strict
import OAI.NumberTheory.Transcendence.Geo.Gauge.Relations

/-!
# Envelopes for the gauge group

In the crossing formula we can fix the reference generic group G
at any embedding; choose it minimal among all conjugates (also
across embeddings). For tuned generic L let A be its flight.

* The envelope B=A G A⁻¹ is rational algebraic by crossing
  with arbitrary automorphisms, so ConstructibleMaps stable.
* Right-hand gauge matrices thus belong to B, eventually.
* So the groups along L are eventually contained in B, hence
  equal to B by minimality.

Thus by compactness a Step choice of generic groups gives the
desired envelope on a whole model.

Assembly of `Marked.Spread`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open AlgebraicGeometry Matrix Filter
open ModelQ Groups ConstructibleMaps

variable {k : Type} [Field k] [CharZero k] {M : ModelQ k} {s : k →+* ℂ}
variable {n : Type} [DecidableEq n] [Fintype n]

namespace Template

variable (T : Template M n)

def atGen (s : k →+* ℂ) : Set (GL n ℂ) :=
  Set.range (T.gsys s M.inc).T

def MinGen (B : Set (GL n ℂ)) : Prop :=
  ∀ t : k →+* ℂ, T.atGen t ⊆ B → T.atGen t = B

def beta (s : k →+* ℂ) (A : GL n ℂ) : Set (GL n ℂ) :=
  (fun g => A⁻¹ * g * A) ⁻¹' T.atGen s

variable [CrossKit]

lemma beta_closed (s : k →+* ℂ) (A : GL n ℂ) : ZClosed (T.beta s A) := by
  have cl : ZClosed (T.atGen s) :=
    (isNori_strictSlots s).zClosed_range ((Core.sound T).nori s M.inc)
  exact cl.preimage (by fun_prop)

lemma exists_min :
    ∃ s, ∀ A, T.MinGen (T.beta s A) := by
  have := M.complex
  obtain ⟨⟨s,P⟩,min⟩ := exists_minimal_zClosed
    (fun p : (k →+* ℂ) × GL n ℂ => T.beta_closed p.1 p.2)
  refine ⟨s, fun A t h => h.antisymm ?_⟩
  let D := P * A⁻¹
  have key (g) : D⁻¹ * g * D ∈ T.beta s A ↔ g ∈ T.beta s P := by
    change A⁻¹ * (D⁻¹ * g * D) * A ∈ T.atGen s ↔ _
    rw [show A⁻¹ * (D⁻¹ * g * D) * A = P⁻¹ * g * P by unfold D; group]
    rfl

  have inc : T.beta s P ⊆ T.beta t D :=
    min (t,D) (fun g hg => (key g).mp (h hg))
  intro b
  obtain ⟨g,e⟩ : ∃ g, D⁻¹ * g * D = b := ⟨D * b * D⁻¹, by group⟩
  rw [← e]
  exact fun hg => inc ((key g).mp hg)

lemma gen_group (s : k →+* ℂ) :
    ∃ G : Subgroup (GL n ℂ), T.atGen s = G :=
  let ⟨G,_,_,h⟩ := (isNori_strictSlots s).subgroup ((Core.sound T).nori s M.inc)
  ⟨G,h.symm⟩

lemma flight_twist (L : TuneGen s) (σ : GalC) :
    (T.flight L.tune)⁻¹ * twist σ (T.flight L.tune) ∈ T.atGen s := by
  rw [twist_gl_eq_map]
  let d : Duo s := ⟨L,L.tune,fun _ _ _ => .of_forall fun _ => rfl,σ⟩
  exact ⟨_,T.crossing d⟩

lemma beta_stable [Rel n] [Discrete n] (L : TuneGen s) :
    Stable (T.beta s (T.flight L.tune)) := by
  apply BlockSystems.stable_closed_gl (T.beta_closed ..)
  let A := T.flight L.tune
  have defn : DefinedOver ℚ (T.atGen s) :=
    (isNori_strictSlots s).definedOver_range ((Core.sound T).nori s M.inc)
  intro σ hσ g hg
  change A⁻¹ * twist σ g * A ∈ T.atGen s
  have g' : twist σ (A⁻¹ * g * A) ∈ T.atGen s := defn σ hσ hg
  have a' : A⁻¹ * twist σ A ∈ T.atGen s := T.flight_twist L σ
  obtain ⟨G,e⟩ := T.gen_group s
  rw [e,twist_gl_eq_map] at a' g' ⊢
  rw [map_mul,map_mul,map_inv] at g'
  convert G.mul_mem (G.mul_mem a' g') (G.inv_mem a') using 1
  group
  rfl

lemma flight_ratio (L : TuneGen s) (R : Tune s) (h : Run.Match L.tune.toRun R.toRun) :
    (T.flight L.tune)⁻¹ * T.flight R ∈ T.atGen s :=
  ⟨_,T.crossing_id L R h⟩

lemma flight_mul (R : Tune s) :
    T.flight R = glim R.lens (fun i => T.response (R.visit M i)) * T.flight R.plain := by
  rw [flight_plain, ← mul_assoc]
  rfl

lemma response_lim (L : TuneGen s) (R : Tune s) (h : Run.Match L.tune.toRun R.toRun) :
    glim R.lens (fun i => T.response (R.visit M i)) ∈ T.beta s (T.flight L.tune) := by
  have hr := T.flight_ratio L R h
  have hp := T.flight_ratio L R.plain h
  rw [T.flight_mul R] at hr
  change _ ∈ T.atGen s
  obtain ⟨G,e⟩ := T.gen_group s
  rw [e] at hr hp ⊢
  convert G.mul_mem hr (G.inv_mem hp) using 1
  group
  rfl

lemma response_in (L : TuneGen s) (R : Tune s) (h : Run.Match L.tune.toRun R.toRun) :
    ∀ᶠ i in edge, T.response (R.visit M i) ∈ T.beta s (T.flight L.tune) := by
  let := plain n
  exact ((tracks_glim R.lens _).map₂ (.constant _ _ (T.beta_stable L))
    (· ∈ ·)).target.mp (T.response_lim L R h)

lemma left_in (L : TuneGen s) :
    ∀ᶠ i in edge, T.atGen (L.t i) ⊆ T.beta s (T.flight L.tune) := by
  let P i (g : Gauge (L.t i)) :=
    (T.gsys (L.t i) M.inc).T g ∈ T.beta s (T.flight L.tune)
  choose g hg using fun i => show ∃ g, P i g → ∀ x, P i x from by
    by_cases h : ∀ x, P i x
    · exact ⟨1,fun _ => h⟩
    · obtain ⟨x,hx⟩ := not_forall.mp h
      exact ⟨x,fun h => (hx h).elim⟩
  let R : Tune s := {
    visit := fun N i => Visit.of (L.t i) N.inc (g i)
    compat := fun _ => .of_forall fun _ => rfl
    lens := L.lens
    aligns := L.aligns }
  have ok : ∀ᶠ i in edge, P i (g i) :=
    T.response_in L R (fun _ _ _ => .of_forall fun _ => rfl)
  filter_upwards [ok] with i hi
  rintro _ ⟨x,rfl⟩
  exact hg i hi x

lemma envelope :
    ∃ (N : ModelQ k) (e : M ≤ N) (G : (Sp N).pt ℂ → Set (GL n ℂ)), Tame.Step G ∧
      (∀ v : Visit N, T.response (v.res e) ∈ G v.pt) ∧
      (∀ t : k →+* ℂ, T.atGen t = G (N.point t)) := by
  obtain ⟨s,ms⟩ := T.exists_min
  let P (t : k →+* ℂ) (v : Visit M) :=
    T.response v ∈ T.atGen t ∧ T.MinGen (T.atGen t)
  obtain ⟨N,e,f,st,h⟩ := TuneGen.compact s P (by
    intro L R hr
    filter_upwards [T.left_in L,T.response_in L R hr] with i hi gi
    dsimp only [P]
    rw [ms _ _ hi]
    exact ⟨gi,ms _⟩)
  refine ⟨N,e,_,st.map T.atGen,fun v => (h v).1,fun t => ?_⟩
  apply (h (.generic N t)).2 t
  rintro _ ⟨g,rfl⟩
  exact (h (Visit.of t N.inc g)).1

end Template

theorem Spread.of_hypotheses [CrossKit] : Spread where
  frame := ModelQ.frame
  envelope M T := by
    obtain ⟨N,e,G,st,resp,gen⟩ := T.envelope
    refine ⟨N,e,_,st.map (Units.val '' ·),fun s => ?_, ?_⟩
    · change Units.val '' (G (N.point s)) = _
      rw [← gen,Template.atGen, ← Set.range_comp]
      rfl
    · rintro K _ s t _ ⟨g,rfl⟩
      exact ⟨_,resp (Visit.of s t g),rfl⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
