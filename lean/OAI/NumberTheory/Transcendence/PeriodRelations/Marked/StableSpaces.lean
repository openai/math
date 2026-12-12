module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Envelope
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Specialization

/-!
# Spreading gauge-stable subspaces

If the Betti subspace assignment:

* generically (at a chosen embedding) defines a subsystem,
* has flowing dR counterpart,

then it defines subsystems *everywhere* and is stepwise,
after enlarging the model.

This gives spreading from any subsystem at generic point, since we
can always write dR columns over the function field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open AlgebraicGeometry Matrix Filter Module
open ModelQ Groups ConstructibleMaps

variable {k : Type} [Field k] [CharZero k] {s : k →+* ℂ}
variable {M : ModelQ k} {n : Type} [DecidableEq n] [Fintype n]

def actSub (g : GL n ℂ) (V : Space n) : Space n := glSub g V

instance [Rel n] [Discrete n] : Stable (actSub (n := n)) := by
  constructor
  intro l g hg V hv
  change Sync l (fun i => ((glSub (g i) (V i)) : Set (n → ℂ)))
  simp only [glSub_eq_comap]
  change Sync l (fun i => {x | (g i)⁻¹.val *ᵥ x ∈ V i})
  ac_sync

lemma Tracks.glSub [Rel n] [Discrete n]
    {l : Lens} {g : Stage → GL n ℂ} {G}
    {v : Stage → Space n} {V} (hg : Tracks l g G) (hv : Tracks l v V) :
    Tracks l (fun i => Groups.glSub (g i) (v i)) (Groups.glSub G V) :=
  hg.map₂ hv actSub (by infer_instance)

namespace Template

variable {T : Template M n} {V : Space n}

lemma glSub_eq (h : (T.gsys s M.inc).IsSub V) {A B : GL n ℂ}
    (g : A⁻¹ * B ∈ T.atGen s) :
    glSub B V = glSub A V := by
  obtain ⟨x,e⟩ := g
  rw [show B = A * _ from (congrArg (A * ·) e).trans (mul_inv_cancel_left A B) |>.symm,
    glSub_mul, ((GSys.isSub_iff.mp h).2 x).glSub_eq]

lemma define_glSub {K : Type} [Field K] [Algebra K ℂ]
    (h : (T.gsys s M.inc).IsSub V) (A : GL n ℂ)
    (ht : ∀ σ, Fixes σ K → A⁻¹ * twist σ A ∈ T.atGen s) :
    DefinedOver K (glSub A V : Set (n → ℂ)) := by
  refine definedOver_iff_twistSub.mpr (fun σ hσ => ?_)
  rw [twistSub_glSub,(GSys.isSub_iff.mp h).1.twistSub_eq (Fixes.rat σ)]
  exact glSub_eq h (ht σ hσ)

lemma defined_dR [Core] (h : (T.gsys s M.inc).IsSub V) :
    DefinedAt s (glSub (T.period (s.comp M.inc)) V) := by
  let := s.toAlgebra
  exact define_glSub h _ (fun σ hσ => ⟨_,(Core.sound T).jump _ _ _ hσ⟩)

variable [CrossKit]

lemma flight_defined (h : (T.gsys s M.inc).IsSub V) (L : TuneGen s) :
    DefinedOver ℚ (glSub (T.flight L.tune) V : Set (n → ℂ)) :=
  define_glSub h _ (fun σ _ => T.flight_twist L σ)

variable [Rel n] [Discrete n]
variable {b : Visit M → Space n}

lemma tracks_betti
    (h : Flows s (fun v => glSub (T.period v.c) (b v)))
    (R : Tune s) :
    Tracks R.lens (fun i => b (R.visit M i))
      (glSub (T.flight R.plain) (b (.generic M s))) := by
  have p := (tracks_glim R.lens (fun i => T.period (R.visit M i).c)).map (·⁻¹)
  have d := p.glSub (h R)
  simp only [← glSub_mul, inv_mul_cancel, glSub_one] at d
  rw [flight_plain]
  exact d

lemma paired_betti
    (hv : (T.gsys s M.inc).IsSub (b (.generic M s)))
    (h : Flows s (fun v => glSub (T.period v.c) (b v)))
    (L : TuneGen s) (R : Tune s) (hr : Run.Match L.tune.toRun R.toRun) :
    ∀ᶠ i in edge, b (R.visit M i) = glSub (T.flight L.tune) (b (.generic M s)) := by
  refine ((tracks_betti h R).eq_iff (.constant _ _
    (stable_space (flight_defined hv L)))).mp ?_
  exact glSub_eq hv (T.flight_ratio L R.plain hr)

theorem flag_step
    (hv : (T.gsys s M.inc).IsSub (b (.generic M s)))
    (h : Flows s (fun v => glSub (T.period v.c) (b v))) :
    ∀ᶠ N in atTop, ∀ e : M ≤ N,
      ∃ B : (Sp N).pt ℂ → Space n, Tame.Step B ∧
        ∀ v : Visit N, b (v.res e) = B v.pt ∧
          (T.gsys v.s (v.t.comp (into e))).IsSub (B v.pt) := by
  let B t := b (.generic M t)
  let P t (v : Visit M) :=
    b v = B t ∧ DefinedOver ℚ (B t : Set (n → ℂ)) ∧ glSub (T.response v) (B t) = B t
  obtain ⟨J,j,g,st,hg⟩ := TuneGen.compact s P (by
    intro L R hr
    filter_upwards [paired_betti hv h L L.tune (fun _ _ _ => .of_forall fun _ => rfl),
      paired_betti hv h L R hr, T.response_in L R hr] with i hi e r
    dsimp only [P]
    rw [show B (L.t i) = glSub _ _ from hi]
    refine ⟨e,flight_defined hv L,?_⟩
    rw [← glSub_mul]
    apply glSub_eq hv
    rw [← mul_assoc]
    exact r)
  filter_upwards [eventually_ge_atTop J] with N f _
  refine ⟨_,(st.map B).comp (Geo.SA.pt (Sp.map (into f))), ?_⟩
  intro v
  rw [← Visit.res_pt]
  have p := hg (v.res f)
  exact ⟨p.1, GSys.isSub_iff.mpr ⟨p.2.1, fun a =>
    matStable_iff_glSub.mpr (hg ((Visit.of v.s v.t a).res f)).2.2⟩⟩

/-- Spread any gauge subsystem, giving stepwise Betti subspaces
computing a flowing flag in dR coordinates. -/
theorem spread_flag (hv : (T.gsys s M.inc).IsSub V) :
    ∃ (N : ModelQ k) (e : M ≤ N) (B : (Sp N).pt ℂ → Space n), Tame.Step B ∧
      B (N.point s) = V ∧
      (∀ v : Visit N, (T.gsys v.s (v.t.comp (into e))).IsSub (B v.pt)) ∧
      Flows s (fun v : Visit N => glSub (T.period (v.res e).c) (B v.pt)) := by
  let := s.toAlgebra
  obtain ⟨C,-,hC⟩ := basis_defined (defined_dR hv) (Fintype.card_fin _).symm
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨P,p,D,rfl⟩ := ((eventually_ge_atTop M).and (eventually_matrix C)).exists
  let U := T.restrict (into p)
  have hr : T.Restricts (into p) U := T.restricts _
  let b (v : Visit P) := glSub (U.period v.c)⁻¹ (columns (D.map v.c))
  have gen : b (.generic P s) = V := by
    have h : columns (D.map (s.comp P.inc)) = _ := hC
    dsimp only [b,Visit.c,Visit.generic,Visit.of]
    rw [h,hr.period,RingHom.comp_assoc,inc_comp, ← glSub_mul, inv_mul_cancel, glSub_one]
  have sub : (U.gsys s P.inc).IsSub (b (.generic P s)) := by
    rw [gen,hr.gsys,inc_comp]; exact hv
  have fl : Flows s (fun v => glSub (U.period v.c) (b v)) := by
    simp only [b, ← glSub_mul, mul_inv_cancel, glSub_one]
    exact (Flows.matrix s D).map columns
  obtain ⟨N,e,g⟩ := ((eventually_ge_atTop P).and (flag_step sub fl)).exists
  obtain ⟨B,st,h⟩ := g e
  refine ⟨N,p.trans e,B,st,(h (.generic N s)).1.symm.trans gen,?_,?_⟩
  · intro v
    have z := (h v).2
    rw [hr.gsys] at z
    exact z
  · have z := fl.restrict e
    simp only [hr.period, fun v => (h v).1] at z
    exact z

end Template
end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
