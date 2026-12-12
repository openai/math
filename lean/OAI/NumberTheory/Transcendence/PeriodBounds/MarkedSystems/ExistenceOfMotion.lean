module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticMotion
public import OAI.NumberTheory.Transcendence.Geo.An.Etale

/-!
# Existence of local motion

Directly via the analytic-local isomorphism result.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Sheet

open AlgebraicGeometry OAI.NumberTheory.Transcendence.Analytic
open Filter Topology

variable {A : Type} [CommRing A] (S : Sheet A)

/-- Translation on the base of the étale map. -/
private def step (x : A →+* ℂ) (z : ℂ) : Polynomial S.R →+* ℂ :=
  Polynomial.eval₂RingHom ((x.comp S.ψ).comp Polynomial.C) (x S.s + z)

private lemma step_C (x z r) : S.step x z (Polynomial.C r) = x (S.ψ (Polynomial.C r)) := by
  simp [step]

private lemma step_X (x z) : S.step x z Polynomial.X = x S.s + z := by
  simp [step]

private lemma moves_iff (x y z) :
    Moves (some S) x y z ↔ y.comp S.ψ = S.step x z := by
  constructor
  · intro h
    apply Polynomial.ringHom_ext
    · intro r; rw [step_C]; exact h.1 r
    · rw [step_X]; exact h.2
  · intro e; constructor
    · intro r; rw [← step_C S x z r, ← e]; rfl
    · rw [← step_X, ← e]; rfl

private lemma step_continuous {T : Type} [TopologicalSpace T]
    (loc : T → A →+* ℂ) (hl : ∀ r, Continuous (fun x => loc x r)) :
    Continuous (fun a : T × ℂ => Sp.pt (S.step (loc a.1) a.2)) := by
  refine Sp.continuous_pt_iff.mpr fun p => ?_
  induction p using Polynomial.induction_on' with
  | add p q i j => simp only [map_add]; exact i.add j
  | monomial n r =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, step_C, step_X]
    exact ((hl _).comp continuous_fst).mul ((((hl _).comp continuous_fst).add
      continuous_snd).pow n)

variable [Algebra ℚ A] [Algebra.FiniteType ℚ A]

private lemma hol_step (x : ℂ → A →+* ℂ) (z : ℂ → ℂ) (u : ℂ)
    (hx : ∀ r, AnalyticAt ℂ (fun w => x w r) u) (hz : AnalyticAt ℂ z u) :
    HolAt (fun w => Sp.pt (S.step (x w) (z w))) u := by
  -- Uniformize germs by finite generation.
  obtain ⟨K,hK⟩ := Algebra.FiniteType.out (R := ℚ) (A := A)
  refine Sp.regAt_pt_iff.mpr (regAt_pi'.mpr ?_)
  filter_upwards [eventually_all_finset K |>.mpr fun r _ => (hx r).eventually_analyticAt,
    hz.eventually_analyticAt] with v h hz
  have ok (r : A) : AnalyticAt ℂ (fun w => x w r) v := by
    have hr : r ∈ Algebra.adjoin ℚ (K : Set A) := hK.symm ▸ (show r ∈ (⊤ : Subalgebra ℚ A) from trivial)
    induction hr using Algebra.adjoin_induction with
    | mem r hr => exact h r hr
    | algebraMap q =>
      simp only [show ∀ w, x w (algebraMap ℚ A q) = q from
        fun w => eq_ratCast ((x w).comp (algebraMap ℚ A)) q]
      exact analyticAt_const
    | add a b _ _ i j => simp only [map_add]; exact i.add j
    | mul a b _ _ i j => simp only [map_mul]; exact i.mul j
  intro p; rw [holAt_iff]
  induction p using Polynomial.induction_on' with
  | add p q i j => simp only [map_add]; exact i.add j
  | monomial n r =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, step_C, step_X]
    exact (ok _).mul (((ok _).add hz).pow _)

variable {T : Type} [TopologicalSpace T]

/-- Étale analyticity of motion. -/
public lemma analytic (x y : ℂ → A →+* ℂ) (z : ℂ → ℂ) (u : ℂ)
    (hx : ∀ r, AnalyticAt ℂ (fun w => x w r) u)
    (hz : AnalyticAt ℂ z u)
    (hy : ContinuousAt (fun w => Sp.pt (y w)) u)
    (m : ∀ᶠ w in 𝓝 u, Moves (some S) (x w) (y w) (z w)) :
    ∀ r, AnalyticAt ℂ (fun w => y w r) u := by
  have : Etale (Sp.map S.ψ) := HasRingHomProperty.Spec_iff.mpr S.et
  have h : HolAt (fun w => Sp.pt (y w)) u := by
    refine (((Sp.map S.ψ).holIsoAt_pt _).holImmersionAt.regAt_comp_iff hy).mp ?_
    apply (S.hol_step x z u hx hz).congr
    filter_upwards [m] with w hw
    rw [Function.comp_apply, Sp.map_pt, Sp.toRingHom_pt, (S.moves_iff ..).mp hw]
  exact fun r => ((Sp.regAt_pt_iff.mp h).apply r).analyticAt

private theorem walks (loc : T → A →+* ℂ) (hl : IsLocalHomeomorph (fun x => Sp.pt (loc x))) (t : T) :
    ∃ f, Walk (some S) loc t f := by
  classical
  have : Etale (Sp.map S.ψ) := HasRingHomProperty.Spec_iff.mpr S.et
  obtain ⟨e, ht, he⟩ := ((Sp.map S.ψ).isLocalHomeomorph_pt.comp hl) t
  let g := fun a : T × ℂ => Sp.pt (S.step (loc a.1) a.2)
  have hg : Continuous g := S.step_continuous loc (Sp.continuous_pt_iff.mp hl.continuous)
  have g0 (x) : g (x, 0) = e x := by
    rw [← he, Function.comp_apply, Sp.map_pt, Sp.toRingHom_pt,
      (S.moves_iff (loc x) (loc x) 0).mp ⟨fun _ => rfl, by simp⟩]
  let f := fun (x : T) z => if x ∈ e.source then e.symm (g (x,z)) else x
  have f0 (x) : f x 0 = x := by
    by_cases h : x ∈ e.source <;> simp [f, h, g0]
  have good : ∀ᶠ a in 𝓝 (t, 0), ContinuousAt (Function.uncurry f) a ∧
      Moves (some S) (loc a.1) (loc (f a.1 a.2)) a.2 := by
    filter_upwards [continuous_fst.continuousAt (e.open_source.mem_nhds ht),
      hg.continuousAt (e.open_target.mem_nhds
        (show g (t,0) ∈ e.target from g0 t ▸ e.map_source ht))] with a ha hga
    constructor
    · refine ((e.symm.continuousAt hga).comp hg.continuousAt).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt (e.open_source.mem_nhds ha)] with b hb
      exact ite_eq_left hb
    rw [moves_iff]
    have h : e (f a.1 a.2) = g a := by
      rw [show f a.1 a.2 = _ from ite_eq_left ha, e.right_inv hga]
    rw [← he, Function.comp_apply, Sp.map_pt, Sp.toRingHom_pt] at h
    simpa [g] using congrArg (fun p => p.toRingHom) h
  refine ⟨f, f0, ?_⟩
  filter_upwards [good.eventually_nhds,good] with a ha h
  refine ⟨h.1,h.2,?_⟩
  intro x z u hx hz hc hr hz'
  have ht : Tendsto (fun w => (x w,z w)) (𝓝 u) (𝓝 a) := by
    simpa [hx,hz] using hc.tendsto.prodMk_nhds hz'.continuousAt.tendsto
  obtain rfl : a = (x u,z u) := by rw [hx,hz]
  exact S.analytic _ _ _ u hr hz'
    ((hl.continuous.tendsto _).comp (h.1.tendsto.comp ht))
    ((ht.eventually ha).mono fun _ hw => hw.2)

public theorem exists_walk (s : Option (Sheet A)) (loc : T → A →+* ℂ)
    (hl : IsLocalHomeomorph (fun x => Sp.pt (loc x))) (t : T) :
    ∃ f, Walk s loc t f := by
  cases s with
  | none => exact ⟨_, walk_none ..⟩
  | some s => exact s.walks loc hl t

omit [Algebra ℚ A] [Algebra.FiniteType ℚ A] in
public theorem moves_unique (s : Option (Sheet A)) (loc : T → A →+* ℂ)
    (hl : IsLocalHomeomorph (fun x => Sp.pt (loc x))) (t : T) :
    ∃ U ∈ 𝓝 t, ∀ a z, ∀ x ∈ U, ∀ y ∈ U, Moves s a (loc x) z → Moves s a (loc y) z → x = y := by
  cases s with
  | none =>
    obtain ⟨e,ht,he⟩ := hl t
    refine ⟨_, e.open_source.mem_nhds ht, fun a z x hx y hy h h' => e.injOn hx hy ?_⟩
    rw [← he]
    exact congrArg Sp.pt ((show loc x = a from h).trans (show loc y = a from h').symm)
  | some s =>
    have : Etale (Sp.map s.ψ) := HasRingHomProperty.Spec_iff.mpr s.et
    obtain ⟨e,ht,he⟩ := ((Sp.map s.ψ).isLocalHomeomorph_pt.comp hl) t
    refine ⟨_, e.open_source.mem_nhds ht, fun a z x hx y hy h h' => e.injOn hx hy ?_⟩
    rw [← he]
    simp only [Function.comp_apply, Sp.map_pt, Sp.toRingHom_pt,
      (s.moves_iff ..).mp h, (s.moves_iff ..).mp h']

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Sheet
