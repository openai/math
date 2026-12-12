module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaClass
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ExtractB
import OAI.NumberTheory.Transcendence.Geo.Analytic.PlotEval
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga

open MixedTate.Elliptic Geo Analytic CategoryTheory AlgebraicGeometry

variable {n M : ℕ} {T : KSModel M} {S : Space T n}

namespace Cubic

open KCover
open Analytic.Ext (ι)

/-- Pointwise evaluation of the cubic formula, from the differential
identities of the model. -/
lemma coordinate {R : Type} [CommRing R] {P : Prelog R} (D : Diff P)
    (g : R →+* ℂ) (l : D.Forms →+* Analytic.Ext (Ambient n))
    (semi : ∀ r a, l (r • a) = g r • l a)
    (c p q h : R) (x y : Fin n → R)
    (dp dq τ f s : ℂ)
    (hd : IsUnit (disc p q)) (hy : ∀ i, IsUnit (y i))
    (hp : l (D.Dx p) = dp • ι (zCov n))
    (hq : l (D.Dx q) = dq • ι (zCov n))
    (hb : g c * (2 * g p * dq - 3 * g q * dp) / disc (g p) (g q) = τ * s ^ 2)
    (hx : ∀ i, ∃ b : ℂ, l (D.Dx (x i)) =
      b • ι (zCov n) + (τ * s * g (y i)) • ι (tCov i))
    (hs : s ≠ 0) (hf : g h = f / s^(n+2)) :
    l (ks D c p q h x y) = (τ^(n+1) * f) • Analytic.Ext.wedge (n+1) (coordCov n) := by
  have hi (r : R) (hr : IsUnit r) : g (Ring.inverse r) = (g r)⁻¹ := by
    apply (hr.map g).mul_left_cancel
    rw [← map_mul, Ring.mul_inverse_cancel _ hr, map_one, mul_inv_cancel₀ (hr.map g).ne_zero]
  have beta' : g c • l (beta D p q) = (τ * s ^ 2) • ι (zCov n) := by
    rw [beta, semi, hi _ hd, map_disc, map_sub, semi, semi, hp, hq, map_mul, map_mul,
      map_ofNat, map_ofNat, ← hb, div_eq_mul_inv]
    module
  have w : ι (zCov n) * l (wed D (List.ofFn fun i => (x i, y i))) =
      ι (zCov n) * tupleProd (fun i => (τ * s) • ι (tCov i)) := by
    rw [wed, map_list_prod, List.map_ofFn, List.map_ofFn, ← tupleProd]
    refine tupleProd_congr_after _ _ _ ?_ fun i => ⟨_, Analytic.Ext.ι_mul ..⟩
    intro i
    obtain ⟨b,e⟩ := hx i
    change _ * l (fiber D (x i) (y i)) = _
    rw [fiber, semi, e, hi _ (hy i), mul_smul_comm, mul_add, mul_smul_comm,
      Analytic.Ext.ι_sq, smul_zero, zero_add, mul_smul_comm, mul_smul_comm, smul_smul,
      mul_left_comm, inv_mul_cancel₀ ((hy i).map g).ne_zero, mul_one]
  rw [ks, semi, map_mul, map_mul, mul_comm (g c), mul_smul, ← smul_mul_assoc, beta',
    smul_mul_assoc, w, tupleProd_smul, mul_smul_comm, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_smul, smul_smul, hf, mul_assoc,
    show f / s^(n+2) * (τ * s^2 * (τ*s)^n) = τ^(n+1)*f by
      field_simp; ring]
  simp [coordCov, Analytic.Ext.wedge_succ, Analytic.Ext.wedge_def, tupleProd]

open UpperHalfPlane

lemma good_dense (T : KSModel M) (z : ℍ) :
    Dense {t : Fin n → ℂ | Good T (T.unif (z,t)).val} := by
  let bad := {t : ℂ | T.exp z (2*t) = 0}
  have hc : bad.Countable := by
    apply (Set.countable_range fun p : ℤ × ℤ =>
      ((p.1 : ℂ) * (M * (z : ℂ)) + p.2) / 2).mono
    intro t ht
    obtain ⟨a,b,e⟩ := T.ker_exp.mp ht
    exact ⟨(a,b), by dsimp; rw [← e]; ring⟩
  have hd : Dense (Set.univ.pi fun _ : Fin n => badᶜ) := dense_pi _ fun _ _ => hc.dense_compl (𝕜 := ℝ)
  refine hd.mono ?_
  intro t ht
  have h2 (i) : T.exp z (2 * t i) ≠ 0 := ht i trivial
  have h1 (i) : T.exp z (t i) ≠ 0 := by
    intro e
    exact h2 i (by rw [two_mul, map_add, e, zero_add])
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> rw [proj,T.unif_hom_proj]
  · rintro _ ⟨u,rfl⟩
    exact ((T.exp z (t i)).val.specializes_support u).mem_open T.aff.isOpen
      (T.aff_mem.mpr (h1 i))
  · rw [Scheme.pt.ev_eq_eval _ (T.reg_y _ (T.aff_mem.mpr (h1 i)))]
    exact isUnit_iff_ne_zero.mpr ((T.y_zero z _ (h1 i)).not.mpr (h2 i))

section Project
variable {X : SchFT ℚ} {p : Ambient n → X.pt Qc} {t : Ambient n}
  {x : X.pt Qc} (hp : SmoothAt p t) (e : p t = x)
  {Y : Scheme} (f : X.X ⟶ Y) {r : Y.Raw}
  (h : Y.RegAt (f.pt x.val).support r)

include h

private lemma value :
    (f.pt (X.X.ptOs x.val.support)).ev r = f.rawMap r x.val.support := by
  rw [Scheme.pt.ev_eq_eval, Scheme.pt.eval_pt, Scheme.pt.eval_ptOs]
  rw [Scheme.pt.support_pt, Scheme.pt.support_ptOs]
  exact h

private lemma valueOs :
    x.val.evalOs ((f.pt (X.X.ptOs x.val.support)).ev r) = (f.pt x.val).eval r := by
  rw [value _ h, Scheme.pt.eval_pt]; rfl

private lemma slope :
    plotEval (algebraMap ℚ ℂ) hp e ((algDiffStalk _).Dx
      ((f.pt (X.X.ptOs x.val.support)).ev r)) =
      ι (fderiv ℝ (fun u => (f.pt (p u).val).eval r) t) := by
  rw [value _ h, plotEval_Dx _ hp e (h.map f _)]
  simp only [Scheme.pt.eval_pt]

end Project

variable (T : KSModel M) (w : KCover n)

private abbrev o := (T.kuga n).X.ptOs (T.unif w).val.support

private lemma good_o (h : Good T (T.unif w).val) : Good T (o T w) := by
  apply Good.of_map _ (T.unif w).val.evalOs
  rwa [o, Scheme.pt.ptOs_map_evalOs]

private lemma hp : SmoothAt (T.unif ∘ plot) (ambient w) :=
  (T.chart_unif _).regAt.comp (chart_plot w).regAt

private lemma ep : (T.unif ∘ plot) (ambient w) = T.unif w :=
  congrArg T.unif (plot_ambient w)

private abbrev ev := plotEval (algebraMap ℚ ℂ) (hp T w) (ep T w)

private abbrev δ (r : T.Y.X.Raw) :=
  deriv (fun z => (T.u (ofComplex z)).val.eval r) w.1

private lemma base_value {r} (h : T.Y.X.RegOn Set.univ r) :
    (T.unif w).val.evalOs ((base T (o T w)).ev r) = (T.u w.1).val.eval r := by
  rw [base, o, valueOs _ (h _ trivial), T.unif_hom_base]

private lemma base_slope {r} (h : T.Y.X.RegOn Set.univ r) :
    ev T w ((algDiffStalk _).Dx ((base T (o T w)).ev r)) =
    δ T w r • ι (zCov n) := by
  rw [base, o, ev, slope _ _ _ (h _ trivial)]
  simp only [Function.comp_apply, T.unif_hom_base]
  rw [fderiv_base (f := fun z => (T.u z).val.eval r) w, map_smul]
  exact ((T.Y.π.regAt_eval (h _ trivial)).comp
    ((T.chart_u w.1).regAt (k := .hol))).analyticAt.differentiableAt.hasDerivAt

private lemma proj_slope (hw : Good T (T.unif w).val) (i : Fin n) :
    ∃ b : ℂ, ev T w ((algDiffStalk _).Dx ((proj T (o T w) i).ev T.x)) =
      b • ι (zCov n) +
      (tatePeriod * T.s w.1 * (T.unif w).val.evalOs ((proj T (o T w) i).ev T.y)) •
        ι (tCov i) := by
  have h := hw.mem i
  unfold proj at h
  unfold proj o ev
  simp only [slope _ _ _ (T.reg_x _ h), valueOs _ (T.reg_y _ h)]
  simp only [Function.comp_apply, T.unif_hom_proj]
  rw [T.unif_hom_proj] at h
  obtain ⟨b,e⟩ := fderiv_fiber (f := fun p => (T.exp p.1 p.2).val.eval T.x) w i
    ((Scheme.Hom.regAt_eval (x := T.expTotal (w.1,w.2 i)) (T.reg_x _ h)).comp (T.chart_expTotal _).regAt)
    (T.deriv_x _ _ (T.aff_mem.mp h))
  exact ⟨b, by rw [e, map_add, map_smul, map_smul]⟩

open Detector

variable {T} {S : Space T n} {A : Input T n} {s : Sheet S.X (middle n)}

lemma IsKS.germ (h : IsKS (fam S.X) A S.j.hom s.val)
    {z : (T.kuga n).X} (hw : Good T ((T.kuga n).X.ptOs z)) :
    algFormGerm (((NΓ ℚ).map S.j.op).f (middle n) s.val) z =
      atKS A (algDiffStalk z) ((T.kuga n).X.ptOs z) := by
  let f : (fam (T.kuga n)).Map (fam S.X) (𝟙 _) := (LogFam.ofSFT _).map S.j
  change (fam (T.kuga n)).rawVal (middle n)
    (((DiffSpace.sections.map f.space).f (middle n)) s.val) z = _
  rw [LogFam.rawVal_map, LogFam.Map.raw_apply]
  exact h.map (R := (T.kuga n).X.Os z) (algDiffStalk z) (S.j.hom z) (S.j.hom.mapOs z) _
    (Diff.Allows.map_of _) hw (Scheme.pt_ptOs ..)

private lemma coord (hw : Good T (T.unif w).val) :
    ev T w (atKS A (algDiffStalk _) (o T w)) =
      (tatePeriod ^ (n+1) * A.f w.1) • Analytic.Ext.wedge (n+1) (coordCov n) := by
  unfold atKS
  refine coordinate _ _ _ (plotEval_smul _ (hp T w) (ep T w))
    _ _ _ _ _ _ _ _ _ _ _
    (unit_disc T _) (good_o T w hw).unit
    (base_slope T w T.reg_p) (base_slope T w T.reg_q) ?_
    (proj_slope T w hw) (T.ne_s _) ?_
  · rw [base_value T w T.reg_p, base_value T w T.reg_q, ← RingHom.comp_apply]
    rw [map_div₀, map_ofNat, map_mul, map_ofNat, map_natCast]
    exact T.beta _
  · rw [base_value T w A.reg, A.eqn]

theorem IsKS.represents (h : IsKS (fam S.X) A S.j.hom s.val) :
    S.Represents A.f (asForm (algebraMap ℚ ℂ) s.val) := by
  refine ⟨asForm_closed _ s.prop, asForm_deg .., ?_⟩
  rintro ⟨z,t⟩
  refine closure_minimal ?_
    (isClosed_eq ((continuous_inCoords _).comp (continuous_const.prodMk continuous_id))
      continuous_const) (good_dense T z t)
  intro u hu
  simp only [Set.mem_ofPred_eq, Function.comp_apply, id_eq]
  erw [Space.res, pull_asForm _ S.j, Model.unifPull, Form.pullGlobal,
    inCoords_apply, Form.eval_pull (tests_plot _), eval_asForm _ (hp T (z,u)) (ep T (z,u)),
    h.germ (good_o T _ hu)]
  exact coord _ hu

end Cubic


variable [Comparison] [Extraction]

lemma _root_.AlgebraicGeometry.SFT.ExtendsLog.asForm_inj
    {K : Type} [Field K] {X : SchFT K} [Smooth X.π] [IsQuasiProjective X.π]
    {i} {x y : X.AlgForms.E i} (hx : X.ExtendsLog x) (hy : X.ExtendsLog y)
    (s : K →+* ℂ) (e : asForm s x = asForm s y) :
    x = y := by
  rw [← hx.extractB, ← hy.extractB] at e
  have d := (Cell.single X).injective_period s i
    (congrArg Subtype.val (X.injective_extractB s e))
  exact (X.extractD_eq s ⟨_, hx.mem_FD (hx.cycle s)⟩ hx rfl).symm.trans
    (X.extractD_eq s _ hy d.symm)

namespace Space

open Detector Groups

/-- Extractor used on the compactification. -/
abbrev extract (S : Space T n) : S.Extractor :=
  fun s => asForm (algebraMap ℚ ℂ) s.val

lemma Represents.scale_alg {f : SF n M} {s}
    (ha : S.Represents f (S.extract s)) :
    ((NΓ ℚ).map (T.kScale (fun _ => M) ≫ S.j).op).f _ s.val =
        (M ^ n) • ((NΓ ℚ).map S.j.op).f _ s.val := by
  have hx := S.X.extendsLog_of_projective (algebraMap ℚ ℂ) s.val
  refine (hx.map _).asForm_inj ?_ (algebraMap ℚ ℂ) ?_
  · simpa only [Nat.cast_smul_eq_nsmul] using (hx.map S.j).smul (Nat.cast (M ^ n))
  rw [map_nsmul, ← pull_asForm, ← pull_asForm]
  exact ha.scale


theorem extract_testData (h : Detector.Tate.HasAnnulusTests) :
    Nonempty (S.TestData S.extract) := by
  -- As in exists_testData, using faithfulness on log extendible forms only.
  obtain ⟨B, ⟨d⟩⟩ := h T n
  refine ⟨⟨B, d.pt S.j, d.pt_faces S.j, fun f hr => ?_⟩⟩
  obtain ⟨A, rfl⟩ := Cubic.exists_input T f (fun i => by
    obtain ⟨u,hu⟩ := isRationalPoint_iff.mp ((isRationalPoint_pi_iff.mp hr) i)
    rw [eq_ratCast] at hu
    exact ⟨u,hu⟩)
  obtain ⟨s,hs⟩ := Cubic.exists_sheet S.j A
  exact ⟨s, hs.represents, d.reading hs hs.represents.scale_alg⟩

end Space
end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga
