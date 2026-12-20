module

public import OAI.NumberTheory.ShaAV.Analytic.At
public import OAI.NumberTheory.ShaAV.Inf.Arc
public import OAI.NumberTheory.ShaAV.Inf.Eval

/-!
# Analytic maps and arcs

For a projective-variety-valued map locally analytic in affine coordinates,
the Taylor series in those coordinates determine an arc. For any regular
function at the center, its pullback has series given by evaluation along
the arc.
-/

public section

open OAI.NumberTheory.RankCircuits.EC (World)

variable {σ : Type*} [Finite σ] {w : World} {t : σ → ℂ}

namespace OAI.NumberTheory.RankCircuits.EC.World

lemma HasSeriesAt.cancel_left {f g : (σ → ℂ) → ℂ} {F G : MvPowerSeries σ ℂ}
    (hf : w.HasSeriesAt f t F) (hg : w.HasSeriesAt (fun u => f u * g u) t (F * G))
    (hne : f t ≠ 0) : w.HasSeriesAt g t G := by
  have hc : MvPowerSeries.constantCoeff F ≠ 0 := by rwa [hf.constantCoeff]
  have h := hg.div hf hne
  rw [mul_right_comm, MvPowerSeries.mul_inv_cancel _ hc, one_mul] at h
  obtain ⟨a, ha, hb⟩ := hf.analyticAt.continuous_add (w.v.pos hne)
  exact h.congr ha fun u hu => mul_div_cancel_left₀ _ (ne_zero_of_v_sub_lt (hb u hu))

end OAI.NumberTheory.RankCircuits.EC.World

namespace SAV.PV

variable (X : PV)

/-- The Taylor arc of `f` at `t`, characterized by pullback of regular functions. -/
structure HasArcAt (w : World) (f : (σ → ℂ) → X) (t : σ → ℂ) (γ : X.Arc σ) : Prop where
  base : γ.base = f t
  eval {g : X → ℂ} (hg : X.RegAt (f t) g) :
    w.HasSeriesAt (fun u => g (f u)) t (γ.eval g)

lemma eval_aff_eq_div {P : MvPolynomial X.ι ℂ} {d : ℕ} (hp : P.IsHomogeneous d)
    (x : X) (i : X.ι) :
    P.eval (X.aff x i) = X.ev P x / X.coord x i ^ d := by
  have ha : X.aff x i = (X.coord x i)⁻¹ • X.coord x :=
    funext fun _ => div_eq_inv_mul _ _
  rw [ha, hp.eval_smul, X.ev_apply, inv_pow, div_eq_inv_mul]

variable {f : (σ → ℂ) → X} {γ : X.Arc σ} {i : X.ι}

lemma analytic_div_coord {r : σ → ℝ}
    (ha : ∀ j, w.Analytic r (fun t => X.aff (f t) i j))
    {d : ℕ} {g : X → ℂ} (hg : g ∈ X.forms d) :
    w.Analytic r (fun t => g (f t) / X.coord (f t) i ^ d) := by
  obtain ⟨P, hp, rfl⟩ := X.mem_forms.mp hg
  simpa only [X.eval_aff_eq_div hp] using w.analytic_eval P ha

variable {X}

omit [Finite σ] in
lemma HasArcAt.aff (h : X.HasArcAt w f t γ) (hi : X.coord (f t) i ≠ 0) (j) :
    w.HasSeriesAt (fun u => X.aff (f u) i j) t (γ.aff i j) := by
  rw [← γ.eval_aff (h.base.symm ▸ hi)]
  exact h.eval (X.regAt_aff hi j)

lemma HasArcAt.unique (h : X.HasArcAt w f t γ) {γ' : X.Arc σ}
    (h' : X.HasArcAt w f t γ') : γ = γ' := by
  have hi : X.coord (f t) (X.lead (f t)) ≠ 0 := by simp
  refine γ.ext_aff (i := X.lead (f t)) (h.base.trans h'.base.symm)
    (by rwa [h.base]) (funext fun j => ?_)
  exact (h.aff hi j).unique (h'.aff hi j)

lemma HasArcAt.of_aff (hb : γ.base = f t) (hi : X.coord (f t) i ≠ 0)
    (ha : ∀ j, w.HasSeriesAt (fun u => X.aff (f u) i j) t (γ.aff i j)) :
    X.HasArcAt w f t γ := by
  have hi' : X.coord γ.base i ≠ 0 := by rwa [hb]
  refine ⟨hb, fun {g} hg => ?_⟩
  obtain ⟨d, a, hmem, hne, hmem'⟩ := hg
  let D (b : X → ℂ) (x : X) := b x / X.coord x i ^ d
  have hD {b} (hb : b ∈ X.forms d) :
      w.HasSeriesAt (fun u => D b (f u)) t (γ.eval (D b)) := by
    obtain ⟨P, hp, rfl⟩ := X.mem_forms.mp hb
    have hid : D (X.ev P) = (fun x => P.eval (X.aff x i)) :=
      funext fun x => (X.eval_aff_eq_div hp x i).symm
    rw [hid, γ.eval_poly_aff hi']
    exact w.hasSeriesAt_aeval P ha
  refine (hD hmem).cancel_left ?_ (div_ne_zero hne (pow_ne_zero _ hi))
  have hreg : X.RegAt γ.base g := by rw [hb]; exact ⟨d, a, hmem, hne, hmem'⟩
  have hm : D a * g = D (a*g) := funext fun _ => div_mul_eq_mul_div ..
  change w.HasSeriesAt (fun u => (D a * g) (f u)) _ _
  rw [← γ.eval_mul (f := D a) (Inf.regAt_form_div hmem hi') hreg, hm]
  exact hD hmem'

theorem exists_arcAt (X : PV) {f : (σ → ℂ) → X} {i : X.ι} (hi : X.coord (f t) i ≠ 0)
    (ha : ∀ j, w.AnalyticAt (fun u => X.aff (f u) i j) t) :
    ∃ γ : X.Arc σ, X.HasArcAt w f t γ := by
  let z j := w.seriesAt (fun u => X.aff (f u) i j) t
  have hz j : w.HasSeriesAt (fun u => X.aff (f u) i j) t (z j) :=
    (ha j).hasSeriesAt
  have hi1 : z i = 1 := by
    have haff : X.aff (f t) i i ≠ 0 := div_ne_zero hi hi
    obtain ⟨a, hp, hb⟩ := (ha i).continuous_add (w.v.pos haff)
    refine (hz i).unique ((w.hasSeriesAt_one t).congr hp fun u hu => ?_)
    have hn := OAI.NumberTheory.RankCircuits.EC.World.ne_zero_of_v_sub_lt (hb u hu)
    exact (div_self ((div_ne_zero_iff.mp hn).1)).symm
  obtain ⟨γ, hbase, he⟩ := X.exists_inf_aff (f t) hi z hi1
    (fun j => (hz j).constantCoeff) (fun {d P} hp hv => by
      have h0 : (fun u => P.eval (X.aff (f u) i)) = (fun _ => 0) :=
        funext fun u => by rw [X.eval_aff_eq_div hp, X.ev_apply, hv, zero_div]
      exact (w.hasSeriesAt_aeval P hz).unique (h0.symm ▸ w.hasSeriesAt_zero t))
  refine ⟨γ, HasArcAt.of_aff hbase hi fun j => ?_⟩
  rw [he]
  exact hz j

end SAV.PV
