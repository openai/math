module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.NForms
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration

/-!
# Integration of algebraic forms expressed by words

The value of a period on a cycle reduces (by the integration
comparison theorem) to integrating global algebraic forms on
smooth simplices. This file expresses the latter as scalar
integrals via determinants.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Effective

open Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

attribute [local irreducible] Geo.toForm

open Betti Analytic MeasureTheory

namespace NForms

variable {K : Type} [CommRing K] {X : SchFT K} (σ : K →+* ℂ) {i : ℤ} {n : ℕ}

lemma germ_mk (l : DWords Γ(X.X, ⊤)) (hl : l.Deg i) (p) :
    algFormGerm (mk X l hl) p = eval X l p :=
  congrFun (raw_mk X l hl) p

/-- Global section as a smooth form. -/
def anOf (a : Γ(X.X, ⊤)) : Form (X.pt (Sp.pt σ)) :=
  Form.ofFun _ (holOn_evalΓ σ a).smoothOn

lemma asForm_mk (l : DWords Γ(X.X, ⊤)) (hl : l.Deg i) :
    asForm σ (mk X l hl) = l.eval (anOf σ) (fun a => Form.d (anOf σ a)) := by
  refine Form.ext_germ fun x hx => ?_
  rw [← Form.raw_top, raw_asForm, germ_mk, eval]
  refine (DWords.map_eval ..).trans
    (Eq.trans ?_ (DWords.map_eval _ _ (Form.germ hx).toRingHom _).symm)
  congr 1
  · funext a
    exact stalkForm_of σ hx (holOn_evalΓ σ a) (holizeOs_evalΓ σ x a)
  · funext a
    exact stalkForm_Dx σ hx (holOn_evalΓ σ a) (holizeOs_evalΓ σ x a)

variable (F : (Fin n → ℝ) → X.pt (Sp.pt σ))

def integrandWord (a : Γ(X.X, ⊤)) (b : Fin n → Γ(X.X, ⊤)) (t : Fin n → ℝ) : ℂ :=
  (F t).val.evalΓ a *
    (Matrix.of fun j k => fderiv ℝ (fun u => (F u).val.evalΓ (b j)) t (timeVector k)).det

def integrand (l : DWords Γ(X.X, ⊤)) (t : Fin n → ℝ) : ℂ :=
  (l.map fun ab =>
    integrandWord σ F ab.1 (fun j => ab.2[j.val]?.getD 0) t).sum

lemma integrand_one (a : Γ(X.X, ⊤)) (b : Fin n → Γ(X.X, ⊤)) :
    integrand σ F [(a,List.ofFn b)] = integrandWord σ F a b := by
  funext t
  simp [integrand]

lemma eval_asForm_mk (l : DWords Γ(X.X, ⊤)) (hl : l.Deg n)
    {t} (hf : SmoothAt F t) :
    Ext.eval timeVector ((asForm σ (mk X l hl)).eval F t) = integrand σ F l t := by
  have h := Tests.top hf
  rw [asForm_mk, ← Form.evalHom_apply _ h]
  have e := DWords.map_eval (anOf σ) (fun a => Form.d (anOf σ a))
    (Form.evalHom h).toRingHom l
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at e
  rw [e]
  simp only [Form.evalHom_apply, anOf, Form.eval_ofFun h, Form.eval_d_ofFun h]
  rw [DWords.eval, map_list_sum, List.map_map, integrand]
  refine congrArg List.sum (List.map_congr_left ?_)
  rintro ⟨a,l⟩ hl'
  have el : l.length = n := Int.ofNat_inj.mp (hl _ hl')
  obtain ⟨b,rfl⟩ : ∃ b : Fin n → Γ(X.X, ⊤), l = List.ofFn b := by
    rw [← el]
    exact ⟨l.get,(List.ofFn_get l).symm⟩
  simp only [Function.comp_def, List.map_ofFn, integrandWord, List.getElem?_ofFn,
    dite_eq_left (Fin.isLt _)]
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [← Ext.wedge_def, Ext.eval_wedge]
  rfl

lemma integrableOn_integrand (l : DWords Γ(X.X, ⊤)) (hl : l.Deg n)
    (hf : SmoothOn F (ordered n)) : IntegrableOn (integrand σ F l) (ordered n) :=
  ((asForm σ (mk X l hl)).integrable_ordered_eval hf).congr_fun
    (fun _ ht => eval_asForm_mk σ F l hl (hf ht)) (measurableSet_ordered n)

open Simplicial

lemma integrate_asForm_mk (l : DWords Γ(X.X, ⊤)) (hl : l.Deg n)
    (s : (smoothSing (X.pt (Sp.pt σ))) _⦋n⦌)
    (hf : SmoothOn F (ordered n)) (e : ∀ x, F (times x) = s.val x) :
    Form.integrate s (asForm σ (mk X l hl)) =
    ∫ t in ordered n, integrand σ F l t := by
  rw [Form.integrate_eq s _ hf e]
  exact setIntegral_congr_fun (measurableSet_ordered n) (fun _ ht => eval_asForm_mk σ F l hl (hf ht))

end NForms
end OAI.NumberTheory.Transcendence.Effective
