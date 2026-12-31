module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MeterSub
import OAI.NumberTheory.Langlands.BudgetImage
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta

/-!
# Strict bound after opening a fraction
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal

open RingTheory.Langlands

@[expose] public section

variable {k B C L L' : Type} [Field k] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
variable [Ring L] [Algebra k L] [Ring L'] [Algebra k L']

/-- The reading extends to the fraction with numerator and denominator units,
and there the absolute discrepancy of a given term with that fraction
costs less than a threshold. -/
def Hushed (m : Meter k L) (fee : L → ℝ) (r : Reading k L B)
    (D : Trop k B) (x y : B) (b : ℝ) : Prop :=
  ∃ (C : Type) (_ : CommRing C) (_ : Algebra k C)
    (f : B →ₐ[k] C) (s : Reading k L C) (u v : Cˣ),
    s.comp f = r ∧ s.OK m ∧ u.val = f x ∧ v.val = f y ∧
    s.beta fee |Trop.map f D - Trop.prin k (u/v)| < b

variable {m : Meter k L} {fee : L → ℝ} {D : Trop k B} {x y : B} {b : ℝ}

lemma Hushed.comp (f : B →ₐ[k] C) {s : Reading k L C}
    (h : Hushed m fee s (Trop.map f D) (f x) (f y) b) :
    Hushed m fee (s.comp f) D x y b := by
  obtain ⟨_,_,_,g,t,u,v,rfl,ok,e,j,h⟩ := h
  exact ⟨_,_,_,g.comp f,t,u,v,rfl,ok,e,j,by rw [Trop.map_comp]; exact h⟩

variable {ι : Type}

def sequence (w : ι → ℝ) (ρ : ι → B →ₐ[k] L) (σ : ℕ → ι) : Reading k L B :=
  ⟨w ∘ σ, ρ ∘ σ⟩

def Chamber (m : Meter k L) (fee : L → ℝ) (w : ι → ℝ) (ρ : ι → B →ₐ[k] L)
    (D : Trop k B) (x y : B) (b : ℝ) : Prop :=
  ∃ (C : Type) (_ : CommRing C) (_ : Algebra k C)
    (f : B →ₐ[k] C) (t : ι → C →ₐ[k] L) (u v : Cˣ),
    (∀ i z, t i (f z) = ρ i z) ∧ u.val = f x ∧ v.val = f y ∧
    (∀ σ, (sequence w t σ).OK m) ∧
    ∀ σ, (sequence w t σ).beta fee |Trop.map f D - Trop.prin k (u/v)| < b

lemma ok_post {r : Reading k L B} {m' : Meter k L'} {e : L →ₐ[k] L'} (he : m.Embeds m' e)
    (h : (r.post e).OK m') : r.OK m := by
  have a i z : m.rat (r.eval i z) := he.rat.mp (h.rat i z)
  refine ⟨h.pos,a, fun z => ?_⟩
  obtain ⟨M,c⟩ := h.bound z
  exact ⟨M, fun i => (he.height (a i z)).symm.trans_le (c i)⟩

lemma Hushed.unit {r : Reading k L B} (h : Hushed m fee r D x y b) (i : ℕ) :
    IsUnit (r.eval i (x*y)) := by
  obtain ⟨_,_,_,f,s,u,v,rfl,_,hu,hv,_⟩ := h
  change IsUnit (s.eval i (f (x*y)))
  rw [map_mul f, ← hu, ← hv]
  exact (u.isUnit.mul v.isUnit).map _

variable {e : L →ₐ[k] L'} {m' : Meter k L'} {fee' : L' → ℝ} [m'.Regular] [m'.Carries fee']

lemma Hushed.extend {r : Reading k L B} (he : m.Embeds m' e)
    (hf : ∀ a, m.rat a → fee' (e a) = fee a)
    (h : Hushed m' fee' (r.post e) D x y b)
    {f : B →ₐ[k] C} {t : Reading k L C} (et : t.comp f = r)
    (lift : ∀ {S : Type} [CommRing S] [Algebra k S] (g : B →ₐ[k] S),
      IsUnit (g (x*y)) → ∃ a : C →ₐ[k] S, a.comp f = g)
    (ext : ∀ p q : C →ₐ[k] L', p.comp f = q.comp f → p = q)
    {u v : Cˣ} (hu : u.val = f x) (hv : v.val = f y) :
    t.OK m ∧ t.beta fee |Trop.map f D - Trop.prin k (u/v)| < b := by
  obtain ⟨S,_,_,g,s,i,j,es,ok,hi,hj,h⟩ := h
  obtain ⟨a,rfl⟩ := lift g (by rw [map_mul, ← hi, ← hj]; exact i.isUnit.mul j.isUnit)
  subst et
  have eq : s.comp a = t.post e := by
    apply Reading.ext
    · have := congrArg Reading.weight es; exact this
    funext n
    exact ext _ _ (congrArg (fun r => Reading.eval r n) es)
  have ok' : (t.post e).OK m' := eq ▸ ok.comp a
  have ok'' := ok_post he ok'
  have ei : Units.map a.toMonoidHom u = i := Units.ext (by simp [hu,hi])
  have ej : Units.map a.toMonoidHom v = j := Units.ext (by simp [hv,hj])
  have := he.regular
  have := he.carries hf
  refine ⟨ok'',?_⟩
  rw [← ok''.beta_post ok' hf, ← eq, ok.beta_comp, Trop.map_abs, map_sub,
    ← Trop.map_comp, Trop.map_prin, map_div, ei, ej]
  exact h

theorem chamber_of_post (he : m.Embeds m' e) (hf : ∀ a, m.rat a → fee' (e a) = fee a)
    {w : ι → ℝ} {ρ : ι → B →ₐ[k] L}
    (h : ∀ σ, Hushed m' fee' ((sequence w ρ σ).post e) D x y b) :
    Chamber m fee w ρ D x y b := by
  let M := Submonoid.powers (x*y)
  let f : B →ₐ[k] Localization M := Algebra.algHom _ _ _
  have unit : IsUnit (f x) ∧ IsUnit (f y) := by
    rw [← IsUnit.mul_iff, ← map_mul]
    exact IsLocalization.map_units _ (⟨_,Submonoid.mem_powers _⟩ : M)
  have map {S : Type} [Ring S] [Algebra k S] (g : B →ₐ[k] S)
      (hg : IsUnit (g (x*y))) : ∃ a : Localization M →ₐ[k] S, a.comp f = g := by
    have ht (m : M) : IsUnit (g m) := by
      rcases m with ⟨_,n,rfl⟩
      simpa using hg.pow n
    obtain ⟨a,ha⟩ := LocalizationNC.exists_lift (Localization M) ht
    exact ⟨a,AlgHom.ext ha⟩
  choose t et using fun i => map (ρ i) (he.unit ((h (fun _ => i)).unit 0))
  refine ⟨_,_,_,f,t,unit.1.unit,unit.2.unit,fun i => DFunLike.congr_fun (et i), rfl,rfl, ?_⟩
  rw [← forall_and]
  intro σ
  exact (h σ).extend he hf (t := sequence w t σ) (f := f)
    (Reading.ext rfl (funext fun n => et (σ n))) map
    (fun _ _ eq => (LocalizationNC.ext_iff M).mpr (DFunLike.congr_fun eq)) rfl rfl

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
