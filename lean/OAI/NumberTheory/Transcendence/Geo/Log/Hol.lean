module

public import OAI.NumberTheory.Transcendence.Geo.Log.Diff
public import OAI.NumberTheory.Transcendence.Geo.An.HolRing
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Differential forms on holomorphic rings

`Diff.hol` imposes the chain rule for holomorphic operations. We present it
with the operations indexed on `Fin n`, then recover the chain rule
for arbitrary finite arities. No smoothness or reducedness assumed here.

We also give some elementary lemmas for working with partial derivatives
in complex coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Topology Filter

variable {ι κ : Type} [Fintype ι] [Fintype κ]

namespace HolRing

open scoped Classical in
/-- Partial derivative (intended at points of holomorphy). -/
def pd (i : ι) (f : (ι → ℂ) → ℂ) (x : ι → ℂ) : ℂ := fderiv ℂ f x (Pi.single i 1)

variable {x : ι → ℂ} {f g : (ι → ℂ) → ℂ}

omit [Fintype ι] in
lemma pd_eq [DecidableEq ι] (i : ι) (f : (ι → ℂ) → ℂ) (x : ι → ℂ) :
    pd i f x = fderiv ℂ f x (Pi.single i 1) := by
  unfold pd; congr!

open scoped Classical in
lemma analyticAt_pd (hf : AnalyticAt ℂ f x) (i : ι) : AnalyticAt ℂ (pd i f) x :=
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : ι → ℂ)).analyticAt _).comp hf.fderiv

lemma pd_comm (hf : AnalyticAt ℂ f x) (i j : ι) :
    pd i (pd j f) x = pd j (pd i f) x := by
  classical
  have t (a b : ι) : pd a (pd b f) x =
      fderiv ℂ (fderiv ℂ f) x (Pi.single a 1) (Pi.single b 1) := by
    let L := ContinuousLinearMap.apply ℂ ℂ (Pi.single b 1 : ι → ℂ)
    rw [pd_eq]
    change fderiv ℂ (fun x => L (fderiv ℂ f x)) x _ = _
    rw [fderiv_fun_comp _ L.differentiableAt hf.fderiv.differentiableAt, L.fderiv]
    rfl
  rw [t, t]
  exact (hf.contDiffAt.isSymmSndFDerivAt le_rfl).eq ..

omit [Fintype ι] in
lemma pd_congr (h : f =ᶠ[𝓝 x] g) (i : ι) : pd i f x = pd i g x := by
  rw [pd, pd, h.fderiv_eq]

lemma fderiv_eq_sum_pd (f : (ι → ℂ) → ℂ) (x v : ι → ℂ) :
    fderiv ℂ f x v = ∑ i, pd i f x * v i := by
  classical
  have : ∑ i, v i • (Pi.single i 1 : ι → ℂ) = v := by
    ext
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = fderiv ℂ f x (∑ i, v i • Pi.single i 1) := congrArg _ this.symm
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma pd_comp {g : κ → (ι → ℂ) → ℂ} {p : (κ → ℂ) → ℂ}
    (hp : AnalyticAt ℂ p (fun j => g j x)) (hg : ∀ j, AnalyticAt ℂ (g j) x) (i : ι) :
    pd i (fun z => p (fun j => g j z)) x =
    ∑ j, pd j p (fun j => g j x) * pd i (g j) x := by
  have hd j := (hg j).differentiableAt
  rw [pd, fderiv_fun_comp x (f := fun z j => g j z)
    hp.differentiableAt (differentiableAt_pi.mpr hd),
    fderiv_pi hd, ContinuousLinearMap.comp_apply, fderiv_eq_sum_pd]
  rfl

omit [Fintype ι] in
@[simp]
lemma pd_coord [DecidableEq ι] (x : ι → ℂ) (i j : ι) :
    pd i (fun z => z j) x = if i = j then 1 else 0 := by
  rw [pd_eq]
  let L : (ι → ℂ) →L[ℂ] ℂ := .proj j
  rw [show fderiv ℂ (fun z => z j) x = L from L.fderiv]
  simp [L, Pi.single_apply, eq_comm]

lemma pd_reindex (e : κ ≃ ι) {p : (κ → ℂ) → ℂ} (hp : AnalyticAt ℂ p (x ∘ e))
    (i : ι) :
    pd i (fun z => p (z ∘ e)) x = pd (e.symm i) p (x ∘ e) := by
  classical
  have t := pd_comp (x := x) (g := fun j z => z (e j)) hp
    (fun j => analyticAt_coord _) i
  simpa [Function.comp_def, ← Equiv.symm_apply_eq] using t

end HolRing

end OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.Diff

open Analytic HolRing

variable {A B : Type*} [CommRing A] [Algebra ℂ A] [HolRing A]
  [CommRing B] [Algebra ℂ B] [HolRing B]

/-- The holomorphic chain rule plus log derivation relations. -/
def hol (P : Prelog A) : Diff P where
  const := Set.range (algebraMap ℂ A)
  logConst _ := False
  chain n u x du :=
    ∃ p : (Fin n → ℂ) → ℂ, AnalyticAt ℂ p (value ∘ x) ∧
      op p x = u ∧ (fun i => op (pd i p) x) = du
  dd := by
    rintro n _ x _ ⟨p, hp, rfl, rfl⟩
    refine ⟨fun i j => op (pd j (pd i p)) x, ?_, fun i =>
      ⟨pd i p, analyticAt_pd hp i, rfl, rfl⟩⟩
    intro i j
    apply op_congr
    exact hp.eventually_analyticAt.mono fun _ hy => pd_comm hy j i

@[simp]
lemma hol_dx_const (P : Prelog A) (c : ℂ) :
    (hol P).dx (algebraMap ℂ A c) = 0 :=
  dx_const _ ⟨c, rfl⟩

lemma hol_chain (P : Prelog A) {n : ℕ} {p : (Fin n → ℂ) → ℂ} {x : Fin n → A}
    (hp : AnalyticAt ℂ p (value ∘ x)) :
    (hol P).chain n (op p x) x (fun i => op (pd i p) x) :=
  ⟨p, hp, rfl, rfl⟩

lemma hol_dx_op_aux (P : Prelog A) {ι : Type} [Fintype ι] {p : (ι → ℂ) → ℂ} {x : ι → A}
    {n : ℕ} (e : ι ≃ Fin n) (hp : AnalyticAt ℂ p (value ∘ x)) :
    (hol P).chain n (op p x) (x ∘ e.symm) (fun i => op (pd (e.symm i) p) x) := by
  let y := x ∘ e.symm
  have h : y ∘ e = x := by funext i; simp [y]
  rw [← h] at hp
  let z := value ∘ y
  have ar : AnalyticAt ℂ (fun v => v ∘ e) z := AnalyticAt.pi fun _ => analyticAt_coord _
  refine ⟨(fun v => p (v ∘ e)), AnalyticAt.fun_comp (f := fun v => v ∘ e) (x := z) hp ar,
    (op_reindex e p y hp).trans (by rw [h]), ?_⟩
  funext i
  calc
    _ = op (fun v => pd (e.symm i) p (v ∘ e)) y := op_congr <|
      (ar.continuousAt.tendsto.eventually hp.eventually_analyticAt).mono fun _ ht => pd_reindex e ht i
    _ = _ := (op_reindex e _ y (analyticAt_pd hp _)).trans (by rw [h])

lemma hol_dx_op (P : Prelog A) {ι : Type} [Fintype ι] {p : (ι → ℂ) → ℂ} {x : ι → A}
    (hp : AnalyticAt ℂ p (value ∘ x)) :
    (hol P).dx (op p x) = ∑ i, op (pd i p) x • (hol P).dx (x i) := by
  rw [dx_chain _ (hol_dx_op_aux P (Fintype.equivFin ι) hp)]
  exact (Fintype.equivFin ι).symm.sum_comp (fun i => op (pd i p) x • (hol P).dx (x i))

lemma allows_hol (g : HolRing.Hom A B) {P : Prelog A} {Q : Prelog B}
    (φ : P.Hom Q g.toAlgHom.toRingHom) :
    (hol P).Allows (hol Q) φ := by
  refine .of_raw ?_ (fun _ => False.elim) ?_
  · rintro _ ⟨c, rfl⟩; exact ⟨c, (g.commutes c).symm⟩
  · rintro _ _ x _ ⟨p, hp, rfl, rfl⟩
    refine ⟨p, ?_, (g.map_op p x).symm, funext fun i => (g.map_op (pd i p) x).symm⟩
    change AnalyticAt ℂ p (fun i => value (g (x i)))
    simpa only [Hom.value_apply]

end OAI.NumberTheory.Transcendence.Diff
