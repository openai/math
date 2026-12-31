module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.PeelAPI
public import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Elementary setup for peeling: joint responses
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

open Probability.Langlands

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : Type} [MetricSpace X]

section
variable {p : X}

/-- Tangent calculus specialized to a bath. -/
structure TangFacts (b : Bath ι p) : Prop where
  coco (x : Tits X) (u v : X) : x.busemann u v = x.busemann p v - x.busemann p u
  lower (x y : Tits X) : pairing x y ≤ x.tpair y p
  symm (x y : Tits X) : x.tpair y p = y.tpair x p
  zero (x : Tits X) : x.tpair 0 p = 0
  sum_bound (x y z w : Tits X) (D : ℝ)
    (h : dist x 0 ^ 2 + dist y 0 ^ 2 + dist z 0 ^ 2 -
      2 * y.tpair x p - 2 * z.tpair x p + 2 * y.tpair z p ≤ D) :
    y.tpair w p + z.tpair w p ≤ x.tpair w p + √D * dist w 0
  plus (H K : Herm ι) : (b.plus H).tpair (b.plus K) p = ⟪H, K⟫_ℝ
  speed (H : Herm ι) : dist (b.plus H) 0 = ‖H‖
  add (x : Tits X) (H K : Herm ι) :
    x.tpair (b.plus H) p + x.tpair (b.plus K) p ≤ x.tpair (b.plus (H + K)) p
  smul (x : Tits X) (H : Herm ι) {r : ℝ} (hr : 0 ≤ r) :
    x.tpair (b.plus (r • H)) p = r * x.tpair (b.plus H) p

end

class PeelGeo : Prop where
  geo {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Type} [MetricSpace X] [CAT0 X] [CompleteSpace X] {p : X} (b : Bath ι p) : TangFacts b

open PeelGeo

variable [PeelGeo] [CAT0 X] [CompleteSpace X]
  {p : X} {b : Bath ι p}
  {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {r : ℕ}

lemma plus_zero (x : Tits X) : x.tpair (b.plus 0) p = 0 := by
  simpa using (geo b).smul x 0 (le_refl 0)

lemma plus_neg (x : Tits X) (H : Herm ι) :
    x.tpair (b.plus H) p + x.tpair (b.plus (-H)) p ≤ 0 := by
  simpa [plus_zero] using (geo b).add x H (-H)

lemma plus_sum {α : Type} (x : Tits X) (H : α → Herm ι) (s : Finset α) :
    ∑ i ∈ s, x.tpair (b.plus (H i)) p ≤ x.tpair (b.plus (∑ i ∈ s, H i)) p := by
  classical
  induction s using Finset.induction with
  | empty => simp [plus_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans ((geo b).add ..)

section
omit [PeelGeo] [CAT0 X] [CompleteSpace X]

private lemma exists_frame {x y : Fin r → Vec ι}
    (hx : LinearIndependent ℂ x) (hy : LinearIndependent ℂ y) :
    ∃ F : Frame ι, ∀ i, ev (star F) (x i) = y i := by
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((Module.Basis.span hx).equiv (.span hy) (.refl _))
  let L := Matrix.toLpLin (m := ι) (n := ι) (R := ℂ) 2 2
  let A := L.symm e.toLinearMap
  let B := L.symm e.symm.toLinearMap
  have hA : Matrix.toLpLin 2 2 A = e.toLinearMap := L.apply_symm_apply _
  have hB : Matrix.toLpLin 2 2 B = e.symm.toLinearMap := L.apply_symm_apply _
  have hAB : A * B = 1 := by
    apply (Matrix.toLpLin 2 2).injective
    rw [Matrix.toLpLin_mul, hA, hB, Matrix.toLpLin_one]
    ext z : 1
    exact e.apply_symm_apply _
  have hBA : B * A = 1 := by
    apply (Matrix.toLpLin 2 2).injective
    rw [Matrix.toLpLin_mul, hA, hB, Matrix.toLpLin_one]
    ext z : 1
    exact e.symm_apply_apply _
  let G : Frame ι := ⟨A, B, hAB, hBA⟩
  refine ⟨star G, fun i => ?_⟩
  rw [star_star, show ev G = _ from hA]
  have hi := he (Module.Basis.span hx i)
  rw [Module.Basis.equiv_apply] at hi
  simpa using hi.symm

def joint (g : Graph b M) (u : Module.Basis (Fin r) ℂ M) (A : M →ₗ[ℂ] Vec ι) : Tits X :=
  g.ep u (A ∘ u)

omit [DecidableEq ι] in
lemma ind {A : M →ₗ[ℂ] Vec ι} (hA : Function.Injective A)
    {d : Fin r → M} (hd : LinearIndependent ℂ d) :
    LinearIndependent ℂ (A ∘ d) :=
  hd.map' A (LinearMap.ker_eq_bot.mpr hA)

variable (g : Graph b M) (u : Module.Basis (Fin r) ℂ M) {A : M →ₗ[ℂ] Vec ι}

lemma joint_sq (hA : Function.Injective A) :
    dist (joint g u A) 0 ^ 2 = r :=
  g.sq _ (ind hA u.linearIndependent)

lemma line_sq (v : M) {x : Vec ι} (hx : x ≠ 0) : dist (g.line v x) 0 ^ 2 = 1 := by
  rw [Graph.line, g.sq _ (linearIndependent_unique_iff.mpr hx), Nat.cast_one]

private lemma joint_nest (hA : Function.Injective A)
    {s : ℕ} (d : Fin s → M) (hd : LinearIndependent ℂ d) :
    s ≤ pairing (g.ep d (A ∘ d)) (joint g u A) := by
  apply g.nest d (ind hA hd) u (ind hA u.linearIndependent)
  intro i
  refine ⟨u.repr (d i), u.sum_repr _, ?_⟩
  simpa only [map_sum, map_smul, Function.comp_apply] using congrArg A (u.sum_repr (d i))

private lemma joint_eq (hA : Function.Injective A)
    {s : ℕ} (d : Module.Basis (Fin s) ℂ M) :
    joint g u A = joint g d A := by
  have hn : (r:ℝ) ≤ pairing (joint g u A) (joint g d A) :=
    joint_nest g d hA _ u.linearIndependent
  have hn' : (s:ℝ) ≤ pairing (joint g d A) (joint g u A) :=
    joint_nest g u hA _ d.linearIndependent
  rw [pairing_comm] at hn'
  apply dist_eq_zero.mp
  have h := dist_sq_eq (joint g u A) (joint g d A)
  rw [joint_sq _ _ hA, joint_sq _ _ hA] at h
  nlinarith

end

variable (g : Graph b M) (u : Module.Basis (Fin r) ℂ M) {A : M →ₗ[ℂ] Vec ι}

lemma joint_lower (hA : Function.Injective A)
    {s : ℕ} (d : Fin s → M) (hd : LinearIndependent ℂ d) :
    s ≤ (g.ep d (A ∘ d)).tpair (joint g u A) p :=
  (joint_nest g u hA d hd).trans ((geo b).lower ..)

lemma joint_lower_line (hA : Function.Injective A) {v : M} (hv : v ≠ 0) :
    1 ≤ (g.line v (A v)).tpair (joint g u A) p := by
  simpa only [Nat.cast_one, Graph.line, Function.comp_def] using
    joint_lower g u hA (fun _ : Fin 1 => v) (linearIndependent_unique_iff.mpr hv)

lemma joint_common
    {Y : Type} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y]
    {q : Y} {c : Bath ι q} {h : Graph c M}
    (hc : Common g h) (hA : Function.Injective A) (H : Herm ι) :
    (joint g u A).tpair (b.plus H) p = (joint h u A).tpair (c.plus H) q := by
  obtain ⟨s, d, x, hx, he⟩ := hc
  obtain ⟨F, hF⟩ := exists_frame hx (ind hA d.linearIndependent)
  have hr (P : Point ι) :
      (joint g d A).busemann p (b.pt P) = (joint h d A).busemann q (c.pt P) := by
    have h₁ := g.frame d hx F 1 P
    have h₂ := h.frame d hx F 1 P
    rw [funext hF] at h₁ h₂
    rw [b.pt_one] at h₁
    rw [c.pt_one] at h₂
    rw [joint, joint, ← h₁, ← h₂, (geo b).coco, (geo c).coco (h.ep ..), he, he]
  rw [joint_eq g u hA d, joint_eq h u hA d]
  unfold Tits.tpair
  congr 2
  funext t
  rcases le_total 0 t with ht|ht
  · rw [b.ray_plus _ ht, c.ray_plus _ ht, hr]
  · have hr' := hr 1
    rw [b.pt_one, c.pt_one] at hr'
    rw [Tits.ray_nonpos _ _ ht, Tits.ray_nonpos _ _ ht, hr']

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
