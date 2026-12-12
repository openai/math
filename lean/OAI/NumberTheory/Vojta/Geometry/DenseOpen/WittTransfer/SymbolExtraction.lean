module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.JetPullback
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.LeadingForm
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.CoordinateChange
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.GrowthBounds
import OAI.NumberTheory.ABC.Witt.Bounds
import OAI.NumberTheory.ABC.Witt.Eval
import Mathlib.LinearAlgebra.Matrix.Kronecker

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
open Filter hiding mk
open MvPolynomial OAI.NumberTheory.ABC.Witt
open Ultrafield (mk mk_rep mk_eq_mk)
variable {k G : Type} [Field k] [Field G] [Algebra k G] {U : UltraDatum k}
variable {J : Type} {s : ℕ} {E : ExtensionDatum U G}

open Module KaehlerDifferential
open scoped Kronecker

/-! ## Change of basis -/


local notation "Bss" => Basis J G Ω[G⁄k]

private def mat (s : ℕ) (b e : Bss) : Matrix (Slots s × J) (Slots s × J) G :=
  1 ⊗ₖ (e.toMatrix b).transpose

private lemma mat_apply (b e : Bss) (l l' : Slots s) (j r : J) :
    mat s b e (l, j) (l', r) = if l = l' then e.repr (b j) r else 0 := by
  rw [mat, Matrix.kronecker_apply, Matrix.one_apply]
  split
  · rw [one_mul]; rfl
  · rw [zero_mul]

private lemma mat_self [DecidableEq J] (b : Bss) : mat s b b = 1 := by
  rw [mat, Basis.toMatrix_self, Matrix.transpose_one, Matrix.one_kronecker_one]

variable [Fintype J]

private lemma mat_mul (b b' e : Bss) : mat s b b' * mat s b' e = mat s b e := by
  unfold mat
  rw [← Matrix.mul_kronecker_mul, one_mul, ← Matrix.transpose_mul, Basis.toMatrix_mul_toMatrix]

private lemma mat_unit [DecidableEq J] (b e : Bss) : IsUnit (mat s b e) :=
  ⟨⟨mat s b e, mat s e b, (mat_mul ..).trans (mat_self _), (mat_mul ..).trans (mat_self _)⟩, rfl⟩

private lemma lin_mat {R : Type} [CommRing R] (f : G → R) (hf : f 0 = 0)
    (b e : Bss) (l : Slots s) (j : J) :
    linSub ((mat s b e).map f) (X (l, j)) =
      ∑ r, C (f (e.repr (b j) r)) * X (l, r) := by
  rw [linSub_X, Fintype.sum_prod_type, Finset.sum_eq_single l]
  · simp [mat_apply]
  · intro l' _ hl
    simp [mat_apply, Ne.symm hl, hf]
  · simp

private lemma inBasis_eq (b e : Bss) :
    inBasis b e = linSub (mat s b e) := by
  ext ⟨l, j⟩ : 1
  rw [inBasis, aeval_X]
  exact (lin_mat id rfl b e l j).symm

private lemma lin_ne [DecidableEq J] (b e : Bss) {f : MvPolynomial (Slots s × J) G} (h : f ≠ 0) :
    linSub (mat s b e) f ≠ 0 := by
  intro he
  have hm := congrArg (linSub (mat s e b)) he
  rw [← AlgHom.comp_apply, ← linSub_mul, mat_mul, mat_self, linSub_one,
    AlgHom.id_apply, map_zero] at hm
  exact h hm

/-! ## Velocity polynomial family -/

variable [NeZero s]
variable {ι : k →+* WittUltraproduct U s U.k'} {c : Chart k G J}
variable {I : Type} [Fintype I]
variable (t : I → G) (pilot : ∀ i, WP I s (U.k' i))

private def velocity (F : Free E ι c) (i : U.I) : Vel E J s i :=
  waeval (fun a => (F.lift (t a)).rep i) (pilot i)

omit [Fintype J] in
private lemma velocity_degree (F : Free E ι c) {d : U.I → ℝ}
    (hd : ∀ᶠ i in U.u, Deg (energy (U.p i)) (d i) (pilot i)) :
    ∀ᶠ i in U.u, Deg (Ewt (U.p i)) (d i) (velocity t pilot F i) := by
  filter_upwards [hd, eventually_all.mpr (fun a => F.energy_lift (t a))] with i hi h
  exact hi.waeval_energy h

omit [Fintype J] in
private lemma velocity_sub {b : Chart k G J} (F : Free E ι c) (H : Free E ι b) :
    ∀ᶠ i in U.u, aeval (H.sub c i) (velocity t pilot F i) = velocity t pilot H i := by
  filter_upwards [eventually_all.mpr (fun a => H.transition F (t a))] with i h
  exact (algHom_waeval
    ((aeval (R := E.G' i) (H.sub c i)).restrictScalars (U.k' i)) _ _).trans (waeval_congr h _)

private lemma velocity_transition {b : Chart k G J} (F : Free E ι c) (H : Free E ι b) :
    ∀ᶠ i in U.u, ∀ d,
      let R := linSub ((mat s c.b b.b).map (E.red i))
        (symbol (U.p i) (velocity t pilot F i))
      AddMonoidAlgebra.coeff R d = 0 ∨
        ∃ e, AddMonoidAlgebra.coeff R d = AddMonoidAlgebra.coeff (velocity t pilot H i) e := by
  have hz : ∀ᶠ i in U.u, E.red i 0 = 0 := by
    rw [← Ultrafield.mk_eq_zero, E.mk_red, map_zero]
  filter_upwards [velocity_sub t pilot F H, hz, eventually_all.mpr (H.sub_bound c),
    eventually_all.mpr (fun l => eventually_all.mpr (fun j =>
      eventually_all.mpr (H.sub_linear c l j)))] with i he hz hx ha d
  rw [← he]
  exact symbol_transition hx _ ha _ (lin_mat _ hz c.b b.b) _ d

private lemma symbol_cost {b : Chart k G J} (F : Free E ι c) (H : Free E ι b)
    {P : U.I → ℕ} {h : G} {q : ℕ}
    (hcost : E.CostAll b.R P (fun i => Set.range (fun d =>
      E.red i h ^ (q * P i) * AddMonoidAlgebra.coeff (velocity t pilot H i) d))) :
    E.CostAll b.R P (fun i => Set.range (fun d =>
      E.red i (h ^ q) ^ P i * AddMonoidAlgebra.coeff (linSub ((mat s c.b b.b).map (E.red i))
        (symbol (U.p i) (velocity t pilot F i))) d)) := by
  have he : ∀ᶠ i in U.u, E.red i (h ^ q) = E.red i h ^ q := by
    rw [← mk_eq_mk, E.mk_red, map_pow, ← E.mk_red, ← map_pow]
    rfl
  obtain ⟨D, hD, n, hn⟩ := hcost
  refine ⟨D, hD, n, ?_⟩
  filter_upwards [hn, he, velocity_transition t pilot F H] with i hn he ht
  rintro _ ⟨d, rfl⟩
  dsimp only
  rcases ht d with hz | ⟨e, heq⟩
  · rw [hz, mul_zero]; exact zero_mem _
  · rw [heq, he, ← pow_mul]
    exact hn _ ⟨e, rfl⟩

/-! ## Extraction -/

private theorem witness (hE : E.GoodExtraction) {B : Type} [Fintype B]
    {chart : B → Chart k G J} (F : ∀ b, Free E ι (chart b)) :
    Witness (liftsOfFree F) := by
  classical
  intro I _ t pilot N q hq h P Q hd hne hcost e
  have eq : Q = fun b => velocity t pilot (F b) := by
    funext b i
    unfold velocity Q
    simp only [liftsOfFree_lift]
  rw [eq] at hne hcost
  obtain ⟨b₀, h₀⟩ := hne
  let e₀ := (chart b₀).b
  let R (i : U.I) := symbol (U.p i) (velocity t pilot (F b₀) i)
  have hR : ∀ᶠ i in U.u, R i ≠ 0 ∧ (R i).totalDegree ≤ N * P i := by
    filter_upwards [h₀, velocity_degree t pilot (F b₀) hd] with i hi hd'
    exact ⟨symbol_ne hi, symbol_degree hd'⟩
  obtain ⟨loss, hl⟩ := hE (Slots s × J) B (fun b => (chart b).R) (fun b => h b ^ q)
    (fun b => mat s e₀ (chart b).b) (fun _ => mat_unit ..) (s-1) N R hR
    (fun b => symbol_cost t pilot (F b₀) (F b) (hcost b))
  refine ⟨Finset.univ.biUnion loss, fun n => ?_⟩
  obtain ⟨f, hf, hdeg, hcoef⟩ := hl n
  have hle : n ≤ q*n := Nat.le_mul_of_pos_left n hq
  refine ⟨q*n, hle, linSub (mat s e₀ e) f, lin_ne _ _ hf,
    (totalDegree_linSub_le ..).trans (hdeg.trans ?_), ?_⟩
  · rw [mul_comm n]
    exact Nat.mul_le_mul_left _ hle
  · intro b d
    rw [inBasis_eq, ← AlgHom.comp_apply, ← linSub_mul, mat_mul, pow_mul]
    exact Submodule.span_mono (fun _ hx => Finset.mem_biUnion.mpr
      ⟨b, Finset.mem_univ _, hx⟩) (hcoef b d)

/-- Witt lifts and the symbol extraction property. -/
public theorem claim : Claim where
  scalar := scalar_lift _
  jets hι hE chart :=
    ⟨_, witness hE (fun b => Classical.choice (free_exists _ hι (chart b)))⟩

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
