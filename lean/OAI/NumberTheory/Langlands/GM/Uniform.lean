module

public import OAI.NumberTheory.Langlands.GM.Rational
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Order.Filter.FilterProduct
import OAI.NumberTheory.Langlands.GM.RationalPoints

/-!
# Uniform tuple descent
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM


namespace Uniform

open Filter Cardinal

section

open Polynomial

variable (u : Ultrafilter ℕ)

abbrev StarC := Germ (u : Filter ℕ) ℂ

def q : (ℕ → ℂ) →+* StarC u := Germ.coeRingHom _

theorem surj : Function.Surjective (q u) := Quotient.mk''_surjective

theorem eq (x y : ℕ → ℂ) : q u x = q u y ↔ x =ᶠ[(u : Filter ℕ)] y := Germ.coe_eq

theorem closed : IsAlgClosed (StarC u) := by
  apply IsAlgClosed.of_exists_root
  intro p mon irr
  obtain ⟨p,rfl⟩ := Polynomial.map_surjective _ (surj u) p
  let d := (p.map (q u)).natDegree
  have hd : 0 < d := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible irr)
  have h : p.coeff d =ᶠ[(u : Filter ℕ)] 1 := by
    rw [← eq,← coeff_map,map_one]; exact mon
  let e (i : ℕ) : (ℕ → ℂ) →+* ℂ := Pi.evalRingHom _ i
  have r (i) (hi : p.coeff d i = 1) : ∃ x, (p.map (e i)).IsRoot x := by
    apply IsAlgClosed.exists_root
    have ne : (p.map (e i)).coeff d ≠ 0 := by rw [coeff_map]; exact ne_zero_of_eq_one hi
    exact ((show (0 : WithBot ℕ) < d by exact_mod_cast hd).trans_le
      (le_degree_of_ne_zero ne)).ne'
  choose! x hx using r
  refine ⟨q u x,?_⟩
  rw [eval_map_apply,← map_zero (q u),eq]
  filter_upwards [h] with i hi
  change e i (eval x p) = 0
  rw [← eval_map_apply]
  exact hx i hi

theorem countable : Countable (alg ℂ) := by
  change Countable (alg ℂ : Set ℂ)
  rw [show (alg ℂ : Set ℂ) = {x | IsAlgebraic ℚ x} from Set.ext fun _ => mem_alg]
  exact (Algebraic.countable ℚ ℂ).to_subtype

theorem project :
    ∃ f : (ℕ → ℂ) →+* ℂ, Function.Surjective f ∧
      (∀ x ∈ alg ℂ, f (fun _ => x) = x) ∧
      (∀ x y, f x = f y ↔ x =ᶠ[(u : Filter ℕ)] y) := by
  have hc := closed u
  have := countable
  let c := (q u).comp (algebraMap ℂ (ℕ → ℂ))
  let := (c.comp (alg ℂ).subtype).toAlgebra
  have hmk : #ℂ = #(StarC u) := by
    refine le_antisymm (mk_le_of_injective c.injective)
      ((mk_le_of_surjective (surj u)).trans ?_)
    simp [mk_complex]
  have : Uncountable ℂ := by rw [←aleph0_lt_mk_iff,mk_complex]; exact aleph0_lt_continuum
  obtain ⟨g⟩ := equiv_over_countable (R := ↥(alg ℂ)) hmk
  refine ⟨g.symm.toRingEquiv.toRingHom.comp (q u), g.symm.surjective.comp (surj u),
    fun x hx => g.symm.commutes ⟨x,hx⟩, fun x y => g.symm.injective.eq_iff.trans (eq ..)⟩

end

def l : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)

def f : (ℕ → ℂ) →+* ℂ := (project (Ultrafilter.of atTop)).choose

theorem f_surj : Function.Surjective f := (project _).choose_spec.1

theorem f_const (x) (hx : x ∈ alg ℂ) : f (fun _ => x) = x :=
  (project _).choose_spec.2.1 x hx

theorem f_eq (x y) : f x = f y ↔ x =ᶠ[l] y :=
  (project (Ultrafilter.of atTop)).choose_spec.2.2 x y

variable {n : Type} [Fintype n] [DecidableEq n]

def mat : (ℕ → M n ℂ) →+* M n ℂ :=
  f.mapMatrix.comp Matrix.piRingEquiv.symm.toRingHom

theorem mat_surj : Function.Surjective (mat (n := n)) := by
  intro x
  choose y hy using fun i j => f_surj (x i j)
  exact ⟨(fun t => Matrix.of fun i j => y i j t),Matrix.ext hy⟩

theorem mat_eq (x y : ℕ → M n ℂ) : mat x = mat y ↔ x =ᶠ[l] y := by
  simp only [EventuallyEq, ← Matrix.ext_iff, eventually_all]
  exact forall_congr' fun i => forall_congr' fun j => f_eq (fun t => x t i j) _

def gl : (ℕ → Gl n ℂ) →* Gl n ℂ :=
  (mat.toMonoidHom.comp
    (MonoidHom.pi fun t => (Units.coeHom _).comp (Pi.evalMonoidHom _ t))).toHomUnits

theorem val (x : ℕ → Gl n ℂ) : (gl x).val = mat (fun t => (x t).val) := rfl

theorem gl_eq (x y : ℕ → Gl n ℂ) : gl x = gl y ↔ x =ᶠ[l] y := by
  simp only [EventuallyEq,Units.ext_iff,val,mat_eq]

theorem gl_surj : Function.Surjective (gl (n := n)) := by
  classical
  intro z
  obtain ⟨x,hx⟩ := mat_surj z.val
  obtain ⟨y,hy⟩ := mat_surj z⁻¹.val
  have h : x*y =ᶠ[l] 1 := by rw [← mat_eq,map_mul,hx,hy,map_one]; exact z.mul_inv
  have h' : y*x =ᶠ[l] 1 := by rw [← mat_eq,map_mul,hx,hy,map_one]; exact z.inv_mul
  refine ⟨(fun t => if e : x t * y t = 1 ∧ y t * x t = 1 then ⟨_,_,e.1,e.2⟩ else 1),
    Units.ext ?_⟩
  rw [val,← hx,mat_eq]
  filter_upwards [h,h'] with t a b
  rw [dite_eq_left ⟨a,b⟩]

theorem gl_const {z : Gl n ℂ} (hz : Over (alg ℂ) z) : gl (fun _ => z) = z :=
  Units.ext (Matrix.ext fun i j => f_const _ (hz i j))

theorem formula (x : ℕ → Gl n ℂ) {p : Gl n ℂ → ℂ} (hp : p ∈ formulas n (alg ℂ)) :
    p (gl x) = f (fun t => p (x t)) := by
  induction hp using Subring.closure_induction with
  | mem _ hp =>
    rcases hp with (⟨i,j,rfl⟩|⟨i,j,rfl⟩)|⟨a,ha,rfl⟩
    · rfl
    · simp only [← map_inv]; rfl
    · exact (f_const _ ha).symm
  | zero => exact (map_zero f).symm
  | one => exact (map_one f).symm
  | add _ _ _ _ h g => rw [Pi.add_apply,h,g,← map_add]; rfl
  | mul _ _ _ _ h g => rw [Pi.mul_apply,h,g,← map_mul]; rfl
  | neg _ _ h => rw [Pi.neg_apply,h,← map_neg]; rfl

open LAG

theorem mem {G : Subgroup (Gl n ℂ)} (h : Stable (alg ℂ) G)
    (hc : ZClosed ℂ (G : Set (Gl n ℂ))) (x : ℕ → Gl n ℂ) :
    gl x ∈ G ↔ ∀ᶠ t in l, x t ∈ G := by
  obtain ⟨P,hp,hq,e⟩ := h.invariant.equations hc
  change ∀ x, x ∈ G ↔ _ at e
  simp only [e,eventually_all_finite hp]
  refine forall_congr' fun p => forall_congr' fun a => ?_
  rw [formula x (hq _ a),← map_zero f,f_eq,map_zero]
  rfl

theorem exhaustion :
    ∃ E : ℕ → Subfield ℂ, (∀ t, NF (E t)) ∧
      ∀ z ∈ alg ℂ, ∀ᶠ t in l, z ∈ E t := by
  have := countable
  obtain ⟨s,hs⟩ := exists_surjective_nat (alg ℂ)
  choose E h _ hm using fun t => NF.bot.exists_field
    (fun i : Fin t => (s i).val) (fun i => mem_alg.mp (s i).property)
  refine ⟨E,h,fun z hz => ?_⟩
  obtain ⟨i,hi⟩ := hs ⟨z,hz⟩
  apply (Ultrafilter.of_le atTop)
  change ∀ᶠ t in atTop, z ∈ E t
  filter_upwards [eventually_gt_atTop i] with t ht
  have h : (s i).val ∈ E t := hm t ⟨i,ht⟩
  rwa [hi] at h

end Uniform

open _root_.OAI.NumberTheory.Langlands.GM.Uniform LAG Filter

/-- It suffices to descend one tuple at a time to some number field. -/
public theorem transverse_uniform {n : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (Gl n ℂ)} (h : Stable (alg ℂ) G)
    (hc : ZClosed ℂ (G : Set (Gl n ℂ)))
    (p : ∀ {ι : Type} [Finite ι] (y : ι → Gl n ℂ), (∀ i, Over (alg ℂ) (y i)) →
      ∀ z : Gl n ℂ, (∀ i, z * y i * z⁻¹ ∈ G) →
        ∃ a ∈ idComp ℂ G, ∀ i, Over (alg ℂ) (a * (z * y i * z⁻¹) * a⁻¹)) :
    Transverse G := by
  intro ι _ y hy
  by_contra! hn
  obtain ⟨E,e,m⟩ := exhaustion
  choose z hz nrat using fun t => hn _ (e t)
  obtain ⟨a,ha,b⟩ := p y hy (gl z) (fun i => by
    rw [← gl_const (hy i),← map_inv,← map_mul,← map_mul,Uniform.mem h hc]
    exact Eventually.of_forall fun t => hz t i)
  obtain ⟨a,rfl⟩ := gl_surj a
  rw [Uniform.mem h.component (zClosed_idComp hc)] at ha
  have g : ∀ᶠ t in l, ∀ i, Over (E t) (a t * (z t * y i * (z t)⁻¹) * (a t)⁻¹) := by
    rw [eventually_all]
    intro i
    let x := a * (z * (fun _ => y i) * z⁻¹) * a⁻¹
    have hx : Over (alg ℂ) (gl x) := by
      simpa only [x,map_mul,map_inv,gl_const (hy i)] using b i
    have hx' : ∀ᶠ t in l, Over (E t) (gl x) :=
      eventually_all.mpr fun j => eventually_all.mpr fun k => m _ (hx j k)
    filter_upwards [hx',(gl_eq _ _).mp (gl_const hx)] with t ht he
    change Over (E t) (x t)
    exact (show gl x = x t from he) ▸ ht
  have : l.NeBot := by unfold l; infer_instance
  obtain ⟨t,ht,g⟩ := (ha.and g).exists
  obtain ⟨i,ne⟩ := nrat t _ ht
  exact ne (g i)

end OAI.NumberTheory.Langlands.GM
