module

public import OAI.NumberTheory.ShaAV.Projectivize.Frame
public import OAI.NumberTheory.ShaAV.Projectivize.LocalRat
import OAI.NumberTheory.ShaAV.Projectivize.Cramer
import Mathlib.Tactic.Abel

/-!
# Encoding translates of the chart

Apply the moving rational functions construction to the field coordinates
of all the chart functions `cᵢ(x − t)` (with parameter `x`, and variable
`t`). The required regular dependence on `x` follows from the local formulas
and Cramer.
-/

@[expose] public section

noncomputable section

namespace SAV.Projectivize.Chart

open Filter Topology MvPolynomial

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

variable (B : Chart G)

/-- Translated coordinate function (with sign). -/
def transCoord (x : G) (i : B.ι) : B.K := B.germ (fun t => B.c (x-t) i)

lemma sp_transCoord {x t : G} (h : x-t ∈ B.U) (i : B.ι) :
    B.Sp t (B.transCoord x i) (B.c (x-t) i) :=
  (B.reg_leftSub h i).sp

namespace Frame

variable {B} (d : Frame B)

/-- One denominator, and numerators for coefficients in the field basis. -/
abbrev J := Option (B.ι × d.I)

def entries (x : G) : d.J → d.F
  | none => 1
  | some (i, k) => d.basis.coord k (B.transCoord x i)

/-- The data represented by a polynomial tuple. -/
def Presents (x : G) (p : d.J → MvPolynomial d.σ ℂ) : Prop :=
  Cross (d.entries x) (d.φ ∘ p)

private noncomputable def rhs (a : G) (p : MvPolynomial (B.ι ⊕ B.ι) ℂ) (y : G) : B.K :=
  aeval (Sum.elim (algebraMap ℂ B.K ∘ B.c (y+a)) B.coord) p

private lemma rhs_sp (a y : G) {t : G} (ht : t ∈ B.U) (p : MvPolynomial (B.ι ⊕ B.ι) ℂ) :
    B.Sp t (rhs a p y) (eval (Sum.elim (B.c (y+a)) (B.c t)) p) := by
  refine .poly ?_ p
  rintro (i | i)
  · exact .const _
  · exact B.sp_coord ht i

private lemma rhs_local {x a : G} (ha : x+a ∈ B.U)
    (p : MvPolynomial (B.ι ⊕ B.ι) ℂ) (k : d.I) (b : B.K) :
    B.LocalRat d.φ x (fun y => d.basis.coord k (rhs a p y * b)) := by
  unfold rhs
  induction p using MvPolynomial.induction_on generalizing b with
  | C c =>
    simp only [aeval_C]
    exact B.localRat_const d.φ d.frac x _
  | add p q hp hq =>
    simp only [map_add, add_mul]
    exact FracAt.add (hp b) (hq b)
  | mul_X p i hp =>
    rcases i with i | i
    · simp only [map_mul, aeval_X, Sum.elim_inl, Function.comp_apply]
      refine (FracAt.mul (B.localRat_reg d.φ (B.reg_translate ha i)) (hp b)).congr ?_
      refine .of_forall fun y => ?_
      simp only [Pi.mul_apply]
      rw [← smul_eq_mul, ← map_smul, Algebra.smul_def,
        ← IsScalarTower.algebraMap_apply, ← mul_assoc]
      rw [mul_comm (algebraMap ℂ B.K _)]
    · simp only [map_mul, aeval_X, Sum.elim_inr, mul_assoc]
      exact hp _

private lemma entries_local (x : G) (j : d.J) :
    B.LocalRat d.φ x (fun y => d.entries y j) := by
  rcases j with _ | ⟨i, k⟩
  · exact B.localRat_const d.φ d.frac x 1
  obtain ⟨a, ha⟩ := B.move x
  obtain ⟨z, hz, hz'⟩ := (B.generic_U.and ((B.tendsto_leftSub x).eventually B.generic_U)).exists
  have e (y t : G) : y+a-t + -a = y-t := by abel
  obtain ⟨p, q, hq, he⟩ := B.sub_local (x+a) z (-a) ha hz (by rwa [e]) i
  refine FracAt.field_cramer d.basis (pure_le_nhds x) (d.rhs_local ha (q*q))
    ?_ (d.rhs_local ha (q*p)) (f := fun y => B.transCoord y i) ?_ k
  · exact (rhs_sp a x hz _).ne (by rw [map_mul]; exact mul_ne_zero hq hq)
  · filter_upwards [(B.continuous_translate a).continuousAt (B.isOpen.mem_nhds ha)] with y hy
    apply B.sp_ext
    filter_upwards [B.generic_U, (B.tendsto_leftSub y).eventually B.generic_U] with t ht ht'
    refine ⟨_, (rhs_sp a y ht _).mul (B.sp_transCoord ht' _), ?_⟩
    have he' := he (y+a) hy t ht (by rwa [e])
    rw [e] at he'
    have sp := rhs_sp a y ht (q*p)
    rw [map_mul] at sp ⊢
    by_cases h : eval (Sum.elim (B.c (y+a)) (B.c t)) q = 0
    · rw [h, zero_mul] at sp ⊢
      rw [zero_mul]
      exact sp
    rw [mul_assoc, he' h]
    exact sp

lemma moving : B.Moving d.Presents := by
  refine B.moving_of_localRat d.φ d.inj d.entries (fun x => ?_) d.entries_local
  exact Function.ne_iff.mpr ⟨none, one_ne_zero⟩

abbrev Tuple := d.J → MvPolynomial d.σ ℂ

/-- Evaluate the denominator at `t`. -/
def den (t : G) (p : d.Tuple) : ℂ :=
  eval (B.c t ∘ d.coord) (p none)

/-- Evaluate a numerator at `t`. -/
def num (t : G) (i : B.ι) (p : d.Tuple) : ℂ :=
  ∑ k : d.I, eval (B.c t ∘ d.coord) (p (some (i,k))) * ((d.word k).map (B.c t)).prod

private lemma sp_φ {t : G} (ht : t ∈ B.U) (r : MvPolynomial d.σ ℂ) :
    B.Sp t (d.φ r : B.K) (eval (B.c t ∘ d.coord) r) := by
  rw [d.eval_field]
  exact .poly (fun _ => B.sp_coord ht _) _

private lemma sp_num {t : G} (ht : t ∈ B.U) (i : B.ι) (p : d.Tuple) :
    B.Sp t (∑ k, d.φ (p (some (i,k))) • d.basis k) (d.num t i p) := by
  have hword (w : List B.ι) : B.Sp t (w.map B.coord).prod (w.map (B.c t)).prod := by
    induction w with
    | nil => exact .one
    | cons i _ ih => simpa using (B.sp_coord ht i).mul ih
  unfold num
  apply Sp.sum
  intro k
  rw [d.basis_eq]
  exact (d.sp_φ ht _).mul (hword _)

variable {d} {x : G} {p : d.Tuple}

lemma Presents.eq (h : d.Presents x p) (j : d.J) :
    d.φ (p j) = d.entries x j * d.φ (p none) :=
  (one_mul _).symm.trans (h none j)

/-- The decoding rule. -/
lemma Presents.recover (h : d.Presents x p) {t : G} (ht : t ∈ B.U)
    (hx : x-t ∈ B.U) (i : B.ι) :
    d.den t p * B.c (x-t) i = d.num t i p := by
  have sp : B.Sp t (d.φ (p none) • B.transCoord x i) _ :=
    (d.sp_φ ht _).mul (B.sp_transCoord hx i)
  have eq : d.φ (p none) • B.transCoord x i =
      ∑ k, d.φ (p (some (i,k))) • d.basis k := by
    rw [← d.basis.sum_repr (B.transCoord x i), Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_comm, h.eq (some (i,k))]
    rfl
  rw [eq] at sp
  exact sp.unique (d.sp_num ht i p)

lemma presents_of_recover (h : ∀ t ∈ B.U, x-t ∈ B.U → ∀ i : B.ι,
    d.den t p * B.c (x-t) i = d.num t i p) : d.Presents x p := by
  refine .of_mul (d.φ (p none)) ?_
  rintro (_ | ⟨i, k⟩)
  · exact (one_mul _).symm
  have e : d.φ (p none) • B.transCoord x i =
      ∑ k, d.φ (p (some (i,k))) • d.basis k := by
    apply B.sp_ext
    filter_upwards [B.generic_U, (B.tendsto_leftSub x).eventually B.generic_U] with t ht hx
    refine ⟨_, ?_, d.sp_num ht i p⟩
    rw [← h t ht hx]
    exact (d.sp_φ ht _).mul (B.sp_transCoord hx i)
  classical
  change d.φ (p (some (i,k))) = d.basis.coord k (B.transCoord x i) * d.φ (p none)
  rw [mul_comm, ← smul_eq_mul, ← map_smul, e, map_sum]
  simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma Presents.generic_ne (h : d.Presents x p) (hp : p ≠ 0) :
    ∀ᶠ t in B.generic, d.den t p ≠ 0 := by
  have hne : (d.φ (p none) : B.K) ≠ 0 := by
    intro he
    apply hp
    funext j
    apply d.inj
    rw [h.eq j, show d.φ (p none) = 0 from Subtype.ext he, mul_zero, Pi.zero_apply, map_zero]
  filter_upwards [B.generic_U, B.generic_sp_ne hne] with t ht hs
  obtain ⟨z, hz, hn⟩ := hs
  unfold den
  exact hz.unique (d.sp_φ ht _) ▸ hn

lemma Presents.map (h : d.Presents x p)
    {σ : ℂ ≃+* ℂ} {g : G ≃+ G} (hg : B.Compatible σ g) :
    d.Presents (g x) (fun j => MvPolynomial.map (σ : ℂ →+* ℂ) (p j)) := by
  apply presents_of_recover
  intro t
  obtain ⟨t, rfl⟩ := g.surjective t
  rw [← map_sub, hg.mem, hg.mem]
  intro ht hx i
  have e := congrArg (σ : ℂ →+* ℂ) (h.recover ht hx i)
  simp only [den, num, map_mul, map_sum, map_eval, map_list_prod, List.map_map] at e
  unfold den num
  rw [hg.coord t ht, hg.coord _ hx]
  exact e

end Frame

end SAV.Projectivize.Chart
