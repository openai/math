module

public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Model
public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Defs

/-!
# Dlog symbols: interface

Further structure on a modular curve model for modular L-values:

* An auxiliary projection of the elliptic scheme `E` to the relative
  projective line, of degree two.
* Unit symbols, given by regular functions on `E` off the marked
  sections and by patterns for forming antisymmetric products of their
  pullbacks on powers of `E`. With cyclotomic coefficients.
* An exact Eisenstein series formula for the dlog, stated pointwise on
  the uniformizing domain, avoiding differential-geometric prerequisites
  and convention choices.

These properties are collected into `CycleModel`, and `CycleModels`
is the existence statement to prove.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

variable {M : ℕ}

/-- Projection and auxiliary chart near branch. `xi` by itself projects
to the *absolute* projective line. -/
structure KummerChart (S : Model M) where
  xi : S.E.alg.X ⟶ PSpace (Fin 2)
  xi_eq_iff {y : S.Y.X.pt ℂ} (x x' : S.E.pt y) :
    xi.pt x.val = xi.pt x'.val ↔ x = x' ∨ x = -x'
  xi_surj (y : S.Y.X.pt ℂ) :
    Function.Surjective (fun x : S.E.pt y => xi.pt x.val)

  /-- Absolute open containing all branch values. -/
  safe : (PSpace (Fin 2)).Opens
  mem_safe {y : S.Y.X.pt ℂ} {x : S.E.pt y} :
    -x = x → xi x.val.support ∈ safe

  g : (S.Y.X ⨯ PSpace (Fin 2)).Raw
  t : S.E.alg.X.Raw
  reg_g (p) : (prod.snd : (S.Y.X ⨯ PSpace (Fin 2)) ⟶ _) p ∈ safe → (S.Y.X ⨯ PSpace (Fin 2)).RegAt p g
  reg_t (p) : xi p ∈ safe → S.E.alg.X.RegAt p t
  t_sq (p) : xi p ∈ safe → t p ^ 2 = (prod.lift S.E.alg.π xi).rawMap g p
  t_odd {y : S.Y.X.pt ℂ} (x : S.E.pt y) :
    xi x.val.support ∈ safe → (-x).val.eval t = - x.val.eval t
  t_zero {y : S.Y.X.pt ℂ} (x : S.E.pt y) :
    xi x.val.support ∈ safe → (x.val.eval t = 0 ↔ -x = x)
  /-- Simple at the branch. -/
  deriv_t (z : ℍ) (w : ℂ) :
    -(S.exp z w) = S.exp z w → deriv (fun v => (S.exp z v).val.eval t) w ≠ 0

/-- An index gives a wedge of m+1 units. -/
abbrev CycleIndex (M m : ℕ) : Type :=
  Equiv.Perm (Fin m) × (Fin (m+1) → ZMod M)


/-- The unit `edge m (i.2 k)` will be evaluated at vertex k minus vertex
`tail i k`. The unit can itself depend on `m`: in the degenerate case
`m=0` we use a different function (regularization). -/
structure EdgeData (S : Model M) where
  edge (m : ℕ) (b : ZMod M) : S.E.alg.X.Raw
  edge_unit (m : ℕ) (b : ZMod M) (x : S.E.alg.X) :
    (m = 0 ∨ ∀ a, x ∉ Set.range (S.P a)) →
    S.E.alg.X.RegAt x (edge m b) ∧ IsUnit (edge m b x)
  tail {m : ℕ} (i : CycleIndex M m) (k : Fin (m+1)) : Fin (m+1)
  tail_ne {m : ℕ} (hm : m ≠ 0) (i : CycleIndex M m) (k : Fin (m+1)) :
    tail i k ≠ k
  coef {m : ℕ} (r : ZMod M) (i : CycleIndex M m) : ℂ
  coef_galois {m : ℕ} (σ : ℂ ≃+* ℂ) (a : ZMod M)
      (ha : ∀ w : ℂ, w ^ M = 1 → σ w = w ^ a.val)
      (r : ZMod M) (i : CycleIndex M m) :
    σ (coef r i) = coef (a * r) i

variable {m : ℕ}

/-- Coordinate zero holds the modular parameter, not a vertex coordinate. -/
def vertex (p : Fin (m+1) → ℂ) (k : Fin (m+1)) : ℂ :=
  if k = 0 then 0 else p k

def EdgeData.value {S : Model M} (D : EdgeData S)
    (i : CycleIndex M m) (k : Fin (m+1)) (p : Fin (m+1) → ℂ) : ℂ :=
  (S.exp (ofComplex (p 0)) (vertex p k - vertex p (D.tail i k))).val.eval
    (D.edge m (i.2 k))

/-- Analytic identity on the open of the fiber power where no difference
of distinct vertices is marked. -/
def EdgeData.Formula {S : Model M} (D : EdgeData S) : Prop :=
  ∀ [NeZero M] {m : ℕ} {r s : ZMod M}, r ≠ 0 → s ≠ 0 →
    ∀ (p : Fin (m+1) → ℂ), 0 < (p 0).im →
      (∀ k l, k ≠ l → ∀ b, (S.exp (ofComplex (p 0)) (vertex p k - vertex p l)).val ≠
        (S.P b).pt (S.u (ofComplex (p 0))).val) →
      ∀ (v : Fin (m+1) → Fin (m+1) → ℂ),
      ∑ i : CycleIndex M m,
          (D.coef r i - D.coef s i) * (Matrix.of (fun k j =>
            fderiv ℂ (D.value i k) p (v j) / D.value i k p)).det =
        Rankin.eis m r s (p 0) / tatePeriod * (Matrix.of (fun k j => v j k)).det

structure CycleModel (M : ℕ) extends Model M where
  kummer : KummerChart toModel
  data : EdgeData toModel
  formula : data.Formula

class CycleModels : Prop where
  exists_cycleModel (M : ℕ) (hM : 5 ≤ M) : Nonempty (CycleModel M)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
