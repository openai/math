module
public import OAI.NumberTheory.ShaAV.MX.Loc.Peaks
public import OAI.NumberTheory.ShaAV.MX.Loc.Packet
public import OAI.NumberTheory.ShaAV.Inf.Fraction

/-!
## Off-block rank estimate at a given scale

Here we apply the packet multiplication lemma. The column space absorbing
the cutoff modification consists of forms of slightly higher degree,
with coefficients also allowed to depend on a probe variable. We check
that multiplying our columns by peak ratios passes to the evaluations on
the packets as desired. Only a dimension bound on that space is required.
-/

@[expose] public section
noncomputable section
namespace SAV.MX.Loc
open Finset Real MvPowerSeries Module Classical

/-- Degree, probe length, rank fraction etc are suitable for localization.
`D` = original forms degree; `N` = peak power. -/
structure Scale (X : PV) (n : ℕ) {ι B σ : Type} [Fintype ι] (q : Rows ι B σ)
    (L : ℝ) (D N k : ℕ) (ε τ R : ℝ) : Prop where
  eps : 0 < ε
  eps_le : ε ≤ 1
  radius : 0 < R
  power : exp (L^4) ≤ N
  large : L^5 ≤ τ
  mesh : τ * L^10 ≤ N * (gap n ε R)^2
  degree : ∀ i, ((q.idx i).degree : ℝ) ≤ τ
  card : (Fintype.card ι : ℝ) ≤ exp τ
  room : (k : ℝ) * finrank ℂ (X.forms (D+N)) ≤ (1 + ε / 2) * Fintype.card ι

namespace ArrayData

variable {X : PV} {S : Type} [Fintype S] {n : ℕ} (G : ArrayData X S n)

/-- Arcs and factors for evaluation on one side. -/
structure Sample (B σ : Type) where
  point : B → S
  arc : B → X.Arc σ
  fits : ∀ x, G.Fits (point x) (arc x)
  factor : B → MvPowerSeries σ ℂ

variable {G} {B σ ι : Type} {D N k : ℕ} {ε τ R : ℝ}

/-- Readout at all packets of one column, with `p` used to place
the column in a probe shift if desired. -/
def Sample.read (A : G.Sample B σ) (q : Rows ι B σ) (D : ℕ)
    (p : MvPowerSeries σ ℂ) (f : X → ℂ) (i : ι) : ℂ :=
  coeff (q.idx i) ((A.arc (q.site i)).form D f * A.factor (q.site i) * p)

private def enlarged (A : G.Sample B σ) (D N : ℕ) (p : Fin k → MvPowerSeries σ ℂ) (x : B) :
    (Fin k → X.forms (D+N)) →ₗ[ℂ] MvPowerSeries σ ℂ where
  toFun v := (∑ i, (A.arc x).formLinear (D+N) (v i) * p i) *
    A.factor x * ((A.arc x).form N (G.burst N univ))⁻¹
  map_add' v w := by simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_mul_assoc,
    ← smul_sum]

private def mulBurst (G : ArrayData X S n) (N : ℕ) (f : X.forms D) (j : Fin k)
    (s : Finset S) : Fin k → X.forms (D+N) :=
  Pi.single j ⟨f.val * G.burst N s, X.mul_mem f.property (G.burst_mem ..)⟩

private lemma enlarged_mulBurst (A : G.Sample B σ) (N : ℕ) (p : Fin k → MvPowerSeries σ ℂ)
    (x : B) (f : X.forms D) (j : Fin k) (s : Finset S) :
    enlarged A D N p x (G.mulBurst N f j s) =
      ((A.arc x).form D f * A.factor x * p j) *
      ((A.arc x).form N (G.burst N s) * ((A.arc x).form N (G.burst N univ))⁻¹) := by
  simp only [enlarged, LinearMap.coe_mk, AddHom.coe_mk, mulBurst]
  rw [sum_eq_single j _ (by simp), Pi.single_eq_same, PV.Inf.formLinear_apply,
    PV.Inf.form_mul _ f.property (G.burst_mem ..)]
  · ring
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, map_zero, zero_mul]

variable [Finite σ] (hc : G.Cutoff)
include hc

private lemma enlarged_univ (A : G.Sample B σ) (hN : exp (G.L^4) ≤ N)
    (p : Fin k → MvPowerSeries σ ℂ) (x : B) (f : X.forms D) (j : Fin k) :
    enlarged A D N p x (G.mulBurst N f j univ) =
      (A.arc x).form D f * A.factor x * p j := by
  have hu := hc.unit (A.fits x) N hN
  rw [enlarged_mulBurst, MvPowerSeries.mul_inv_cancel _ ((hu.map constantCoeff).ne_zero), mul_one]

variable [Fintype ι] {q : Rows ι B σ} [DecidableEq S]

private lemma enlarged_cut (A : G.Sample B σ) (sc : Scale X n q G.L D N k ε τ R)
    (p : Fin k → MvPowerSeries σ ℂ) (lab : S → S) (s : S)
    (f : X.forms D) (j : Fin k) :
    q.Cut G.e.toRingHom (exp (-4*τ)) (enlarged A D N p) (lab ∘ A.point)
      ((Padded G.pos (gap n ε R) lab) ∘ A.point) s
      (G.mulBurst N f j univ) (G.mulBurst N f j {y | lab y ≠ s}) := by
  intro x
  rw [enlarged_univ hc _ sc.power, enlarged_mulBurst]
  refine ⟨_,rfl,fun hx i => ?_⟩
  change Padded _ _ _ _ at hx
  have bound := hc.approx (A.fits x) N sc.power sc.large
    (b := gap n ε R) (by money only [sc.eps, sc.radius]) sc.mesh {y | lab y ≠ s}
    (fun y hy => by simp [hx y hy]) _ (sc.degree i)
  have h : (if A.point x ∈ ({y | lab y ≠ s} : Finset S) then 1 else 0) =
      (if (lab ∘ A.point) x = s then 0 else (1 : MvPowerSeries σ ℂ)) := by simp
  rw [h] at bound
  exact bound

/-- Off-block localization of the transfer matrix between two samples.
The source packet evaluations of the columns `f` must give the identity.
The estimates use relative weights `W` monotone in output and antitone
in input. -/
lemma localize [Nonempty S] [DecidableEq ι]
    (sc : Scale X n q G.L D N k ε τ R)
    (V : Matrix ι ι ℂ) (W : ι → ι → ℝ)
    (hw : q.Weights W) (hV : ∀ i j, ‖G.e (V i j)‖ ≤ W i j)
    (A T : G.Sample B σ)
    (f : ι → X → ℂ) (hf : ∀ j, f j ∈ X.forms D)
    (p : Fin k → MvPowerSeries σ ℂ) (ix : ι → Fin k)
    (hs : ∀ i j, A.read q D (p (ix j)) (f j) i = if i = j then 1 else 0)
    (ht : ∀ i j, T.read q D (p (ix j)) (f j) i = V i j) :
    ∃ (label : S → S) (F : Matrix ι ι ℂ),
      (∀ x, dist (G.pos x) (G.pos (label x)) ≤ R) ∧
      (F.rank : ℝ) ≤ ε * Fintype.card ι ∧
      ∀ i j, ‖(if label (T.point (q.site i)) = label (A.point (q.site j))
          then 0 else G.e (V i j)) - F i j‖ ≤ W i j * exp (-τ) := by
  obtain ⟨label,b,hn,hb,hleft,hright⟩ := padding G.pos
    (A.point ∘ q.site) (T.point ∘ q.site) sc.eps sc.eps_le sc.radius
  suffices ∃ F : Matrix ι ι ℂ, (F.rank : ℝ) ≤ ε * Fintype.card ι ∧
      ∀ i j, ‖(if label (T.point (q.site i)) = label (A.point (q.site j))
          then 0 else G.e (V i j)) - F i j‖ ≤ W i j * exp (-τ) by
    obtain ⟨F,h⟩ := this
    exact ⟨label,F,hn,h⟩
  let bf j := G.mulBurst N ⟨_,hf j⟩ (ix j)
  let ok := Padded G.pos (gap n ε R) label
  refine q.localize G.e.toRingHom V W hw hV (enlarged A D N p) (enlarged T D N p)
    (exp_pos (-4*τ)).le ?_ ?_ (label ∘ A.point) (label ∘ T.point)
    (ok ∘ A.point) (ok ∘ T.point) b hb hleft hright
    (fun j => bf j univ) (fun j => bf j {y | label y ≠ label (A.point (q.site j))})
    ?_ ?_ (fun _ => enlarged_cut hc A sc p label _ _ _)
    (fun _ => enlarged_cut hc T sc p label _ _ _)
  · rw [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul]
    exact sc.room
  · money only [sc.card, sc.large]
  · intro i j
    rw [enlarged_univ hc A sc.power]
    exact hs i j
  · intro i j
    rw [enlarged_univ hc T sc.power]
    exact ht i j

end ArrayData
end SAV.MX.Loc
