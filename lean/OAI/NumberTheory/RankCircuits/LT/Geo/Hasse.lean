module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Side
public import OAI.NumberTheory.RankCircuits.LT.CFT.Seam
public import Mathlib.Algebra.QuadraticAlgebra.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto
open scoped Matrix

variable {R S : Type} [CommRing R] [CommRing S]

/-- The first-column eigenvalue intertwines cyclic products for commuting inputs. -/
private theorem solve_root {σ : R →+* R} {τ : S →+* S}
    (p : Reed R) (j : R →+* S) (hj : ∀ x, τ (j x) = j (σ x))
    {z} (hz : z*z = j p.a + j p.b*z) (fixz : τ z = z)
    {n δ} (h : bfold (GL2.map σ) n δ = p.mat) (cm : Commute δ p.mat) :
    ∃ x, bfold τ n x = z := by
  let L (y : GL2 R) := j y.a + z * j y.c
  have σL (y) : L (GL2.map σ y) = τ (L y) := by simp [L, hj, fixz]
  obtain ⟨hb,hd⟩ := p.column (cm.map GL2.mat)
  change δ.b = p.a * δ.c at hb
  change δ.d = δ.a + p.b * δ.c at hd
  have prod (y) : L (δ*y) = L δ * L y := by
    simp [L,hb,hd]
    linear_combination -(j δ.c * j y.c) * hz
  have map (m) : bfold τ m (L δ) = L (bfold (GL2.map σ) m δ) := by
    induction m with
    | zero => simp [bfold_zero,L]
    | succ m ih => rw [bfold_succ',bfold_succ',bfold_map_self,bfold_map_self,prod,σL,ih]
  exact ⟨L δ,by rw [map,h]; simp [L,Reed.mat]⟩

open QuadraticAlgebra

private def regular (p : Reed R) : QuadraticAlgebra R p.a p.b →* Pane R where
  toFun x := !![x.re,p.a*x.im; x.im,x.re+p.b*x.im]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring

/-- Converse via regular representation. -/
private theorem regular_solves (p : Reed R) {σ : R →+* R}
    (ha : σ p.a = p.a) (hb : σ p.b = p.b)
    (τ : QuadraticAlgebra R p.a p.b →+* QuadraticAlgebra R p.a p.b)
    (ht : ∀ u, τ u = ⟨σ u.re,σ u.im⟩)
    {n u} (hu : IsUnit u) (h : bfold τ n u = ω) :
    ∃ δ, bfold (GL2.map σ) n δ = p.mat := by
  obtain ⟨c,hc⟩ := hu.map (regular p)
  refine ⟨GL2.ofGL c, GL2.mat_injective ?_⟩
  have e (x) : regular p (τ x) = σ.mapMatrix (regular p x) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [regular,ht,RingHom.mapMatrix_apply,ha,hb]
  rw [map_bfold GL2.mat (τ := σ.mapMatrix) (fun _ => GL2.mat_map ..),GL2.mat_ofGL,hc,
    ← map_bfold _ e,h]
  simp [regular,Reed.mat,GL2.mat_eq]

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {t : Flight F E} (q : Token t)

namespace Aux

local instance (K : Type) [Field K] [NumberField K] {a b : K}
    [Fact (∀ x, x ^ 2 ≠ a + b*x)] : NumberField (QuadraticAlgebra K a b) :=
  NumberField.of_module_finite K _

private abbrev lo (q : Token t) := QuadraticAlgebra F q.p.a q.p.b
private abbrev hi (q : Token t) := QuadraticAlgebra E (t.i q.p.a) (t.i q.p.b)

local instance : Fact (∀ x, x ^ 2 ≠ t.i q.p.a + t.i q.p.b * x) := ⟨q.irreducible⟩
local instance : Fact (∀ x, x ^ 2 ≠ q.p.a + q.p.b * x) :=
  ⟨fun x h => q.irreducible (t.i x) (by rw [← map_pow,h,map_add,map_mul])⟩

private def inc : lo q →+* hi q where
  toFun u := ⟨t.i u.re,t.i u.im⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_add' x y := by ext <;> simp

private def rot : hi q ≃+* hi q where
  toFun u := ⟨t.σ u.re,t.σ u.im⟩
  invFun u := ⟨t.σ.symm u.re,t.σ.symm u.im⟩
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_add' x y := by ext <;> simp

private theorem order : orderOf (rot q) = t.d := by
  have eq (n : ℕ) (u) :
      (rot q ^ n) u = ⟨(t.σ ^ n) u.re,(t.σ ^ n) u.im⟩ := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change rot q ((rot q ^ n) u) = _
      rw [ih]; rfl
  rw [← t.order]
  apply Nat.dvd_antisymm <;> rw [orderOf_dvd_iff_pow_eq_one]
  · exact RingEquiv.ext fun u => by rw [eq,pow_orderOf_eq_one]; rfl
  · exact RingEquiv.ext fun x => by
      have h := eq (orderOf (rot q)) ⟨x,0⟩
      rw [pow_orderOf_eq_one] at h
      exact congrArg re h.symm

private def trip : Flight (lo q) (hi q) where
  i := inc q
  σ := rot q
  d := t.d
  prime := t.prime
  order := order q
  fixed x := by
    constructor
    · intro h
      obtain ⟨a,ha⟩ := (t.fixed x.re).mp (congrArg re h)
      obtain ⟨b,hb⟩ := (t.fixed x.im).mp (congrArg im h)
      exact ⟨⟨a,b⟩,QuadraticAlgebra.ext ha hb⟩
    · rintro ⟨u,rfl⟩
      exact QuadraticAlgebra.ext (t.σ_i u.re) (t.σ_i u.im)

private theorem omega_map : (trip q).i ω = ω :=
  QuadraticAlgebra.ext (map_zero t.i) (map_one t.i)

private theorem local_sol (r) {δ} (sol : (Side.up t).SolvesB q r δ) :
    ∃ x, (trip q).NB r x = B.diag r ω := by
  let p := (q.loc r).map (B.map r t.i)
  have h : bfold (GL2.map (B.map r t.job)) t.d δ = p.mat :=
    sol.trans ((q.loc r).map_mat _)
  have cm : Commute δ p.mat := by
    unfold p
    rw [← Reed.map_mat]
    exact ((Side.up t).sailB r).comm sol
  let j := algebraMap E (hi q)
  have hj (x) : (trip q).σ (j x) = j (t.σ x) :=
    QuadraticAlgebra.ext rfl (map_zero t.σ)
  have hj' (x) : B.map r (trip q).job (B.map r j x) = B.map r j (B.map r t.job x) := by
    ext
    simp
    congr 1
    ext
    simp [hj]
  let z : B (hi q) r := B.diag r ω
  have e : z*z = B.map r j p.a + B.map r j p.b * z := by
    simp only [p,Token.loc,z,Reed.map_a, Reed.map_b,B.map_diag]
    rw [← map_mul, ← map_mul, ← map_add]
    congr 1
    ext <;> simp [j]
  have fixz : B.map r (trip q).job z = z := by
    unfold z
    rw [B.map_diag]
    rw [← omega_map q, Flight.job_i]
  obtain ⟨x,hx⟩ := solve_root p _ hj' e fixz h cm
  use x
  apply (B.map_isometry r (trip q).i).injective
  rw [Flight.i_NB, B.map_diag, omega_map, ← bfold_comm]
  exact hx

private theorem global_sol [CFT.Global] (loc : ∀ r, ∃ δ, (Side.up t).SolvesB q r δ) :
    ∃ δ, (Side.up t).Solves q δ := by
  obtain ⟨u,hu⟩ := CFT.Global.hasse (trip q) ω fun r => (loc r).elim fun _ => local_sol q r
  have cert : bfold (trip q).job t.d u = ω := by
    change bfold (trip q).job (trip q).d u = ω
    rw [bfold_comm, ← Flight.i_N, hu, omega_map]
  have un : IsUnit u := isUnit_iff_ne_zero.mpr fun h => by
    obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero t.prime.ne_zero
    rw [en,bfold_succ', h, zero_mul] at cert
    exact zero_ne_one (congrArg im cert)
  obtain ⟨δ,hδ⟩ := regular_solves (q.p.map t.i) (t.job_i _) (t.job_i _) (trip q).job
    (fun _ => rfl) un cert
  exact ⟨δ,hδ.trans (q.p.map_mat _).symm⟩

end Aux

theorem hasse [CFT.Global] (loc : ∀ r, ∃ δ, (Side.up t).SolvesB q r δ) :
    ∃ δ, (Side.up t).Solves q δ := Aux.global_sol q loc

end OAI.NumberTheory.RankCircuits.LT.Geo
