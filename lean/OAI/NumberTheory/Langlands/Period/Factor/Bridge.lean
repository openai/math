module

public import OAI.NumberTheory.Langlands.Period.Factor.Operators
public import OAI.NumberTheory.Langlands.PeriodDual
public import OAI.NumberTheory.Langlands.LocalWD.FrameOps
import OAI.NumberTheory.Langlands.Period.Factor.Charts

/-!
# Tensorial calibration

Supplement to P7 Group Models dictionary.
Explicit compatibility of semistable period functor with the frame language,
for tensor coordinates. `Bridge.exists_uniform`, `Bridge.exists_canonical`,
`Bridge.natural`, `Bridge.tensor`, `Bridge.normalize`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Period.Factor

open scoped TensorProduct Kronecker
open Function Module LocalWD

section Matrix

variable {k E R U V m n : Type} [Field k] [Field E] [CommRing R]
  [AddCommGroup U] [AddCommGroup V] [Module E U] [Module E V]
  [Fintype m] [Fintype n]
  (b : Basis m E U) (c : Basis n E V)

private lemma coords_tensor [Algebra k E] [Algebra k R]
    (x : PT k E U R) (y : PT k E V R) (i : m) (j : n) :
    PT.coords (b.tensorProduct c) (PT.tensor x y) (i,j) =
      PT.coords b x i * PT.coords c y j := by
  induction x using PT.induction_on with
  | zero => simp
  | add _ _ h h' =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, h, h', add_mul]
  | tmul =>
    induction y using PT.induction_on with
    | zero => simp
    | add _ _ h h' => simp only [map_add, Pi.add_apply, h, h', mul_add]
    | tmul =>
      rw [PT.tensor_tmul, PT.coords_tmul, PT.coords_tmul, PT.coords_tmul,
        Basis.tensorProduct_repr_tmul_apply, Algebra.TensorProduct.tmul_mul_tmul,
        smul_eq_mul, mul_comm (c.repr _ _)]

private lemma kron_vec {m' n' : Type} (A : Matrix m' m R) (B : Matrix n' n R)
    (x : m → R) (y : n → R) (i : m') (j : n') :
    (A ⊗ₖ B).mulVec (fun z => x z.1 * y z.2) (i,j) = A.mulVec x i * B.mulVec y j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

variable [Algebra E R]

variable (R) in
def vector (x : U) : m → R := algebraMap E R ∘ b.equivFun x

private lemma vec_inj [Nontrivial R] : Injective (vector R b) :=
  fun _ _ e => b.equivFun.injective
    (funext fun i => (algebraMap E R).injective (congrFun e i))

private lemma vec_tensor (x : U) (y : V) (i : m) (j : n) :
    vector R (b.tensorProduct c) (x ⊗ₜ[E] y) (i,j) = vector R b x i * vector R c y j := by
  simp only [vector, comp_apply, Basis.equivFun_apply, Basis.tensorProduct_repr_tmul_apply,
    smul_eq_mul, map_mul]
  exact mul_comm ..

variable [DecidableEq m]

private lemma vec_basis {n' : Type} (A : Matrix n' m R) (i : n') (j : m) :
    A.mulVec (vector R b (b j)) i = A i j := by
  simp [Matrix.mulVec, dotProduct, vector, comp_apply, Finsupp.single_apply, apply_ite]

private lemma vec_apply (f : U →ₗ[E] V) (x : U) :
    vector R c (f x) = (mat R b c f).mulVec (vector R b x) := by
  simp only [vector, Basis.equivFun_apply]
  rw [← LinearMap.toMatrix_mulVec_repr b]
  exact funext (fun i => RingHom.map_mulVec _ _ _ i)

end Matrix


variable {p : ℕ} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {h : (resChar K).val = p} [PeriodRings] [PeriodRingFacts] {r : Rigid h}
  {X Y : FRep (QpBar p) (AbsGal K)} {Z Z' : WD (QpBar p) (LocalWeil K)}
  {H : OpenSubgroup (AbsGal K)}
  (τ : base h H →ₐ[ℚ_[p]] QpBar p)
  (n : ℕ)
  (s : (P.comparison _ r).Frame X Z)
  (s' : (P.comparison _ r).Frame Y Z')

/-- Specialize the period side with an optional shift of the embedding of constants. -/
def sp : P.A p →ₐ[QpBar p] BdR p :=
  (P.eps p).comp (P.phi p ^ n).toAlgHom

def Tracked (x : Space X) (z : Z) : Prop :=
  (s.Y.map (P.eps p)).mulVec (vector _ s.c z) = sp n ∘ PT.coords s.b x

namespace Tracked

variable {s n} {x : Space X} {z z' : Z}

private lemma uniq (a : Tracked n s x z) (b : Tracked n s x z') : z = z' :=
  vec_inj _ (mv_inj (s.inv.map _) (a.trans b.symm))

private lemma natural (f : X.Hom Y) (a : Tracked n s x z) :
    Tracked n s' (PT.map f.toLinearMap LinearMap.id x) (s.map s' f z) := by
  have compat :
      s'.Y.map (P.eps p) * mat (BdR p) s.c s'.c (s.map s' f).r.toLinearMap =
      mat (BdR p) s.b s'.b f.toLinearMap * s.Y.map (P.eps p) :=
    s.natural s'.toWeilFrame _
  change (_ : Matrix _ _ (BdR p)).mulVec
    (vector _ s'.c ((s.map s' f).r.toLinearMap z)) = _
  rw [vec_apply s.c, Matrix.mulVec_mulVec, compat,
    ← Matrix.mulVec_mulVec, a, PT.coords_map_left s.b]
  rw [← map_mat (sp (p := p) n)]
  exact (eval_vec ..).symm

private lemma tensor {y : Space Y} {w : Z'}
    (a : Tracked n s x z) (b : Tracked n s' y w) :
    Tracked n (s.tensor s') (PT.tensor x y) (z ⊗ₜ[QpBar p] w) := by
  apply funext
  rintro ⟨i,j⟩
  change (((s.Y ⊗ₖ s'.Y).map (P.eps p)).mulVec
    (vector _ (s.c.tensorProduct s'.c) (z ⊗ₜ[QpBar p] w))) (i,j) =
      sp n (PT.coords (s.b.tensorProduct s'.b) (PT.tensor x y) (i,j))
  have vv : vector (BdR p) (s.c.tensorProduct s'.c) (z ⊗ₜ[QpBar p] w) =
      (fun i => vector _ s.c z i.1 * vector _ s'.c w i.2) :=
    funext fun _ => vec_tensor ..
  rw [coords_tensor, map_mul, map_kron, vv, kron_vec, a, b]
  rfl

private lemma read_constant (v : X) (a : Tracked n s (PT.tmul _ _ v 1) z) :
    vector (BdR p) s.b v = (s.Y.map (P.eps p)).mulVec (vector _ s.c z) := by
  rw [a]
  funext i
  rw [comp_apply, PT.coords_tmul]
  exact ((sp n).commutes (s.b.repr v i)).symm

end Tracked

/-- Period-to-frame transport with Frobenius shift `n`. Restrict `t` to the fiber.
On all of `D` this extension expresses projection to the factor, by `scalar`.
For WD compatibility on the fiber take a normal subgroup `H`. -/
structure Bridge where
  t : Space X →ₗ[QpBar p] Z
  bij : Bijective (t.domRestrict (fiber h X H τ))
  weil (w x) : x ∈ D h X H → t (W h X w x) = Z.r.ρ w (t x)
  mono (x) : x ∈ D h X H → Z.N (t x) = p ^ n • t (N X x)
  scalar (c x) : x ∈ D h X H →
    t (PT.rmul _ _ _ (BSt.base (gal h H) c) x) = τ c • t x
  tracks (x) : x ∈ D h X H → Tracked n s x (t x)

namespace Bridge

open ArithmeticGeometry.Langlands

variable {s s' τ n} {x : Space X} {y : Space Y}
  (b : Bridge τ n s) (b' : Bridge τ n s')

theorem map_mem (f : X.Hom Y) (hx : x ∈ fiber h X H τ) :
    PT.map f.toLinearMap LinearMap.id x ∈ fiber h Y H τ := by
  refine ⟨(mem_D ..).mpr (fun g hg => ?_), fun c => ?_⟩
  · exact (FRep.diag_map (σ := BSt.rep (pGal K p h)) (τ := BSt.rep (pGal K p h))
        f LinearMap.id g (fun _ => rfl) _).trans
      (congrArg _ ((mem_D ..).mp hx.1 _ hg))
  · refine (PT.map_rmul f.toLinearMap (AlgHom.id ..) (BSt.base (gal h H) c) x).symm.trans ?_
    rw [hx.2 c, map_smul]
    rfl

theorem tensor_mem (hx : x ∈ fiber h X H τ) (hy : y ∈ fiber h Y H τ) :
    PT.tensor x y ∈ fiber h (X.tensor Y) H τ := by
  refine ⟨(mem_D ..).mpr (fun g hg => ?_), fun c => ?_⟩
  · exact (X.diag_tensor Y (BSt.action _) g x y).trans
      (congr (congrArg (fun a => ⇑(PT.tensor a)) ((mem_D ..).mp hx.1 _ hg))
        ((mem_D ..).mp hy.1 _ hg))
  · rw [← PT.one_tmul_smul, ← map_smul, PT.one_tmul_smul, hy.2 c]
    exact (PT.tensor x).map_smul_of_tower _ _

omit [PeriodRingFacts] in
theorem constant_mem (he : ∀ g ∈ H, X.ρ g = 1) (v : X) : PT.tmul _ _ v 1 ∈ D h X H := by
  rw [mem_D]
  intro g hg
  rw [descent, FRep.diag_tmul, (BSt.action _).one, he g hg]
  rfl

theorem natural (f : X.Hom Y) (hx : x ∈ fiber h X H τ) :
    b'.t (PT.map f.toLinearMap LinearMap.id x) = s.map s' f (b.t x) :=
  (b'.tracks _ (map_mem f hx).1).uniq ((b.tracks x hx.1).natural s' f)

theorem tensor (c : Bridge τ n (s.tensor s'))
    (hx : x ∈ fiber h X H τ) (hy : y ∈ fiber h Y H τ) :
    c.t (PT.tensor x y) = b.t x ⊗ₜ[QpBar p] b'.t y :=
  (c.tracks _ (tensor_mem hx hy).1).uniq ((b.tracks x hx.1).tensor s' (b'.tracks y hy.1))

/-- Exact equivalence of the frame condition `Constant` on `e` and the normalization
on its pullback via `b.t` by constant periods (restricted to our factor, as read via
`b.scalar`). -/
theorem normalize (he : ∀ g ∈ H, X.ρ g = 1) (e : Z ≃ₗ[QpBar p] X) :
    mat (BdR p) s.c s.b e.toLinearMap = s.Y.map (P.eps p) ↔
      ∀ v : X, e (b.t (PT.tmul _ _ v 1)) = v := by
  have eq (v : X) := (b.tracks _ (constant_mem he v)).read_constant v
  constructor
  · intro hv v
    specialize eq v
    rw [← hv, ← vec_apply] at eq
    exact vec_inj _ eq.symm
  · intro h
    ext i j
    have h' := e.injective (h (e (s.c j)))
    have hv := eq (e (s.c j))
    rw [h'] at hv
    rw [← vec_basis s.c (mat _ s.c s.b _), ← vec_apply, ← vec_basis s.c (s.Y.map _)]
    exact congrFun hv i

include b in
private theorem transition (u : (P.comparison _ r).Frame X Z') :
    Nonempty (Bridge τ n u) := by
  let f := s.map u (.id _)
  let g := f.r.toLinearMap
  have gb : Bijective g := s.transition_bijective u.toWeilFrame
  refine ⟨⟨g ∘ₗ b.t, gb.comp b.bij, fun w x hx => ?_, fun x hx => ?_,
    fun c x hx => ?_, fun x hx => ?_⟩⟩
  · rw [LinearMap.comp_apply, b.weil _ _ hx]
    exact f.r.isIntertwining _ _ _ _
  · refine (f.map_N _).symm.trans ?_
    change g (Z.N (b.t x)) = _
    rw [b.mono x hx, map_nsmul]
    rfl
  · rw [LinearMap.comp_apply, b.scalar _ _ hx, map_smul]
    rfl
  · have e := (b.tracks _ hx).natural u (.id _)
    rw [Representation.IntertwiningMap.toLinearMap_id, PT.map_id] at e
    exact e

omit [PeriodRingFacts] in
private theorem sp_zero : sp (p := p) 0 = P.eps p := by
  rw [sp, pow_zero]
  rfl

variable [LocalWDData]

/-- Exact comparison, at the canonical factor. -/
theorem exists_canonical (e : Expected h X H)
    (s₀ : (P.comparison _ r).Frame X X.localWD)
    (u : (P.comparison _ r).Frame X Z) :
    Nonempty (Bridge (factor h H 1) 0 u) := by
  obtain ⟨t, ht⟩ := chart h X s₀
  obtain ⟨a, a'⟩ := ht H
  refine transition (s := s₀)
    ⟨t, ⟨a.injective, a.surjective e⟩, a.W, ?_, a.scalar, ?_⟩ u
  · intro x hx; rw [pow_zero, one_smul, a.N x hx]
  · intro x hx; rw [Tracked, sp_zero]; exact a' x hx

variable (τ r) in
/-- Comparison on any factor, allowing a uniform scaling. -/
theorem exists_uniform :
    ∃ n, ∀ {X : FRep (QpBar p) (AbsGal K)}, Expected h X H →
        (P.comparison _ r).Frame X X.localWD →
        ∀ {Z} (u : (P.comparison _ r).Frame X Z), Nonempty (Bridge τ n u) := by
  let υ := factor h H 1
  obtain ⟨n, g, hg, shift⟩ := coefficient h H τ υ
  refine ⟨n, fun {X} e s₀ {Z} u => ?_⟩
  obtain ⟨c⟩ := exists_canonical e s₀ u
  have d {x} (hx : x ∈ D h X H) : (F X ^ n) x ∈ D h X H := by
    simpa using (Fn_mem h X H x n).mpr hx
  let f := F X ^ n
  let l : fiber h X H τ → fiber h X H υ := fun x => ⟨f x, (shift X _).1.mpr x.property⟩
  have bj : Bijective l := by
    refine ⟨(fun x y e => Subtype.ext (f.injective (congrArg Subtype.val e))), ?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨x,rfl⟩ := f.surjective x
    exact ⟨⟨x, (shift X _).1.mp hx⟩, rfl⟩
  refine ⟨⟨c.t ∘ₗ f.toLinearMap, c.bij.comp bj,
    fun w x hx => ?_, fun x hx => ?_, fun a x hx => ?_, fun x hx => ?_⟩⟩
  · exact (congrArg c.t ((shift X x).2.2.1 w).symm).trans (c.weil _ _ (d hx))
  · refine (c.mono _ (d hx)).trans ?_
    rw [pow_zero, one_smul, (shift X x).2.2.2, map_nsmul]
    rfl
  · refine (congrArg c.t ((shift X x).2.1 a)).trans ((c.scalar _ _ (d hx)).trans ?_)
    rw [← hg]
    rfl
  · have eq := c.tracks _ (d hx)
    rw [Tracked, sp_zero] at eq
    refine eq.trans (funext fun i => congrArg (P.eps p) ?_)
    simpa using coords_Fn X u.b x i n

end Bridge
end OAI.NumberTheory.Langlands.Period.Factor
