module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Slice

/-!
# Diagonal proof of duality

On a connected smooth projective, ANY dimensionTrace trace (normalized on
point classes and concentrated in top degree) gives perfect duality.
Its inverse pairing is given by the diagonal class. We need only
a Künneth isomorphism, the diagonal slice formula and the identity
`slide` in the weak inputs.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open SFT

variable {k E : Type} [Field k] [Field E]
variable {X Y Z : SchFT k} {d : ℕ}
variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace}

open scoped TensorProduct

/-- Functional (on total cohomology) normalized for dimension d. -/
structure DimensionTrace (c : H.C1) (X : SchFT k) (d : ℕ) (τ : H.Total X →ₗ[E] E) : Prop where
  point (x : X.X) (cx : ClosedPt x) : τ (H.prime c X x) = 1
  off {i : ℤ} (hi : i ≠ 2*d) {x} (dx : Deg i x) : τ x = 0

lemma Tracing.dimensionTrace (s : H.Tracing c t) (hx : SP X) (hd : SmoothOfRelativeDimension d X.π) :
    DimensionTrace c X d (t X) where
  point := s.trace_prime hx
  off hi _ dx := by obtain ⟨x,rfl⟩ := dx; exact s.trace_off hx hd hi x

structure PerfectAt (τ : H.Total X →ₗ[E] E) : Prop where
  finite : Module.Finite E (H.Total X)
  sep (x) (h : ∀ y, τ (x*y) = 0) : x = 0

lemma PerfectAt.perfect (g : PerfectAt (t X)) : Bijective (H.pairing t X) := by
  have := g.finite
  have i : Injective (H.pairing t X) := (injective_iff_map_eq_zero _).mpr
    fun x h => g.sep x (LinearMap.congr_fun h)
  exact ⟨i, ((H.pairing t X).injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp i⟩

section

variable [CharZero E] [IsAlgClosed k] [CycleIntersection] [ChernIdentities.{u}] [Cutting] [Transverse]

lemma Weak.dimensionTrace (w : H.Weak c) (p : PC X d) : ∃ τ, DimensionTrace c X d τ := by
  obtain ⟨x,cx⟩ := p.closed
  obtain ⟨t,e⟩ := Module.Projective.exists_dual_eq_one E (w.point_ne p cx)
  refine ⟨t ∘ₗ H.incl X (2*d) ∘ₗ H.proj X _, ?_, ?_⟩
  · intro y cy
    have dg := (deg_prime c x).cong (j := 2*d)
      (by rw [(cod_eq p.dim x).mpr cx])
    rw [w.point_eq p cy cx, LinearMap.comp_apply, LinearMap.comp_apply, dg.eq, e]
  · intros i hi z dz
    simp [dz.proj_zero hi]

end

/-- A homogeneous Künneth decomposition. -/
structure Expansion (n : ℤ) (z : H.Total (X.prod Y)) where
  ι : Type
  [fin : Fintype ι]
  x : ι → H.Total X
  y : ι → H.Total Y
  deg : ∀ i, ∃ j, Deg j (x i) ∧ Deg (n-j) (y i)
  eqn : ∑ i, H.pullTotal (fst X Y) (x i) * H.pullTotal (snd X Y) (y i) = z

attribute [instance] Expansion.fin

namespace Expansion

variable {n : ℤ}

private lemma zero : Nonempty (Expansion n (0 : H.Total (X.prod Y))) :=
  ⟨⟨Empty,0,0, fun i => i.elim, Fintype.sum_empty _⟩⟩

private lemma add {v w : H.Total (X.prod Y)} (h : Nonempty (Expansion n v))
    (g : Nonempty (Expansion n w)) : Nonempty (Expansion n (v+w)) := by
  obtain ⟨e⟩ := h; obtain ⟨f⟩ := g
  refine ⟨⟨e.ι ⊕ f.ι, Sum.elim e.x f.x, Sum.elim e.y f.y, ?_, ?_⟩⟩
  · rintro (i|i)
    · exact e.deg i
    · exact f.deg i
  · rw [Fintype.sum_sum_type]; exact congrArg₂ _ e.eqn f.eqn

lemma exists_of_deg (surj : Surjective (H.cross (fst X Y) (snd X Y)))
    {z : H.Total (X.prod Y)} (dz : Deg n z) : Nonempty (Expansion n z) := by
  rw [← dz.eq]; clear dz
  obtain ⟨a,rfl⟩ := surj z
  induction a with
  | add _ _ ih jh => simp only [map_add]; exact add ih jh
  | tmul x y =>
    rw [cross_tmul]
    induction x using Total.induction with
    | zero => simp only [map_zero, zero_mul]; exact zero
    | add _ _ ih jh => simp only [map_add, add_mul]; exact add ih jh
    | incl j x =>
      refine ⟨⟨Unit, fun _ => H.incl X j x, fun _ => H.incl Y _ (H.proj Y (n-j) y),
        fun _ => ⟨_, deg_incl _, deg_incl _⟩, ?_⟩⟩
      rw [Fintype.sum_unique, pullTotal_incl, pullTotal_incl,
        H.proj_incl_mul _ (show j+(n-j)=n by omega), proj_pullTotal, incl_cup]

end Expansion

section

variable (bij : Bijective (H.cross (fst X Y) (snd X Y))) (τ : H.Total X →ₗ[E] E)

/-- Integration over the first factor via Künneth's formula. -/
def contract : H.Total (X.prod Y) →ₗ[E] H.Total Y :=
  TensorProduct.lift ((LinearMap.lsmul E (H.Total Y)).comp τ) ∘ₗ
    (LinearEquiv.ofBijective _ bij).symm.toLinearMap

lemma contract_mul (x : H.Total X) (y : H.Total Y) :
    contract bij τ (H.pullTotal (fst X Y) x * H.pullTotal (snd X Y) y) = τ x • y := by
  change (TensorProduct.lift ((LinearMap.lsmul E (H.Total Y)).comp τ))
    ((LinearEquiv.ofBijective _ bij).symm ((LinearEquiv.ofBijective _ bij) (x ⊗ₜ y))) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

end

namespace Weak

variable (w : H.Weak c) (p : PC X d)
include w p

lemma expansion : Nonempty (Expansion (2*d) (H.emb c (dbl X) d)) :=
  Expansion.exists_of_deg (w.kun p.sp p.sp).2 (H.deg_emb ..)

variable {τ : H.Total X →ₗ[E] E} (tn : DimensionTrace c X d τ)
include tn

/-- In total degree 2d, tracing one factor of the product
gives the trace after slicing, times the unit class. -/
lemma trace_slice (s : Sect X) {x y : H.Total X}
    (h : ∃ i, Deg i x ∧ Deg (2*d-i) y) :
    τ (H.pullTotal (slice X s)
      (H.pullTotal (fst X X) x * H.pullTotal (snd X X) y)) • (1 : H.Total X) = τ x • y := by
  rw [w.slice_mul p.sp p.sp]
  obtain ⟨i,dx,dy⟩ := h
  obtain rfl | hi := eq_or_ne i (2*d)
  · obtain ⟨a,rfl⟩ := w.scalar p (dy.cong (sub_self _))
    have hb := (base_pc k).sp
    rw [map_smul, map_smul, w.pullTotal_one hb p.sp,
      w.pullTotal_one p.sp hb, mul_smul_comm, mul_one, map_smul,
      smul_eq_mul, mul_comm a, mul_smul]
  · rw [(dy.pull s).zero (w.base.off (by omega)), map_zero, mul_zero, map_zero,
      tn.off hi dx, zero_smul, zero_smul]

variable [IsAlgClosed k] [Transverse] [ChernIdentities.{u}]

section

variable (e : Expansion (2*d) (H.emb c (dbl X) d))

lemma contracted : ∑ i, τ (e.x i) • e.y i = 1 := by
  obtain ⟨x,cx⟩ := p.closed
  obtain ⟨s,rfl⟩ := exists_sect cx
  simp_rw [← fun i => w.trace_slice p tn s (e.deg i)]
  rw [← Finset.sum_smul, ← map_sum, ← map_sum, e.eqn, w.slice_dbl p.sp p.dim,
    tn.point _ cx, one_smul]

/-- Diagonal expansion gives the identity. -/
lemma coeval (x : H.Total X) : ∑ i, τ (x * e.x i) • e.y i = x := by
  have h := congrArg (contract (w.kun p.sp p.sp) τ) (w.slide p x)
  have hp := p.sp.prod p.sp
  rw [← e.eqn, Finset.mul_sum, Finset.sum_mul, map_sum, map_sum] at h
  conv_lhs at h =>
    arg 2; ext i; rw [← mul_assoc, ← w.pullTotal_mul hp p.sp, contract_mul]
  conv_rhs at h =>
    arg 2; ext i; rw [mul_assoc, ← w.pullTotal_mul hp p.sp, contract_mul, ← smul_mul_assoc]
  rwa [← Finset.sum_mul, w.contracted p tn, one_mul] at h

end

lemma perfectAt : PerfectAt τ := by
  obtain ⟨e⟩ := w.expansion p
  have h (x) (hx : ∀ i, τ (x * e.x i) = 0) : x = 0 := by
    rw [← w.coeval p tn e x]; simp [hx]
  let f : H.Total X →ₗ[E] (e.ι → E) :=
    LinearMap.pi fun i => τ ∘ₗ (LinearMap.mul E _).flip (e.x i)
  exact ⟨Module.Finite.of_injective f
    ((injective_iff_map_eq_zero _).mpr fun x hx => h x (congrFun hx)),
    fun x hx => h x (fun i => hx _)⟩

/-- A top degree class is determined by its trace. -/
lemma top_zero {x : H.Total X} (dx : Deg (2*d) x) (hx : τ x = 0) : x = 0 := by
  refine (w.perfectAt p tn).sep x fun y => ?_
  induction y using Total.induction with
  | zero => simp
  | add _ _ ih jh => rw [mul_add, map_add, ih, jh, add_zero]
  | incl i y =>
    obtain rfl | hi := eq_or_ne i 0
    · obtain ⟨a,h⟩ := w.scalar p (deg_incl y)
      rw [h, mul_smul_comm, mul_one, map_smul, hx, smul_zero]
    · exact tn.off (by omega) (dx.mul (deg_incl y))

lemma top_eq {x y : H.Total X} (dx : Deg (2*d) x)
    (dy : Deg (2*d) y) (e : τ x = τ y) : x = y := by
  rw [← sub_eq_zero]
  exact w.top_zero p tn (dx.sub dy) (by rw [map_sub,e,sub_self])

lemma high_zero {i : ℤ} (hi : 2*d < i) {x} (dx : Deg i x) : x = (0 : H.Total X) := by
  refine (w.perfectAt p tn).sep x fun y => ?_
  induction y using Total.induction with
  | zero => simp
  | add _ _ ih jh => rw [mul_add, map_add, ih, jh, add_zero]
  | incl j y =>
    by_cases hj : j < 0
    · rw [(w.neg p.sp hj).elim y 0, map_zero, mul_zero, map_zero]
    · exact tn.off (by omega) (dx.mul (deg_incl y))

end Weak

lemma deg_point (c : H.C1) (hd : SmoothOfRelativeDimension d X.π)
    {x : X.X} (cx : ClosedPt x) : Deg (2*d) (H.prime c X x) :=
  (deg_prime c x).cong (by rw [(cod_eq hd x).mpr cx])

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
