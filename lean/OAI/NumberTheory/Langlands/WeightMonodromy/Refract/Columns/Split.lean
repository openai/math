module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns.Coker

/-!
# Inverting columns

Build dual rows by semistable comparison (in the form of detection)
and linear algebra fiber by fiber. Then specialize the log variable to 0.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns

open Module
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [Field E] [Algebra ℚ_[p] E]

variable [PeriodRings] [PeriodRingFacts] {i : G →* Gp p} {Y : FRep E G}

local notation "k" => ℚ_[p]
local notation "B" => BSt p
local notation "S" => E ⊗[k] B

local notation "J" => Algebra.TensorProduct.map (AlgHom.id E E) (BSt.base i)
local notation "C" => BCris p
local notation "R" => E ⊗[k] C

variable {σ : Emb i E} {n : Emb i E → ℤ} {r s : ℕ}
variable (b : Basis (Fin r) E Y.dual)

section
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

-- Abstract over additive monoids here (defeq cost).
omit [PeriodRings] [PeriodRingFacts] in
private lemma interp {V W : Type} [AddCommMonoid V] [AddCommMonoid W] [Module E V] [Module E W]
    [Module.Finite E V] {a : Fin s → W} (h : LinearIndependent E a)
    (g : W →ₗ[E] Dual E V) (hg : Function.Injective g) (f : Fin s → E) :
    ∃ y, ∀ j, g (a j) y = f j := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup E
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup E
  exact interpolate (h.map' g (LinearMap.ker_eq_bot.mpr hg)) f

/-- Pairings with the lifted columns can give any list of scalars. -/
lemma prescribe (hi : IsOpenMap i) (hy : Y.PotStAdmissible i)
    (hn : Suitable i Y σ n) {a : Fin s → D i Y σ} (ha : LinearIndependent E a)
    (f : Fin s → E) :
    ∃ y : Y.DSt i, ∀ j,
      PT.dual (Y.dual.DCrisToSt i (tilde i Y σ n (a j))).val y.val = f j • (1 : S) := by
  let lift (τ) : D i Y σ →ₗ[E] D i Y τ :=
    (F i Y ^ n τ).toLinearMap.restrict (fun _ hx => hn _ _ hx)
  let v τ j := into Y τ (lift τ (a j))
  have h (τ) : ∃ y : fiber i Y τ, ∀ j, pair Y τ (v τ j) y = f j := by
    have := smallFiber (Y := Y) hi.isOpen_range τ
    have inj : Function.Injective (lift τ) := fun _ _ h =>
      Subtype.ext ((F i Y ^ n τ).injective (congrArg Subtype.val h))
    exact interp ha (pair Y τ ∘ₗ into Y τ ∘ₗ lift τ)
      ((left τ hi hy).comp ((into_inj Y τ).comp inj)) _
  choose y hyp using h
  have := fixedUnram.finite hi.isOpen_range
  refine ⟨∑ τ, (y τ).val, fun j => ?_⟩
  have hv : Y.dual.DCrisToSt i (tilde i Y σ n (a j)) = ∑ τ, (v τ j).val := by
    rw [tilde, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum]; rfl
  rw [hv, Submodule.coe_sum, map_sum, LinearMap.sum_apply,
    ← map_one J, ← sum_idem hi.isOpen_range σ, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Submodule.coe_sum, map_sum, Finset.sum_eq_single_of_mem τ (Finset.mem_univ _)
    (fun τ' _ h => dual_off hi.isOpen_range τ τ' _ _ (Ne.symm h)),
    value_idem hi.isOpen_range τ, hyp]

end

private def eval : B →ₐ[C] C :=
  (Polynomial.aeval (0 : C)).comp (BSt.equiv p).symm.toAlgHom

private def ev : S →ₐ[E] R :=
  Algebra.TensorProduct.map (AlgHom.id ..) (eval.restrictScalars k)

private lemma ev_coords (x : Y.dual.DCris i) (j) :
    ev (PT.coords b (Y.dual.DCrisToSt i x).val j) = coords i Y b x j := by
  change ev (PT.coords b (PT.crisToSt p E Y.dual x.val) j) = PT.coords b x.val j
  rw [PT.crisToSt, PT.coords_map_right]
  generalize PT.coords b x.val j = z
  induction z using TensorProduct.inductionOn with
  | add _ _ h h' => rw [map_add, map_add, h, h']
  | tmul a c =>
    change a ⊗ₜ[k] eval (algebraMap C B c) = _
    rw [AlgHom.commutes]; rfl

private lemma row (y : Y.DSt i) :
    ∃ l : Fin r → R, ∀ x : Y.dual.DCris i,
      ∑ j, l j * coords i Y b x j =
        ev (PT.dual (Y.dual.DCrisToSt i x).val y.val) := by
  let d := Algebra.TensorProduct.basis S b
  refine ⟨fun j => ev (PT.dual (d j) y.val), fun x => ?_⟩
  conv_rhs => rw [← d.sum_repr (Y.dual.DCrisToSt i x).val,
                   map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, mul_comm, ← ev_coords,
      PT.coords, Basis.equivFun_apply]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

lemma split (hi : IsOpenMap i) (hy : Y.PotStAdmissible i) (hn : Suitable i Y σ n)
    {a : Fin s → D i Y σ} (ha : LinearIndependent E a) :
    ∃ L : Matrix (Fin s) (Fin r) R,
      L * Matrix.of (fun j t => coords i Y b (tilde i Y σ n (a t)) j) = 1 := by
  have (u : Fin s) : ∃ l : Fin r → R, ∀ t : Fin s,
      ∑ j, l j * coords i Y b (tilde i Y σ n (a t)) j = if u = t then 1 else 0 := by
    obtain ⟨y, hy⟩ := prescribe hi hy hn ha (fun t => if u = t then 1 else 0)
    obtain ⟨l, hl⟩ := row b y
    refine ⟨l, fun t => ?_⟩
    rw [hl, hy]
    split <;> simp
  choose l hl using this
  refine ⟨Matrix.of l, Matrix.ext fun u t => ?_⟩
  rw [Matrix.one_apply]
  exact hl u t

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns
