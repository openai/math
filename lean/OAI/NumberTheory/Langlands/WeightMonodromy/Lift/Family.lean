module

public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.NumberTheory.Langlands.UnitBall
public import Mathlib.Algebra.Ring.TransferInstance

/-!
# Uniform algebras of functions

An algebra specified as a closed subring of bounded functions.
`S.R` is the Banach algebra of members, with sup norm.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

structure Family (p : ℕ) [Fact p.Prime] (Y : Type) where
  sub : Subring (Y → Cp p)
  const_q (x : ℚ_[p]) : (fun _ => algebraMap ℚ_[p] (Cp p) x) ∈ sub
  bounded (f) : f ∈ sub → ∃ A : ℝ, ∀ y, ‖f y‖ ≤ A
  closed (f) : (∀ ε > (0 : ℝ), ∃ g ∈ sub, ∀ y, dist (f y) (g y) ≤ ε) → f ∈ sub

namespace Family

variable {Y : Type} (S : Family p Y)

/-- Algebra of good functions. -/
structure R where
  val : Y → Cp p
  property : val ∈ S.sub

namespace R

variable {S}

instance : CoeFun S.R fun _ => Y → Cp p := ⟨val⟩

@[ext] lemma ext {f g : S.R} (h : ∀ y, f y = g y) : f = g := by
  cases f; cases g
  exact congrArg₂_mk (funext h)
where
  congrArg₂_mk {f g} {hf : f ∈ S.sub} {hg : g ∈ S.sub} (e : f = g) :
      (mk f hf : S.R) = mk g hg := by subst f; rfl

/-- Underlying subring equivalence. -/
def equiv : S.R ≃ S.sub where
  toFun f := ⟨f.val, f.property⟩
  invFun f := ⟨f.val, f.property⟩

instance : CommRing S.R := equiv.commRing

def eval (y : Y) : S.R →+* Cp p where
  toFun f := f y
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] lemma eval_apply (y : Y) (f : S.R) : eval y f = f y := rfl
@[simp] lemma zero_apply (y : Y) : (0 : S.R) y = 0 := rfl
@[simp] lemma one_apply (y : Y) : (1 : S.R) y = 1 := rfl
@[simp] lemma mul_apply (f g : S.R) (y : Y) : (f * g) y = f y * g y := rfl
@[simp] lemma add_apply (f g : S.R) (y : Y) : (f + g) y = f y + g y := rfl
@[simp] lemma sub_apply (f g : S.R) (y : Y) : (f - g) y = f y - g y := rfl
@[simp] lemma neg_apply (f : S.R) (y : Y) : (-f) y = -f y := rfl
@[simp] lemma pow_apply (f : S.R) (n : ℕ) (y : Y) : (f ^ n) y = f y ^ n := rfl

instance : Norm S.R := ⟨fun f => ⨆ y, ‖f y‖⟩

lemma norm_eq (f : S.R) : ‖f‖ = ⨆ y, ‖f y‖ := rfl

lemma norm_apply_le (f : S.R) (y : Y) : ‖f y‖ ≤ ‖f‖ := by
  obtain ⟨A, h⟩ := S.bounded _ f.property
  apply le_ciSup _ y
  exact ⟨A, Set.forall_mem_range.mpr h⟩

variable [Nonempty Y]

lemma norm_le {f : S.R} {a : ℝ} (h : ∀ y, ‖f y‖ ≤ a) : ‖f‖ ≤ a := ciSup_le h

def groupNorm : AddGroupNorm S.R where
  toFun := norm
  map_zero' := by simp [norm_eq]
  add_le' f g := norm_le fun y =>
    (norm_add_le ..).trans (add_le_add (norm_apply_le f y) (norm_apply_le g y))
  neg' f := by simp [norm_eq]
  eq_zero_of_map_eq_zero' f hf := ext fun y =>
    norm_le_zero_iff.mp ((norm_apply_le _ _).trans_eq hf)

instance : NormedAddCommGroup S.R :=
  { groupNorm.toNormedAddCommGroup with toNorm := inferInstance }

instance : NormedCommRing S.R where
  __ := (inferInstance : NormedAddCommGroup S.R)
  __ := (inferInstance : CommRing S.R)
  norm_mul_le f g := norm_le fun y => (norm_mul ..).trans_le <|
    mul_le_mul (norm_apply_le f y) (norm_apply_le g y) (norm_nonneg _) (norm_nonneg _)

instance : NormOneClass S.R where
  norm_one := by simp [norm_eq]

lemma dist_apply_le (f g : S.R) (y : Y) : dist (f y) (g y) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_apply_le (f - g) y

lemma dist_le {f g : S.R} {a : ℝ} (h : ∀ y, dist (f y) (g y) ≤ a) : dist f g ≤ a := by
  rw [dist_eq_norm]
  exact norm_le fun y => by rw [sub_apply, ← dist_eq_norm]; exact h y

instance : IsUltrametricDist S.R where
  dist_triangle_max f g h := dist_le fun y => (dist_triangle_max (f y) (g y) (h y)).trans
    (max_le_max (dist_apply_le f g y) (dist_apply_le g h y))

@[fun_prop] lemma continuous_eval (y : Y) : Continuous (eval y : S.R →+* _) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by simpa using dist_apply_le f g y).continuous

instance : NormPowClass S.R where
  norm_pow_eq f n := by
    rw [norm_eq, norm_eq f, Real.iSup_pow (fun _ => norm_nonneg _) n]
    simp only [pow_apply, norm_pow]

instance : CompleteSpace S.R := by
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro f hf
  rw [Metric.cauchySeq_iff] at hf
  have h (y : Y) : CauchySeq (fun n => f n y) := by
    rw [Metric.cauchySeq_iff]
    exact fun _ he => (hf _ he).imp fun _ h _ hm _ hn =>
      (dist_apply_le ..).trans_lt (h _ hm _ hn)
  choose g hg using fun y => cauchySeq_tendsto_of_complete (h y)
  have hu (ε) (he : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ y, dist (g y) (f n y) ≤ ε := by
    obtain ⟨N, hN⟩ := hf _ he
    refine ⟨N, fun n hn y => Metric.isClosed_closedBall.mem_of_tendsto (hg y) ?_⟩
    exact eventually_atTop.mpr ⟨N, fun m hm =>
      (dist_apply_le ..).trans (hN m hm n hn).le⟩
  have hm : g ∈ S.sub := S.closed g fun ε he => by
    obtain ⟨N, hN⟩ := hu _ he
    exact ⟨_, (f N).property, hN N le_rfl⟩
  refine ⟨⟨g, hm⟩, Metric.tendsto_atTop.mpr fun ε he => ?_⟩
  obtain ⟨N, hN⟩ := hu _ (half_pos he)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_comm]
  exact (dist_le (hN n hn)).trans_lt (half_lt_self he)

end R

/-- Constant functions from an algebra map. -/
def constant {K : Type} [NormedField K] (i : K →+* Cp p)
    (h : ∀ a, (fun _ => i a) ∈ S.sub) : K →+* S.R where
  toFun a := ⟨_, h a⟩
  map_zero' := R.ext fun _ => map_zero i
  map_one' := R.ext fun _ => map_one i
  map_add' _ _ := R.ext fun _ => map_add i _ _
  map_mul' _ _ := R.ext fun _ => map_mul i _ _

/-- Normed algebra over a field of constants. -/
abbrev algebra [Nonempty Y] {K : Type} [NormedField K] (i : K →+* Cp p)
    (h : ∀ a, (fun _ => i a) ∈ S.sub) (hi : ∀ a, ‖i a‖ = ‖a‖) :
    NormedAlgebra K S.R where
  __ := (S.constant i h).toAlgebra
  norm_smul_le a f := R.norm_le fun y => by
    change ‖i a * f y‖ ≤ _
    rw [norm_mul, hi]
    exact mul_le_mul_of_nonneg_left (R.norm_apply_le ..) (norm_nonneg _)

instance [Nonempty Y] : NormedAlgebra ℚ_[p] S.R :=
  S.algebra (algebraMap _ _) S.const_q (norm_algebraMap' _)

/-- All constants are allowed. -/
class Full : Prop where
  const_mem (a : Cp p) : (fun _ => a) ∈ S.sub

instance [S.Full] [Nonempty Y] : NormedAlgebra (Cp p) S.R :=
  S.algebra (RingHom.id _) Full.const_mem (fun _ => rfl)

instance [S.Full] [Nonempty Y] : IsScalarTower ℚ_[p] (Cp p) S.R :=
  .of_algebraMap_eq fun _ => rfl

variable [Nonempty Y]

@[simp] lemma algebraMap_q_apply (x : ℚ_[p]) (y : Y) :
    (algebraMap _ S.R x) y = algebraMap _ (Cp p) x := rfl

@[simp] lemma algebraMap_c_apply [S.Full] (x : Cp p) (y : Y) :
    (algebraMap _ S.R x) y = x := rfl

/-- Cut down by a closed subring. -/
def cut (M : Subring S.R) (hc : ∀ a : ℚ_[p], algebraMap _ S.R a ∈ M)
    (hm : IsClosed (M : Set S.R)) : Family p Y where
  sub := M.map (RingHom.pi fun y => R.eval y)
  const_q a := ⟨_, hc a, rfl⟩
  bounded _ := by
    rintro ⟨f, -, rfl⟩
    exact S.bounded _ f.property
  closed f h := by
    have hf : f ∈ S.sub := S.closed f fun ε he => by
      obtain ⟨_, ⟨g, -, rfl⟩, hd⟩ := h ε he
      exact ⟨_, g.property, hd⟩
    refine ⟨⟨f, hf⟩, ?_, rfl⟩
    apply hm.closure_subset
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨_, ⟨g, hg, rfl⟩, hd⟩ := h _ (half_pos he)
    exact ⟨g, hg, (R.dist_le hd).trans_lt (half_lt_self he)⟩

end Family

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
