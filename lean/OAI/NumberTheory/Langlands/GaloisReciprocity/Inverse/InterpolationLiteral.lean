module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.ReverseLimit
public import OAI.NumberTheory.Langlands.FrobeniusFunction.Translates
public import Mathlib.RingTheory.Length
import OAI.NumberTheory.Langlands.TranslatesBasic

/-!
# Literal bridges for criteria

Length input, quotient reading and translation rank.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
open IsLocalRing _root_.Filter integers

private lemma bound {R M : Type} [CommRing R] [IsLocalRing R] [Finite (ResidueField R)]
    [AddCommGroup M] [Module R M] [Finite M]
    (n : ℕ) (h : Module.length R M ≤ n) : Nat.card M ≤ Nat.card (ResidueField R) ^ n := by
  induction n generalizing M with
  | zero =>
    have : Subsingleton M := Module.length_eq_zero_iff.mp (by simpa using h)
    simp
  | succ n ih =>
    rcases subsingleton_or_nontrivial M with h|_
    · simpa using Nat.succ_le_of_lt (pow_pos (Nat.card_pos (α := ResidueField R)) (n+1))
    obtain ⟨S, hS⟩ : ∃ S : Submodule R M, IsCoatom S := IsCoatomic.exists_coatom _
    have hs := isSimpleModule_iff_isCoatom.mpr hS
    obtain ⟨I, hI, e⟩ := isSimpleModule_iff_quot_maximal.mp hs
    obtain rfl := eq_maximalIdeal hI
    rw [Module.length_eq_add_of_exact S.subtype S.mkQ S.subtype_injective S.mkQ_surjective
      (LinearMap.exact_subtype_mkQ S), Module.length_eq_one_iff.mpr hs, Nat.cast_succ,
      ENat.add_le_add_iff_right (by simp)] at h
    rw [S.card_eq_card_quotient_mul_card, Nat.card_congr e.some.toEquiv, pow_succ]
    exact Nat.mul_le_mul_right _ (ih h)

variable {F : Type} [Field F] [NumberField F]
variable {S : Set (FinPlace F)}
variable {L K : Type}
  [NontriviallyNormedField L] [IsUltrametricDist L]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

theorem approx_of_quotient
    (t : FinPlace F → ℕ → integers L) (i : integers L →+* integers K)
    (d k : ℕ) {D : Type} [Group D] [Finite D]
    (α : AbsGal F →* D)
    (hα : Function.Surjective α)
    (hc : IsLocallyConstant α)
    (hu : ∀ v ∈ S, ∀ g ∈ AbsGal.inertia v.Comp, α (v.loc.galMap g) = 1)
    (c : D → ResRing K k)
    (hz : ∀ x y, c (x*y) = c (y*x))
    (hp : ∀ v ∈ S, ∀ m : ℕ, 0 < m →
      c (α v.aFrob ^ m) = reduce K k (i (t v m)))
    (hl : Module.length (integers K)
      ((Submodule.span (ResRing K k) (Set.range fun y x => c (x*y))).restrictScalars
        (integers K)) ≤ ((k*d : ℕ) : ℕ∞)) :
    Approx S t i d k := by
  refine ⟨c ∘ α, hc.comp c, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y; simp [hz]
  · intro v hv x g hg; simp [hu v hv g hg]
  · intro v hv m hm; simp [hp v hv m hm]
  let R := ResRing K k
  let f := c ∘ α
  let A := Submodule.span R (Set.range fun y x => c (x*y))
  let B := Submodule.span R (Set.range fun y x => f (x*y))
  let p := LinearMap.funLeft R R α
  have e : A.map p = B := by
    unfold A B
    rw [Submodule.map_span]
    congr 1
    ext
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      obtain ⟨z, rfl⟩ := hα y
      exact ⟨z, funext fun x => congrArg c (map_mul α x z)⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨α y, rfl⟩, funext fun x => congrArg c (map_mul α x y).symm⟩
  have sur : Function.Surjective (fun a : A => (⟨p a, e ▸
      Submodule.mem_map_of_mem a.property⟩ : B)) := by
    rintro ⟨x, hx⟩
    rw [← e] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨⟨a, ha⟩, rfl⟩
  refine ⟨Finite.of_surjective _ sur, (Nat.card_le_card_of_surjective _ sur).trans ?_⟩
  rw [ResRing.card, ← pow_mul]
  exact bound (M := A.restrictScalars (integers K)) _ hl

/-- Subgroup giving the quotient unramified on S. -/
@[expose] noncomputable def kernel (S : Set (FinPlace F)) : Subgroup (AbsGal F) :=
  (Subgroup.normalClosure
    {x | ∃ v ∈ S, ∃ g ∈ AbsGal.inertia v.Comp, v.loc.galMap g = x}).topologicalClosure

instance (S : Set (FinPlace F)) : (kernel S).Normal :=
  Subgroup.is_normal_topologicalClosure _

theorem factors {X : Type} [TopologicalSpace X] [T2Space X]
    {f : AbsGal F → X} (hc : Continuous f) (hz : ∀ x y, f (x*y) = f (y*x)) :
    (∃ g : AbsGal F ⧸ kernel S → X, Continuous g ∧ ∀ x, f x = g x) ↔
    (∀ v ∈ S, ∀ x g, g ∈ AbsGal.inertia v.Comp → f (x * v.loc.galMap g) = f x) := by
  constructor
  · rintro ⟨a, -, e⟩ v hv x g hg
    have : (v.loc.galMap g : AbsGal F ⧸ kernel S) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.le_topologicalClosure _
        (Subgroup.subset_normalClosure ⟨v, hv, g, hg, rfl⟩))
    rw [e, e x, QuotientGroup.mk_mul, this, mul_one]
  intro h
  let H : Subgroup (AbsGal F) :=
    { carrier := {y | ∀ x, f (x*y) = f x}
      one_mem' := fun x => by simp
      mul_mem' := fun a b x => by rw [← mul_assoc, b, a]
      inv_mem' := fun {y} a x => (a (x*y⁻¹)).symm.trans (by rw [inv_mul_cancel_right]) }
  have : H.Normal :=
    ⟨fun y hy z x => by
      rw [← mul_assoc, hz, ← mul_assoc, ← mul_assoc, hy, mul_assoc, hz, mul_inv_cancel_right]⟩
  have le : kernel S ≤ H := by
    apply Subgroup.topologicalClosure_minimal
    · apply Subgroup.normalClosure_le_normal
      rintro _ ⟨v, hv, g, hg, rfl⟩
      exact fun x => h v hv x g hg
    · change IsClosed {y | ∀ x, f (x*y) = f x}
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun _ =>
        isClosed_eq (hc.comp (continuous_const.mul continuous_id)) continuous_const
  let q := QuotientGroup.mk' (kernel S)
  have desc (x y) (e : q x = q y) : f x = f y := by
    have he : x⁻¹ * y ∈ kernel S := QuotientGroup.eq.mp e
    exact (le he x).symm.trans (by rw [mul_inv_cancel_left])
  exact ⟨Quotient.lift f (fun _ _ h => desc _ _ (Quotient.sound h)),
    continuous_quot_lift _ hc, fun _ => rfl⟩

theorem frobenius_of_factor {k k' : Type} [Field k] [TopologicalSpace k] [T2Space k]
    [Field k'] [TopologicalSpace k']
    {f : AbsGal F → k} (hc : Continuous f) (hz : ∀ x y, f (x*y) = f (y*x))
    (hf : FiniteDimensional k (Submodule.span k (Set.range fun h g => f (h*g⁻¹))))
    (hS : S ∈ cofinite) (g : AbsGal F ⧸ kernel S → k)
    (hg : Continuous g) (e : ∀ x, f x = g x)
    (i : k →+* k') (hi : Continuous i) :
    FrobeniusFunction (fun x => i (f x)) := by
  refine FrobeniusFunction.map (.of_invariant hc hz ?_ ?_) i hi
  · let p := LinearMap.funLeft k k (Inv.inv : AbsGal F → _)
    have : translateSpan f ≤
        (Submodule.span k (Set.range fun h g => f (h*g⁻¹))).map p := by
      rw [translateSpan_le]
      intro x
      exact ⟨_, Submodule.subset_span ⟨x, rfl⟩, funext fun y =>
        show f (x * (y⁻¹)⁻¹) = f (y*x) from by rw [inv_inv, hz]⟩
    exact Submodule.finiteDimensional_of_le this
  · filter_upwards [hS] with v hv x hx y
    exact (factors hc hz).mp ⟨g, hg, e⟩ v hv y x hx

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
