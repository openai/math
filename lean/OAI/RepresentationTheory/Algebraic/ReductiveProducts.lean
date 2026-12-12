import OAI.RepresentationTheory.Algebraic.Coaction
import OAI.RepresentationTheory.Algebraic.PeterWeyl

/-!
Invariant averages on direct products of reductive groups.
-/

/-! Coordinates and reductivity on products without cardinality bound. -/

namespace OAI.RepresentationTheory.Algebraic

noncomputable section

open scoped Classical
open Module

variable {ι : Type}

section
variable {X : ι → Type} {O : ∀ i, CoordinateRing (X i)} {Y : Type} {P : CoordinateRing Y}

def CoordinateRing.pi (O : ∀ i, CoordinateRing (X i)) : CoordinateRing (∀ i, X i) :=
  Algebra.adjoin ℂ (Set.range
    (fun j : Σ i, O i => fun x : ∀ i, X i => j.2.val (x j.1)))

theorem IsRegular.eval (O : ∀ i, CoordinateRing (X i)) (i : ι) :
    IsRegular (CoordinateRing.pi O) (O i) (fun x => x i) :=
  fun f h => Algebra.subset_adjoin ⟨⟨i, ⟨f, h⟩⟩, rfl⟩

theorem IsRegular.pi {u : Y → ∀ i, X i}
    (h : ∀ i, IsRegular P (O i) (fun y => u y i)) :
    IsRegular P (CoordinateRing.pi O) u := by
  apply IsRegular.adjoin
  rintro _ ⟨⟨i, f⟩, rfl⟩
  exact h i f.property

theorem reg_pi {u : Y → ∀ i, X i} :
    IsRegular P (CoordinateRing.pi O) u ↔ ∀ i, IsRegular P (O i) (fun y => u y i) :=
  ⟨fun h i => (IsRegular.eval _ i).comp h, IsRegular.pi⟩

theorem pi_finite {f : (∀ i, X i) → ℂ} (hf : f ∈ CoordinateRing.pi O) :
    ∃ s : Finset ι, ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y := by
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨⟨i, f⟩, rfl⟩ := h
    exact ⟨{i}, fun x y h => congrArg f.val (h i (by simp))⟩
  | algebraMap => exact ⟨∅,fun _ _ _ => rfl⟩
  | add f g _ _ ih ih' =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := ih'
    exact ⟨s ∪ t, fun x y h => congrArg₂ (·+·)
      (hs x y fun i hi => h i (by simp [hi]))
      (ht x y fun i hi => h i (by simp [hi]))⟩
  | mul f g _ _ ih ih' =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := ih'
    exact ⟨s ∪ t, fun x y h => congrArg₂ (·*·)
      (hs x y fun i hi => h i (by simp [hi]))
      (ht x y fun i hi => h i (by simp [hi]))⟩

theorem IsPolynomial.pi_finite {V : Type} [AddCommGroup V] [Module ℂ V]
    {f : (∀ i, X i) → V} (hf : IsPolynomial (CoordinateRing.pi O) f) :
    ∃ s : Finset ι, ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y := by
  obtain ⟨κ, _, c, v, h⟩ := hf.expansion
  choose s hs using fun j => Algebraic.pi_finite (c j).property
  refine ⟨Finset.univ.biUnion s, fun x y he => ?_⟩
  have eq (j) : ev x (c j) = ev y (c j) :=
    hs j x y fun i hi => he i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hi⟩)
  rw [h x, h y]
  simp_rw [eq]

end

variable {G H : Type} [Group G] [Group H] {O : CoordinateRing G} {P : CoordinateRing H}
    {K : ι → Type} [∀ i, Group (K i)] {Q : ∀ i, CoordinateRing (K i)}

theorem RegularGroup.prod (r : RegularGroup O) (s : RegularGroup P) :
    RegularGroup (O.prod P) where
  reg_mul := (r.reg_mul.comp ((IsRegular.fst.comp IsRegular.fst).pair (IsRegular.fst.comp IsRegular.snd))).pair
    (s.reg_mul.comp ((IsRegular.snd.comp IsRegular.fst).pair (IsRegular.snd.comp IsRegular.snd)))
  reg_inv := (r.reg_inv.comp IsRegular.fst).pair (s.reg_inv.comp IsRegular.snd)

theorem RegularGroup.pi (r : ∀ i, RegularGroup (Q i)) :
    RegularGroup (CoordinateRing.pi Q) where
  reg_mul := IsRegular.pi fun i => (r i).reg_mul.comp
    (((IsRegular.eval Q i).comp IsRegular.fst).pair ((IsRegular.eval Q i).comp IsRegular.snd))
  reg_inv := IsRegular.pi fun i => (r i).reg_inv.comp (IsRegular.eval Q i)

theorem RegularGroup.unique [Subsingleton G] (O : CoordinateRing G) : RegularGroup O where
  reg_mul := by
    rw [show (fun p : G × G => p.1 * p.2) = fun _ => 1 from Subsingleton.elim ..]
    exact IsRegular.const _
  reg_inv := by
    rw [show (fun g : G => g⁻¹) = fun _ => 1 from Subsingleton.elim ..]
    exact IsRegular.const _

namespace Reductive

def unique [Subsingleton G] (O : CoordinateRing G) : Reductive O where
  toRegularGroup := RegularGroup.unique _
  mean := LinearMap.proj 1
  mean_one := rfl
  left_invariant {f} _ _ := congrArg f (Subsingleton.elim ..)

def meanProd (r : Reductive O) (s : Reductive P) : Dual ℂ (G × H → ℂ) where
  toFun f := r.mean (fun g => s.mean (fun h => f (g, h)))
  map_add' f u := by simp [map_add_fun]
  map_smul' c f := by simp [map_mul_fun]

def prod (r : Reductive O) (s : Reductive P) : Reductive (O.prod P) where
  toRegularGroup := r.toRegularGroup.prod s.toRegularGroup
  mean := r.meanProd s
  mean_one := by simp [meanProd,mean_const]
  left_invariant {f} hf p := by
    have he (g : G) :
        s.mean (fun h => f (p.1*g, p.2*h)) = s.mean (fun h => f (p.1*g, h)) :=
      s.left_invariant (((IsRegular.const _).pair IsRegular.id) hf) p.2
    change r.mean (fun g => s.mean (fun h => f (p.1*g, p.2*h))) = _
    simp_rw [he]
    exact r.left_invariant ((CoordinateRing.curry hf).map s.mean).coord p.1

private def differences (O : CoordinateRing G) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ {v | ∃ f ∈ O, ∃ g, v = (fun x => f (g*x)) - f}

private theorem exists_of_one (r : RegularGroup O) (h : 1 ∉ differences O) :
    Nonempty (Reductive O) := by
  obtain ⟨m, hm, hle⟩ := Submodule.exists_le_ker_of_notMem h
  exact ⟨{
    toRegularGroup := r
    mean := (m 1)⁻¹ • m
    mean_one := by simp [hm]
    left_invariant := by
      intro f hf g
      have h : (fun x => f (g*x)) - f ∈ differences O :=
        Submodule.subset_span ⟨_, hf, g, rfl⟩
      have := LinearMap.mem_ker.mp (hle h)
      rw [map_sub, sub_eq_zero] at this
      simp [this]
  }⟩

private theorem finite_difference {f : (∀ i, K i) → ℂ}
    (hf : f ∈ differences (CoordinateRing.pi Q)) :
    ∃ s : Finset ι, ∀ (H : Type) [Group H] (P : CoordinateRing H) (r : Reductive P)
      (p : H →* ∀ i, K i), IsRegular P (CoordinateRing.pi Q) p →
      (∀ x : ∀ i, K i, ∃ h, ∀ i ∈ s, p h i = x i) → r.mean (fun h => f (p h)) = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨f, hf, g, rfl⟩ := hf
    obtain ⟨s, hs⟩ := pi_finite hf
    refine ⟨s, fun H _ P r p hp he => ?_⟩
    obtain ⟨h, hh⟩ := he g
    change r.mean ((fun k => f (g*p k)) - fun k => f (p k)) = 0
    have eq (k) : f (g*p k) = f (p (h*k)) := hs _ _ (by
      simp only [map_mul, Pi.mul_apply]
      intro i hi; rw [hh i hi])
    simp_rw [eq]
    rw [map_sub, sub_eq_zero]
    exact r.left_invariant (hp hf) h
  | zero => exact ⟨∅,fun _ _ _ r _ _ _ => map_zero r.mean⟩
  | add f g _ _ ih ih' =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := ih'
    refine ⟨s ∪ t, fun H _ P r p hp he => ?_⟩
    simp only [Pi.add_apply, map_add_fun]
    rw [hs H P r p hp, ht H P r p hp, add_zero] <;>
      exact fun x => (he x).imp fun h hh i hi => hh i (by simp [hi])
  | smul c f _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s,fun H _ P r p hp he => by simp only [Pi.smul_apply,map_smul_fun,
      hs H P r p hp he, smul_zero]⟩

private theorem realizes_finite_product (r : ∀ i, Reductive (Q i)) (s : Finset ι) :
    ∃ (H : Type) (_ : Group H) (P : CoordinateRing H) (_ : Reductive P)
      (p : H →* ∀ i, K i), IsRegular P (CoordinateRing.pi Q) p ∧
      ∀ x : ∀ i, K i, ∃ h, ∀ i ∈ s, p h i = x i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit,inferInstance,⊤,unique _,1,IsRegular.const _,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨H, _, P, r₀, p, hp, he⟩ := ih
    let q : H × K i →* ∀ j, K j :=
      { toFun := fun a => Function.update (p a.1) i a.2
        map_one' := by
          ext j
          by_cases h : j = i
          · subst j; simp
          · simp [h]
        map_mul' := by
          intro a b; ext j
          by_cases h : j = i
          · subst j; simp
          · simp [h] }
    refine ⟨_, _, _, r₀.prod (r i), q, IsRegular.pi fun j => ?_, fun x => ?_⟩
    · by_cases h : j = i
      · subst j; simpa [q] using (IsRegular.snd (O := P) (P := Q i))
      · simpa [q, h] using (IsRegular.eval Q j).comp (hp.comp (IsRegular.fst (P := Q i)))
    · obtain ⟨h, hh⟩ := he x
      refine ⟨(h, x i), fun j hj => ?_⟩
      by_cases e : j = i
      · subst j; simp [q]
      · simp [e] at hj
        simp [q, e, hh _ hj]

def pi (r : ∀ i, Reductive (Q i)) : Reductive (CoordinateRing.pi Q) :=
  Classical.choice (exists_of_one (RegularGroup.pi fun i => (r i).toRegularGroup) (by
    intro h
    obtain ⟨s, hs⟩ := finite_difference h
    obtain ⟨H, _, P, r₀, p, hp, he⟩ := realizes_finite_product r s
    exact one_ne_zero (r₀.mean_one.symm.trans (hs H P r₀ p hp he))))

end Reductive

end

end OAI.RepresentationTheory.Algebraic
