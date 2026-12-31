module

public import OAI.NumberTheory.Langlands.ArchGalois
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Units

/-!
# Implementing local Weil groups: common core & archimedean model

Internal. Public interface in `LocalBasic`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWeil

open Topology

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

public structure Core where
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [tg : IsTopologicalGroup G]
  [t2 : T2Space G]
  [lc : LocallyCompactSpace G]
  toGal : G →ₜ* AbsGal K
  time : G →ₜ* Multiplicative ℝ

attribute [instance] Core.group Core.top Core.tg Core.t2 Core.lc

variable [IsArch K]

public structure ArchData (m : Core K) where
  ofC : ℂˣ →ₜ* m.G
  emb : IsOpenEmbedding ofC
  exact (x) : m.toGal x = 1 ↔ x ∈ Set.range ofC
  time_ofC (z) : (m.time (ofC z)).toAdd = 2 * Real.log ‖(z : ℂ)‖
  j : m.G
  gal_j : m.toGal j = AbsGal.archConj K
  time_j : m.time j = 1
  j_sq : absDegree K = 1 → j ^ 2 = ofC (-1)
  j_mul : absDegree K = 1 → ∀ z, j * ofC z = ofC (star z) * j
  trivial : absDegree K = 2 → j = 1

open scoped Classical

@[ext] structure Pair (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] where
  z : ℂˣ
  gal : AbsGal K

variable {K}

-- Twisted product: coordinates z for the positive sheet, z·j on the other.
instance : Mul (Pair K) :=
  ⟨fun x y =>
    ⟨if x.gal = 1 then x.z * y.z else x.z * star y.z * (if y.gal = 1 then 1 else -1),
     x.gal * y.gal⟩⟩

instance : One (Pair K) := ⟨⟨1, 1⟩⟩

instance : Inv (Pair K) :=
  ⟨fun x => ⟨if x.gal = 1 then x.z⁻¹ else - (star x.z)⁻¹, x.gal⟩⟩

lemma pair_mul (x y : Pair K) :
    x * y = ⟨if x.gal = 1 then x.z * y.z else x.z * star y.z * (if y.gal = 1 then 1 else -1),
              x.gal * y.gal⟩ := rfl

lemma pair_one : (1 : Pair K) = ⟨1, 1⟩ := rfl

lemma pair_inv (x : Pair K) :
    x⁻¹ = ⟨if x.gal = 1 then x.z⁻¹ else - (star x.z)⁻¹, x.gal⟩ := rfl

instance : Group (Pair K) where
  one_mul x := by simp [pair_one, pair_mul]
  mul_one x := by simp [pair_one, pair_mul]
  mul_assoc x y z := by
    refine Pair.ext ?_ (mul_assoc x.gal y.gal z.gal)
    by_cases hx : x.gal = 1
    · by_cases hy : y.gal = 1 <;> simp [pair_mul, hx, hy, mul_assoc]
    by_cases hy : y.gal = 1
    · simp [pair_mul, hx, hy, star_mul', mul_assoc]
    by_cases hz : z.gal = 1
    · simp [pair_mul, hx, hy, hz, AbsGal.arch_mul hx hy, star_mul', mul_assoc]
    · have h (t : ℂˣ) : star (-t) = -star t := Units.ext (star_neg (t : ℂ))
      simp [pair_mul, hx, hy, hz, AbsGal.arch_mul hx hy, AbsGal.arch_mul hy hz, star_mul', mul_assoc, h]
  inv_mul_cancel x := by
    by_cases hx : x.gal = 1
    · simp [pair_inv, pair_mul, pair_one, hx]
    · simp [pair_inv, pair_mul, pair_one, hx, AbsGal.arch_mul hx hx]

instance : TopologicalSpace (Pair K) :=
  .induced (fun x => (x.z, x.gal)) inferInstance

def pairHomeo (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] :
    Pair K ≃ₜ ℂˣ × AbsGal K :=
  Equiv.toHomeomorphOfIsInducing
    { toFun := fun x => (x.z, x.gal)
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } ⟨rfl⟩

instance : T2Space (Pair K) := (pairHomeo K).isEmbedding.t2Space

instance : LocallyCompactSpace (Pair K) :=
  (pairHomeo K).isOpenEmbedding.locallyCompactSpace

lemma cont_z : Continuous (fun x : Pair K => x.z) :=
  (pairHomeo K).continuous.fst

lemma cont_gal : Continuous (fun x : Pair K => x.gal) :=
  (pairHomeo K).continuous.snd

variable {X : Type} [TopologicalSpace X]

lemma cont_mk {f : X → ℂˣ} {g : X → AbsGal K}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => Pair.mk (f x) (g x) :=
  (pairHomeo K).symm.continuous.comp (hf.prodMk hg)

lemma cont_if {z : X → Pair K} {f g : X → ℂˣ}
    (hz : Continuous z) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => if (z x).gal = 1 then f x else g x := by
  have := AbsGal.finite_arch K
  have : IsClopen {x | (z x).gal = 1} :=
    (isClopen_discrete ({1} : Set (AbsGal K))).preimage (cont_gal.comp hz)
  refine Continuous.if ?_ hf hg
  rw [this.frontier_eq]
  simp

instance : IsTopologicalGroup (Pair K) where
  continuous_mul := by
    simp only [pair_mul]
    refine cont_mk ?_ ((cont_gal.comp continuous_fst).mul (cont_gal.comp continuous_snd))
    refine cont_if continuous_fst ((cont_z.comp continuous_fst).mul (cont_z.comp continuous_snd)) ?_
    exact ((cont_z.comp continuous_fst).mul (cont_z.comp continuous_snd).star).mul
      (cont_if continuous_snd continuous_const continuous_const)
  continuous_inv := by
    simp only [pair_inv]
    refine cont_mk (cont_if continuous_id cont_z.inv ?_) cont_gal
    exact ((continuous_const (y := (-1 : ℂˣ))).mul (cont_z (K := K)).star.inv).congr
      (fun _ => neg_one_mul _)

variable (K)

def pairTime : Pair K →ₜ* Multiplicative ℝ where
  toFun x := .ofAdd (2 * Real.log ‖(x.z : ℂ)‖)
  map_one' := by simp [pair_one]
  map_mul' x y := by
    have h : ‖((x * y).z : ℂ)‖ = ‖(x.z : ℂ)‖ * ‖(y.z : ℂ)‖ := by
      rw [pair_mul]
      split
      · simp
      · split <;> simp
    rw [h, Real.log_mul (norm_ne_zero_iff.mpr x.z.ne_zero) (norm_ne_zero_iff.mpr y.z.ne_zero),
      mul_add]
    rfl
  continuous_toFun :=
    (continuous_const (y := (2 : ℝ))).mul
      ((Units.continuous_val.comp (cont_z (K := K))).norm.log
        (fun x => norm_ne_zero_iff.mpr x.z.ne_zero))

def pairOfC : ℂˣ →ₜ* Pair K where
  toFun z := ⟨z, 1⟩
  map_one' := rfl
  map_mul' x y := by simp [pair_mul]
  continuous_toFun := cont_mk continuous_id continuous_const

lemma pair_exact (x : Pair K) : x.gal = 1 ↔ x ∈ Set.range (pairOfC K) := by
  constructor
  · exact fun h => ⟨x.z, Pair.ext rfl h.symm⟩
  · rintro ⟨_, rfl⟩
    rfl

lemma pair_emb : IsOpenEmbedding (pairOfC K) := by
  have := AbsGal.finite_arch K
  refine ⟨IsEmbedding.of_leftInverse (fun _ => rfl) cont_z (pairOfC K).continuous, ?_⟩
  have h : Pair.gal ⁻¹' {1} = Set.range (pairOfC K) := Set.ext (pair_exact K)
  rw [← h]
  exact (isOpen_discrete _).preimage cont_gal

def pairJ : Pair K := ⟨1, AbsGal.archConj K⟩

lemma pairJ_sq (h : absDegree K = 1) : pairJ K ^ 2 = pairOfC K (-1) := by
  have hn := AbsGal.archConj_ne_one h
  simp [pow_two, pair_mul, pairJ, hn, AbsGal.arch_mul hn hn]
  rfl

lemma pairJ_mul (h : absDegree K = 1) (z) :
    pairJ K * pairOfC K z = pairOfC K (star z) * pairJ K := by
  change pairJ K * Pair.mk z 1 = Pair.mk (star z) 1 * pairJ K
  simp [pair_mul, pairJ, AbsGal.archConj_ne_one h]

lemma pairJ_time : pairTime K (pairJ K) = 1 := by
  change Multiplicative.ofAdd (2 * Real.log ‖(1 : ℂ)‖) = 1
  simp

public theorem arch_exists : ∃ m, Nonempty (ArchData K m) := by
  let g : Pair K →ₜ* AbsGal K :=
    ⟨⟨⟨Pair.gal, rfl⟩, fun _ _ => rfl⟩, cont_gal⟩
  refine ⟨{ G := Pair K, toGal := g, time := pairTime K }, ⟨?_⟩⟩
  exact {
    ofC := pairOfC K
    emb := pair_emb K
    exact := pair_exact K
    time_ofC := fun _ => rfl
    j := pairJ K
    gal_j := rfl
    time_j := pairJ_time K
    j_sq := pairJ_sq K
    j_mul := pairJ_mul K
    trivial := fun h => Pair.ext rfl (AbsGal.eq_one_of_complex h _) }

end OAI.NumberTheory.Langlands.LocalWeil
