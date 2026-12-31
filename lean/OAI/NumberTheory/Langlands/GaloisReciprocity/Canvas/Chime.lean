module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Organ
public import OAI.NumberTheory.Langlands.LocalBasic

/-!
# Angular-calibration hypothesis and arch rotations

On the infinity stabilizers within the index-two subgroup, the τ kernel
is a trigonometric function of c. Derive from the Meridian orientation
and local character. This is what furnishes a *common* rotation on a
whole piece of an infinity orbit in the mobile property of leaf gates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open Matrix
open scoped ComplexConjugate

open _root_.NumberField
open scoped RealInnerProductSpace

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

variable (τ : URep K) {H : Subgroup K} (c : H →ₜ* ℂ) {n : ℕ} (m : Fin n → ℤ)

structure Chime : Prop where
  norm (g) : ‖c g‖ = 1
  span (D : Subgroup K) (h : H ≤ D) (V : Outline τ D) :
    Nonempty (Organ V.r m)
  spec (x : PlacePt K) (v : InfinitePlace ℚ) (hx : x.rational = v)
      (u : TimeGroup K) (hu : u ∈ x.D) (hk : u.2 ∈ H) :
    (τ.char u.2).re = spectrum m (c ⟨u.2, hk⟩)

/-- Inputs to the height mission and geometric preparation. -/
structure Sung : Prop where
  chime : Chime τ c m
  pos : 0 < n
  dim : 0 < τ.dim
  real (g) : (τ.char g).im = 0
  mask {g} : g ∉ H → τ.char g = 0

namespace Chime
variable {τ c m}

/-- The conclusion at all infinity points follows from the conclusion
at one point, provided its stabilizer reaches both cosets. -/
private lemma propagation (hi : H.index = 2)
    (y : PlacePt K) (j : TimeGroup K) (hj : j ∈ y.D) (hn : j.2 ∉ H)
    (h : ∀ g : TimeGroup K, g ∈ y.D → ∀ hg : g.2 ∈ H,
      (τ.char g.2).re = spectrum m (c ⟨g.2, hg⟩))
    (x : PlacePt K) (he : y.rational = x.rational)
    (u : TimeGroup K) (hu : u ∈ x.D) (hk : u.2 ∈ H) :
    (τ.char u.2).re = spectrum m (c ⟨u.2, hk⟩) := by
  obtain ⟨s, hsy, hs⟩ : ∃ s : TimeGroup K, s • y = x ∧ s.2 ∈ H := by
    obtain ⟨s', hsy⟩ := (y.place_eq_place _ x).mp he
    let s := ZF.subtype K (.id ℚ) s'
    by_cases hs : s.2 ∈ H
    · exact ⟨s, hsy, hs⟩
    · refine ⟨s*j, by rw [mul_smul, (y.mem_D j).mp hj]; exact hsy, ?_⟩
      rw [Prod.snd_mul, Subgroup.mul_mem_iff_of_index_two hi]
      exact iff_of_false hs hn
  have hd : s⁻¹ * u * s ∈ y.D := by
    rw [y.mem_D, mul_smul, mul_smul, hsy, (x.mem_D u).mp hu, ← hsy, inv_smul_smul]
  let a : H := ⟨s.2, hs⟩
  let b : H := ⟨u.2, hk⟩
  have tc : τ.char (s⁻¹ * u * s).2 = τ.char u.2 := by
    unfold URep.char
    rw [Prod.snd_mul, map_mul, trace_mul_comm, ← map_mul]
    simp
  rw [← tc, h _ hd (a⁻¹ * b * a).property]
  change spectrum m (c (a⁻¹ * b * a)) = spectrum m (c b)
  rw [map_mul, mul_comm, ← map_mul, mul_inv_cancel_left]

private lemma lift_unit (x : ℂ) (hx : ‖x‖ = 1) : ∃ z : ℂˣ, (z : ℂ) / conj (z : ℂ) = x := by
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0 < 2 by decide)
  rw [norm_pow] at hx
  have hn : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  refine ⟨Units.mk0 z hz, ?_⟩
  rw [Units.val_mk0, ← Complex.inv_eq_conj hn, div_eq_mul_inv, inv_inv, pow_two]

omit [Stabilizers K] in
private lemma surj (g : TimeGroup K) : ∃ v, ZF.subtype K (.id ℚ) v = g := by
  refine ⟨(g.1, ⟨g.2, ?_⟩), rfl⟩
  rw [mem_KF]
  exact ⟨_, ClosureHom.id_galMap_apply _⟩

lemma of_arch [FullLocal K] [FullLocalBasic K] (hi : H.index = 2)
    {v : InfinitePlace ℚ} (P : Prolong K (.id ℚ) v)
    (hj : (P.locInf (LocalWeil.j _)).2.val ∉ H)
    (hm : ∀ z, (P.locInf (LocalWeil.ofComplex _ z)).2.val ∈ H)
    (hn : ∀ g, ‖c g‖ = 1)
    (hc : ∀ z, c ⟨_, hm z⟩ = (z : ℂ) / conj (z : ℂ))
    (ht : ∀ z, (τ.char (P.locInf (LocalWeil.ofComplex _ z)).2.val).re =
      spectrum m ((z : ℂ) / conj (z : ℂ))) :
    Chime τ c m := by
  let f := (ZF.subtype K (.id ℚ)).comp P.locInf
  have fd (w) : f w ∈ P.pt.D := P.locInf_mem w
  have h (g : TimeGroup K) (hd : g ∈ P.pt.D) (hg : g.2 ∈ H) :
      (τ.char g.2).re = spectrum m (c ⟨g.2, hg⟩) := by
    obtain ⟨g, rfl⟩ := surj g
    have : g ∈ Set.range P.locInf := P.range_locInf.symm ▸ (show g ∈ P.D from hd)
    obtain ⟨w, rfl⟩ := this
    induction w using LocalWeil.arch_cases with
    | pos z => exact (ht z).trans (congrArg _ (hc z).symm)
    | neg hneg z =>
      change (f _).2 ∈ H at hg
      rw [map_mul, Prod.snd_mul, Subgroup.mul_mem_iff_of_index_two hi] at hg
      exact (hj (hg.mp (hm z))).elim
  constructor
  · exact hn
  · intro D hD V
    let g z := f (LocalWeil.ofComplex _ z)
    let k z : H := ⟨(g z).2, hm z⟩
    refine Organ.exists_of_orbit (fun z => c (k z)) (fun z => V.v (g z).2)
      (fun z => hn _) (fun z hz => ?_) (fun i j => ?_)
    · obtain ⟨t, rfl⟩ := lift_unit z hz
      exact ⟨t, hc t⟩
    · refine (V.dot_v (hD (hm i)) (hD (hm j))).trans ?_
      have hd : (g i)⁻¹ * g j ∈ P.pt.D :=
        P.pt.D.mul_mem (P.pt.D.inv_mem (fd _)) (fd _)
      refine (h _ hd ((k i)⁻¹ * k j).2).trans ?_
      change spectrum m (c ((k i)⁻¹ * k j)) = _
      rw [map_mul, map_inv]
  · intro x w hx
    refine propagation hi P.pt (f _) (fd _) hj h x ?_
    rw [hx, Subsingleton.elim w v]
    exact P.place

lemma rotate (h : Chime τ c m) {D : Subgroup K} (V : Outline τ D)
    (O : Organ V.r m) (x : PlacePt K) (v : InfinitePlace ℚ) (hx : x.rational = v)
    {ι : Type} (z : ι → TimeGroup K)
    (hd : ∀ i j, (z i)⁻¹ * z j ∈ x.D) (hm : ∀ i, (z i).2 ∈ D)
    (g : K) (hk : ∀ i, g⁻¹ * (z i).2 ∈ H) :
    ∃ U : Point V.r →ₗᵢ[ℝ] Point V.r, ∀ i, U (O.wave (c ⟨_, hk i⟩)) = V.v (z i).2 := by
  let l i : H := ⟨_, hk i⟩
  apply O.rotation (fun i => c (l i)) (fun i => V.v (z i).2) (fun _ => h.norm _)
  intro i j
  rw [V.dot_v (hm i) (hm j), ← map_inv, ← map_mul]
  have e : ((l i)⁻¹ * l j).val = ((z i)⁻¹ * z j).2 := by
    simp [l, mul_assoc]
  have hu : ((z i)⁻¹ * z j).2 ∈ H := e ▸ ((l i)⁻¹ * l j).property
  refine (h.spec x v hx _ (hd i j) hu).trans ?_
  exact congrArg (spectrum m ∘ c) (Subtype.ext e.symm)

end Chime
end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas
