module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Endpoint.Endpoints
public import OAI.NumberTheory.Langlands.FiniteRS.API
public import OAI.NumberTheory.Langlands.FiniteRS.PairDefs
import OAI.NumberTheory.Langlands.BZ.LetterBasic

/-!
# Three consequences of the segment formula

* Pu:strict from a self-pair pole bound.
* With strictness on one side, temperedness on the other, there
  are no poles in the right half (real part ≥ 1/2).
* Pairing with a unitary supercuspidal, the multiplicity of
  each real pole is read off from the endpoints.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Endpoint

open BZ FiniteRS
open scoped Classical

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

local notation "q" => resCard K

variable (K) in
def power (t : ℝ) : ℂ := (q : ℂ) ^ (t : ℂ)

def point (a b : Seg K) (j : ℕ) : ℝ :=
  -(a.exp + b.exp + ((a.ht : ℝ) + b.ht)/2 - j)

lemma segRoots_eq (a b : Seg K) :
    segRoots a b = (Multiset.range (min a.ht b.ht + 1)).bind fun j =>
      (uscRoots a.base b.base).val.map (power K (point a b j) * ·) := by
  unfold point power
  push_cast
  rfl

lemma norm_power (u : ℝ) : ‖power K u‖ = (q : ℝ) ^ u :=
  Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_of_lt (one_lt_resCard K)) u

variable {x y : Irr K} [Roots K]

lemma norm_prod {σ τ : UPCusp K} {z} (hz : z ∈ uscRoots σ τ) (u : ℝ) :
    ‖power K u * z‖ = (q : ℝ) ^ u := by
  rw [norm_mul, norm_power, Roots.norm_eq hz, mul_one]

public lemma ord_right_half (hx : Strict x) (hy : y.Tempered) {s : ℂ} (hs : 1/2 ≤ s.re) :
    (pairL x y).ord s = 0 := by
  refine MerUnits.ord_ofRoots_eq_zero (one_lt_resCard K) ?_
  intro z hz
  obtain ⟨a, ha, h⟩ := Multiset.mem_bind.mp hz
  obtain ⟨b, hb, h⟩ := Multiset.mem_bind.mp h
  rw [segRoots_eq] at h
  obtain ⟨j, hj, h⟩ := Multiset.mem_bind.mp h
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp h
  rw [norm_prod hw]
  apply Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast one_lt_resCard K)
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp (Nat.le_of_lt_succ (Multiset.mem_range.mp hj))
  rify at h₁ h₂
  unfold point
  rw [hy b hb]
  linarith [(abs_lt.mp (hx a ha)).1]

variable [Classification K]

lemma one_mem (σ τ : UPCusp K) : 1 ∈ uscRoots σ τ.dual ↔ σ = τ := by
  rw [← Complex.cpow_zero (q : ℂ), Roots.mem_cpow, Irr.nu_zero,
    UPCusp.toIrr_dual, Irr.dual_dual]
  exact ⟨UPCusp.ext, fun h ↦ by rw [h]⟩

section strict

lemma self_seg (a : Seg K) :
    power K (-2 * a.exp) ∈ segRoots a a.hermDual.dual := by
  have hj : a.ht ∈ Multiset.range (min a.ht a.hermDual.dual.ht + 1) := by
    rw [Seg.ht_dual, Seg.ht_hermDual, min_self, Multiset.mem_range]
    omega
  rw [segRoots_eq]
  refine Multiset.mem_bind.mpr ⟨_, hj, Multiset.mem_map.mpr ⟨1, (one_mem _ _).mpr rfl, ?_⟩⟩
  rw [mul_one]
  congr 1
  rw [point, Seg.ht_dual, Seg.ht_hermDual, Seg.exp_dual, Seg.exp_hermDual]
  ring

lemma self_pole (hu : x.rep.Unitarizable) {a : Seg K} (ha : a ∈ x.blocks) :
    (pairL x x.dual).ord ((-2 * a.exp : ℝ) : ℂ) < 0 := by
  rw [pairL, MerUnits.ord_ofRoots (one_lt_resCard K), neg_lt_zero, Nat.cast_pos,
    Multiset.count_pos, pairRoots, Irr.blocks_dual]
  exact Multiset.mem_bind.mpr ⟨_, ha, Multiset.mem_bind.mpr
    ⟨_, Multiset.mem_map.mpr ⟨_, mirror hu ha, rfl⟩, self_seg a⟩⟩

/-- Strictness via the local self-pair. -/
public theorem strict (hu : x.rep.Unitarizable)
    (hp : ∀ t : ℝ, 1 ≤ t → 0 ≤ (pairL x x.dual).ord t) :
    Strict x := by
  have b {a} (ha : a ∈ x.blocks) : -(1/2) < a.exp := by
    by_contra! h
    exact (self_pole hu ha).not_ge (hp _ (by linarith))
  intro a ha
  exact abs_lt.mpr ⟨b ha, neg_lt_neg_iff.mp (b (mirror hu ha))⟩

end strict

omit [Roots K] [Classification K] in
lemma seg_probe (a : Seg K) (σ : UPCusp K) :
    segRoots a (centered σ 0) =
      (uscRoots a.base σ).val.map (power K (endpoint a) * ·) := by
  have e : point a (centered σ 0) 0 = endpoint a := by
    rw [point, centered_ht, centered_exp, endpoint, tip, Nat.cast_zero]
    ring
  rw [segRoots_eq, centered_ht, Nat.min_zero, show Multiset.range (0+1) = {0} from rfl,
    Multiset.singleton_bind, centered_base, e]

lemma count_seg_probe (a : Seg K) (σ : UPCusp K) (t : ℝ) :
    (segRoots a (centered σ.dual 0)).count (power K t) =
      if (σ, t) = key a then 1 else 0 := by
  have hq : 1 < (q : ℝ) := by exact_mod_cast one_lt_resCard K
  have hn : power K (endpoint a) ≠ 0 := by
    rw [← norm_pos_iff, norm_power]
    exact Real.rpow_pos_of_pos (zero_lt_one.trans hq) _
  rw [seg_probe]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    apply le_antisymm
    · apply Multiset.nodup_iff_count_le_one.mp
      exact Multiset.Nodup.map (fun _ _ ↦ mul_left_cancel₀ hn) (uscRoots _ _).nodup
    · exact Multiset.count_pos.mpr (Multiset.mem_map.mpr
        ⟨1, (one_mem _ _).mpr rfl, mul_one _⟩)
  · rename_i h
    apply Multiset.count_eq_zero.mpr
    intro hh
    obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp hh
    have ee := congrArg norm he
    rw [norm_prod hz, norm_power] at ee
    obtain rfl := (Real.strictMono_rpow_of_base_gt_one hq).injective ee
    have : z = 1 := mul_left_cancel₀ hn (he.trans (mul_one _).symm)
    subst z
    exact h (by rw [← (one_mem _ _).mp hz]; rfl)

/-- Real pole multiplicities in a supercuspidal probe. -/
public theorem count_probe (x : Irr K) (σ : UPCusp K) (t : ℝ) :
    (pairRoots x σ.toIrr.dual).count ((q : ℂ)^(t : ℂ)) = edge x σ t := by
  rw [← UPCusp.toIrr_dual, pairRoots, blocks_probe, edge, ← Multiset.bind_singleton,
    Multiset.count_bind, Multiset.count_bind]
  congr 1
  refine Multiset.map_congr rfl (fun a _ ↦ ?_)
  rw [Multiset.singleton_bind, Multiset.count_singleton]
  exact count_seg_probe a σ t

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Endpoint
