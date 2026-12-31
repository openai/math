module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare.Bump
import Mathlib.Topology.UrysohnsLemma

/-!
# Poincaré transfer from a finite set of places

`TransferProblem.exists_transfer` abstracts the elementary periodization part
of Paper 6 pu:globalization. We lift functions on an adelic factor `H` (a finite
product of prescribed local groups) to automorphic functions on `G`. The lift is
linear on admissible functions, intertwines right translations in `H`, is invariant
under the unramified subgroup elsewhere, and does not vanish on a given test function.

A mild convenience: we don't need a model of the complementary factor away from `H`.
Instead we construct the auxiliary bump already on `G`, then feed it the complementary
projection as an element of `G`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare

open Set
open scoped Pointwise

/-- Geometry for Poincaré transfer. `G` the adelic group, `Γ` the rational points,
`Z` the adelic center, `H` the finite product of prescribed local groups. The map
to `L` (e.g. archimedean group modulo center) kills `H, K, Z` while separating
rational classes; detects the finitely many classes we have to cut off. -/
structure TransferProblem (G Γ Z H L : Type)
    [Group G] [TopologicalSpace G] [Group Γ] [Group Z] [TopologicalSpace Z]
    [Group H] [TopologicalSpace H] [Group L] [TopologicalSpace L] where
  rat : Γ →* G
  z : Z →* G
  proper : IsProperMap z
  central (t x) : z t * x = x * z t
  inc : H →* G
  pr : G →* H
  split (x) : pr (inc x) = x
  cinc : Continuous inc
  cpr : Continuous pr
  cut : Z → Z
  z_cut (t) : z (cut t) = inc (pr (z t))
  K : Subgroup G
  compact : IsCompact (K : Set G)
  k_pr (k) : k ∈ K → pr k = 1
  k_inc (k) : k ∈ K → ∀ h, k * inc h = inc h * k
  χ : Z →* ℂ
  cχ : Continuous χ
  uχ (t) : ‖χ t‖ = 1
  unram (t) : z t ∈ K → χ t = 1
  away : G →* L
  caway : Continuous away
  away_z (t) : away (z t) = 1
  away_inc (x) : away (inc x) = 1
  away_k (k) : k ∈ K → away k = 1
  detects (a) : away (rat a) = 1 → ∃ t, rat a = z t ∧ χ t = 1
  finite (S : Set G) : IsCompact S →
    ((away ∘ rat) '' {a | ∃ t, z t * rat a ∈ S}).Finite

namespace TransferProblem

variable {G Γ Z H L : Type}
  [Group G] [TopologicalSpace G] [Group Γ] [Group Z] [TopologicalSpace Z]
  [Group H] [TopologicalSpace H] [Group L] [TopologicalSpace L]
  (P : TransferProblem G Γ Z H L)

/-- The admissible local seeds, with indicated central character. -/
structure Good (f : H → ℂ) : Prop where
  cont : Continuous f
  support : CompactMod (P.pr ∘ P.z) f
  center (t x) : f (x * P.pr (P.z t)) = P.χ (P.cut t) * f x

structure Auto (F : G → ℂ) : Prop where
  cont : Continuous F
  bdd : ∃ C, ∀ x, ‖F x‖ ≤ C
  rat (a x) : F (P.rat a * x) = F x
  center (t x) : F (x * P.z t) = P.χ t * F x
  fixed (k) : k ∈ P.K → ∀ x, F (x * k) = F x

/-- A linear transfer (totalized to all functions). -/
structure Transfer where
  lift : (H → ℂ) → (G → ℂ)
  auto {f} : P.Good f → P.Auto (lift f)
  add {f g} : P.Good f → P.Good g → lift (f + g) = lift f + lift g
  smul (c : ℂ) (f) : lift (c • f) = c • lift f
  right (f h x) : lift (fun y ↦ f (y * h)) x = lift f (x * P.inc h)

/-- Strip off the chosen local components. -/
def rest (x : G) : G := x * P.inc ((P.pr x)⁻¹)

lemma rest_inc (x h) : P.rest (x * P.inc h) = P.rest x := by
  rw [rest, rest, map_mul, P.split, mul_inv_rev, map_mul, map_inv, mul_assoc, mul_inv_cancel_left]

lemma rest_k {k} (hk : k ∈ P.K) (x) : P.rest (x * k) = P.rest x * k := by
  rw [rest, rest, map_mul, P.k_pr k hk, mul_one, mul_assoc, P.k_inc k hk, mul_assoc]

lemma rest_center (x t) :
    P.rest (x * P.z t) * P.z (P.cut t) = P.rest x * P.z t := by
  rw [rest, rest, map_mul, mul_inv_rev, map_mul,
    mul_assoc, ← P.central (P.cut t), P.z_cut, map_inv,
    mul_inv_cancel_left, mul_assoc, P.central, mul_assoc]

structure Bump where
  val : G → ℂ
  cont : Continuous val
  support : CompactMod P.z val
  nz : val 1 ≠ 0
  center (t x) : val (x * P.z t) = P.χ t * val x
  fixed (k) : k ∈ P.K → ∀ x, val (x * k) = val x

namespace Bump

variable {P} (b : P.Bump) {f : H → ℂ}

def seed (f : H → ℂ) (x : G) : ℂ := b.val (P.rest x) * f (P.pr x)

lemma seed_center (hf : P.Good f) (t x) :
    b.seed f (x * P.z t) = P.χ t * b.seed f x := by
  rw [seed, seed, map_mul, hf.center, ← mul_assoc, mul_comm _ (P.χ _),
    ← b.center, P.rest_center, b.center, mul_assoc]

lemma seed_compact [ContinuousMul G] (hf : P.Good f) :
    CompactMod P.z (b.seed f) := by
  obtain ⟨S, hS, hs⟩ := b.support
  obtain ⟨T, hT, ht⟩ := hf.support
  refine ⟨S * P.inc '' T, hS.mul (hT.image P.cinc), ?_⟩
  intro x hx
  rw [seed] at hx
  obtain ⟨s, hs'⟩ := hs _ (left_ne_zero_of_mul hx)
  obtain ⟨t, ht'⟩ := ht _ (right_ne_zero_of_mul hx)
  refine ⟨s * P.cut t, ?_⟩
  have eqn : P.z (s * P.cut t) * x =
      (P.z s * P.rest x) * P.inc (P.pr (P.z t) * P.pr x) := by
    rw [map_mul, map_mul, ← P.z_cut, mul_assoc, mul_assoc (P.z s),
      ← mul_assoc (P.rest x), ← P.central, mul_assoc (P.z (P.cut t)),
      rest, map_inv, inv_mul_cancel_right]
  rw [eqn]
  exact mul_mem_mul hs' (mem_image_of_mem _ ht')

lemma seed_cont [IsTopologicalGroup G] (hf : P.Good f) : Continuous (b.seed f) := by
  have hr : Continuous P.rest := by
    unfold rest
    simp only [map_inv]
    exact continuous_id'.mul (P.cinc.comp P.cpr).inv
  exact (b.cont.comp hr).mul (hf.cont.comp P.cpr)

lemma seed_rat (hf : P.Good f) (a d)
    (h : P.away (P.rat a) = P.away (P.rat d)) (x) :
    b.seed f (P.rat a * x) = b.seed f (P.rat d * x) := by
  obtain ⟨t, ht, ht1⟩ := P.detects (a * d⁻¹) (by
    rw [map_mul, map_inv, map_mul, map_inv, h, mul_inv_cancel])
  have : P.rat a = P.z t * P.rat d := by
    rw [← ht, ← map_mul, inv_mul_cancel_right]
  rw [this, mul_assoc, P.central, b.seed_center hf, ht1, one_mul]

def cut (φ : L → ℂ) (hc : Continuous φ) (h1 : φ 1 ≠ 0) : P.Bump where
  val x := b.val x * φ (P.away x)
  cont := b.cont.mul (hc.comp P.caway)
  support := by
    obtain ⟨S, hS, hs⟩ := b.support
    exact ⟨S, hS, fun x hx ↦ hs x (left_ne_zero_of_mul hx)⟩
  nz := mul_ne_zero b.nz (by rwa [map_one])
  center t x := by rw [b.center, map_mul, P.away_z, mul_one, mul_assoc]
  fixed k hk x := by rw [b.fixed k hk, map_mul, P.away_k k hk, mul_one]

/-- Cut off the finitely many unwanted rational classes. -/
lemma separate [ContinuousMul G] [RegularSpace L] [T1Space L] [LocallyCompactSpace L]
    (b : P.Bump) (hf : P.Good f) :
    ∃ b' : P.Bump, ∀ a, P.away (P.rat a) ≠ 1 → b'.seed f (P.rat a) = 0 := by
  obtain ⟨S, hS, hs⟩ := b.seed_compact hf
  obtain ⟨φ, h1, h0, _⟩ := exists_continuous_one_zero_of_isCompact
    (s := {(1 : L)}) isCompact_singleton ((P.finite S hS).sdiff (t := {1})).isClosed
    (disjoint_singleton_left.mpr fun h ↦ h.2 rfl)
  have hφ : (φ 1 : ℂ) ≠ 0 := by
    have : φ 1 = 1 := h1 rfl
    rw [this, Complex.ofReal_one]
    exact one_ne_zero
  refine ⟨b.cut (fun x ↦ φ x) (Complex.continuous_ofReal.comp φ.continuous) hφ, ?_⟩
  intro a ha
  change b.val _ * (φ (P.away (P.rest (P.rat a))) : ℂ) * _ = 0
  rw [rest, map_mul, P.away_inc, mul_one, mul_right_comm]
  by_cases hx : b.seed f (P.rat a) = 0
  · exact mul_eq_zero_of_left hx _
  · have : φ (P.away (P.rat a)) = 0 :=
      h0 ⟨⟨a, hs _ hx, rfl⟩, ha⟩
    rw [this, Complex.ofReal_zero, mul_zero]

end Bump

/-- Index group of rational classes. -/
abbrev Index := (P.away.comp P.rat).range

def rep (i : P.Index) : Γ := Classical.choose i.property

lemma away_rep (i : P.Index) : P.away (P.rat (P.rep i)) = i :=
  Classical.choose_spec i.property

variable [IsTopologicalGroup G]

lemma seed_locFinite (b : P.Bump) {f} (hf : P.Good f) :
    LocFinite (P.rat ∘ P.rep) (b.seed f) := by
  refine locFinite_of_compactMod (b.seed_compact hf) fun S hS ↦ ?_
  refine ((P.finite S hS).preimage Subtype.val_injective.injOn).subset ?_
  intro i hi
  exact ⟨P.rep i, hi, P.away_rep i⟩

variable [LocallyCompactSpace G]

def transfer (b : P.Bump) : P.Transfer where
  lift f := period (P.rat ∘ P.rep) (b.seed f)
  auto {f} hf := by
    let F := period (P.rat ∘ P.rep) (b.seed f)
    have rat (a x) : F (P.rat a * x) = F x :=
      period_left_mod _ (P.away.comp P.rat).rangeRestrict _
        (fun i ↦ Subtype.ext (P.away_rep i))
        (fun a d h ↦ b.seed_rat hf a d (congrArg Subtype.val h)) a x
    have hc := period_continuous (b.seed_cont hf) (P.seed_locFinite b hf)
    have center (t x) : F (x * P.z t) = P.χ t * F x :=
      period_right (b.seed_center hf t) _ x
    refine ⟨hc, period_bdd hc (b.seed_compact hf) (fun i ↦ rat _) ?_, rat, center, ?_⟩
    · intro t x
      change ‖F _‖ = ‖F _‖
      rw [P.central, center, norm_mul, P.uχ, one_mul]
    · intro k hk x
      refine tsum_congr fun i ↦ ?_
      rw [← mul_assoc, Bump.seed, P.rest_k hk, b.fixed k hk, map_mul, P.k_pr k hk, mul_one]
      rfl
  add {f g} hf hg := by
    have : b.seed (f + g) = b.seed f + b.seed g :=
      funext fun x ↦ mul_add _ _ _
    rw [this, period_add (P.seed_locFinite b hf) (P.seed_locFinite b hg)]
  smul c f := by
    have : b.seed (c • f) = c • b.seed f :=
      funext fun x ↦ mul_left_comm _ c _
    rw [this, period_smul]
  right f h x := by
    refine tsum_congr fun i ↦ ?_
    rw [← mul_assoc, Bump.seed, Bump.seed, P.rest_inc, map_mul _ _ (P.inc h), P.split]

theorem exists_transfer [T2Space G]
    [IsTopologicalGroup Z] [LocallyCompactSpace Z]
    [RegularSpace L] [T1Space L] [LocallyCompactSpace L]
    {f} (hf : P.Good f) (hf1 : f 1 ≠ 0) :
    ∃ T : P.Transfer, T.lift f 1 ≠ 0 := by
  obtain ⟨b₀, hc, hs, hn, he, hk⟩ := exists_bump_mod
    P.z P.proper P.central P.K P.compact P.χ P.cχ P.unram
  obtain ⟨b, hb⟩ := Bump.separate ⟨b₀, hc, hs, hn, he, hk⟩ hf
  refine ⟨P.transfer b, ?_⟩
  change (∑' i, b.seed f (P.rat (P.rep i) * 1)) ≠ 0
  rw [tsum_eq_single 1, b.seed_rat hf (P.rep 1) 1 (by
    rw [P.away_rep, map_one, map_one]; rfl)]
  · simpa only [map_one, mul_one, Bump.seed, rest, inv_one] using mul_ne_zero b.nz hf1
  · intro i hi
    rw [mul_one]
    refine hb _ ?_
    rw [P.away_rep]
    exact fun h ↦ hi (Subtype.ext h)

end TransferProblem

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare
