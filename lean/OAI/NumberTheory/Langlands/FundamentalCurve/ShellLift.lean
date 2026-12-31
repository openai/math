module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shell
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointCore
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointRestrict
import OAI.NumberTheory.Langlands.Ratio
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Lifting and ratios by separation
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Set Filter Topology ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith}

/-- Points collectively controlling growth of a torsion size. -/
@[expose] def Collects (K : Set (Point R)) (l : R.C → ℝ) : Prop :=
  ∀ (N : R.C) [IsTorsion N] (Z : R.C) (m : ℝ), (∀ x ∈ K, x Z ≤ m) → l (N ⊗ₒ Z) ≤ m * l N

variable {K : Set (Point R)} {l : R.C → ℝ}

theorem Collects.mono {K' : Set (Point R)} (h : Collects K l) (sub : K ⊆ K') :
    Collects K' l :=
  fun N _ Z m g => h N Z m fun x hx => g x (sub hx)

theorem collects_ratio [HavePointCore] (hl : IsTorsionSize l) :
    Collects {x | x.coord ∈ Point.ratioSet l} l :=
  fun N _ Z _ => hl.tensor_le_of_point N Z

theorem Collects.restrict (m : Map R S) {J : Set (Point S)} (h : Collects J S.deg) :
    Collects (Point.restrict m '' J) R.deg := by
  intro N _ Z c hc
  have : IsTorsion (m.c N) := by
    have r : S.rk (m.c N) = R.rk N :=
      (S.rank_iso (m.fiber.app N)).trans (m.rank_eq _)
    exact ⟨S.rank_eq_zero.mp (r.trans (IsTorsion.rk_eq _))⟩
  rw [← m.deg_eq, ← m.deg_eq, ← S.deg_iso (m.tc.mul ..)]
  exact h _ _ _ (fun x hx => hc _ ⟨x,hx,rfl⟩)

/-- Suppose a supported reading can be paid for with a torsion size. Then
if its support lies apart from a collecting set, it is zero on torsion. -/
theorem Collects.vanish (h : Collects K l) (hc : IsCompact K)
    {a : R.C → ℝ} {A : Set (Point R)} (r : IsReading a) (s : Spectator a)
    (paid : ∀ M : R.C, ∀ [IsTorsion M], a M ≤ l M)
    (ha : (PointTest.booster R).Supported (fun t => t.via a) A) (hA : IsCompact A)
    (sep : ∀ x ∈ K, ∀ y ∈ A, ¬ y ≤ x)
    (M : R.C) [IsTorsion M] :
    a M = 0 := by
  obtain ⟨X,p,hX,hp⟩ := R.cover' M
  have : IsBundle X := ⟨hX⟩
  let f ε := ε * a X + ε * l M
  suffices a M ≤ f 0 by exact le_antisymm (by simpa [f] using this) (r.nonneg _)
  apply ge_of_tendsto ((show Continuous f by unfold f; fun_prop).continuousWithinAt (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨t,high,low⟩ := ha.separate hc hA
    (fun _ hx _ hy => Point.exists_resp_lt (sep _ hx _ hy)) he ε he
  have q := h M t.f.range.quot (ε * R.rk t.tgt.obj)
    (fun x hx => by
      rw [t.quot]
      exact mul_le_mul_of_nonneg_right (by linarith only [high x hx]) t.pos.le)
  have b := (t.low_loss r s hp low).trans ((paid _).trans q)
  apply le_of_mul_le_mul_left _ t.pos
  dsimp only [f]
  linarith only [b]

namespace Shells

variable {G : Type} [TopologicalSpace G] [Group G]
  {g : G → Point R → Point R} (h : Shells g) {x : Point R}

include h

theorem mem_of_collects (hx : ¬ x.IsGeneric) (k : Collects K R.deg) (hc : IsCompact K) :
    x ∈ K := by
  by_contra nx
  have nb : (fun z => g z x) ⁻¹' Kᶜ ∈ 𝓝 1 :=
    (hc.isClosed.isOpen_compl.preimage (h.orbit x)).mem_nhds (by simpa [h.one] using nx)
  obtain ⟨V,hV,a,ha,M,_,p⟩ := h.small x hx _ nb
  have b := ha.backing x
  apply p.ne'
  refine k.vanish hc b.read b.spectator b.paid b.supported b.compact ?_ M
  rintro y hy _ ⟨z,hz,rfl⟩ cmp
  have e := h.maximal (h.translate_ng hx z) cmp
  subst y; exact hV hz hy

variable [HavePointCore]

omit h in
private theorem ratio_compact (R : Arith) :
    IsCompact {x : Point R | x.coord ∈ Point.ratioSet R.deg} :=
  (isClosed_closure.preimage Point.embedding.continuous).isCompact

/-- Every nongeneric point is a pointwise limit of degree ratios. -/
theorem ratio (hx : ¬ x.IsGeneric) : x.coord ∈ Point.ratioSet R.deg :=
  h.mem_of_collects hx (collects_ratio (IsBoundedSize.degree R).toIsTorsionSize)
    (ratio_compact R)

theorem lift_ratio (hx : ¬ x.IsGeneric) (m : Map R S) :
    ∃ y : Point S, y.coord ∈ Point.ratioSet S.deg ∧ y.restrict m = x :=
  h.mem_of_collects hx
    ((collects_ratio (IsBoundedSize.degree S).toIsTorsionSize).restrict m)
    ((ratio_compact S).image (Point.continuous_restrict m))

theorem lift (m : Map R S) : Function.Surjective (Point.restrict m) := by
  intro x
  by_cases hx : x.IsGeneric
  · exact ⟨Point.generic _, (Point.isGeneric_iff.mp ((show (Point.generic S).IsGeneric
      from fun _ => rfl).restrict m)).trans (Point.isGeneric_iff.mp hx).symm⟩
  obtain ⟨y,-,rfl⟩ := h.lift_ratio hx m
  exact ⟨y,rfl⟩

end Shells


/-- If one cost is supported on both compact sets, there are points with an
order comparison between them. -/
theorem exists_le_of_supported {A B : Set (Point R)} (ha : IsCompact A) (hb : IsCompact B)
    {c : PointTest R → ℝ} (ca : (PointTest.booster R).Supported c A)
    (cb : (PointTest.booster R).Supported c B) :
    ∃ x ∈ A, ∃ y ∈ B, x ≤ y := by
  by_contra! h
  obtain ⟨t,high,low⟩ := ca.separate hb ha
    (fun _ hy _ hx => Point.exists_resp_lt (h _ hx _ hy))
    (by norm_num : (0:ℝ) < 1/3) (1/3) (by norm_num)
  linarith only [cb.high _ _ high, low]

namespace Shells

variable {G : Type} [TopologicalSpace G] [Group G]
  {g : G → Point R → Point R} (h : Shells g)
include h

/-- Two points have the same image modulo a compact subgroup, provided one
can find a response supported on translates of each of the two points,
with translates as close as we like to the subgroup. -/
theorem fiber {K : Subgroup G} (hk : IsCompact (K : Set G)) (x y : Point R)
    (hc : ∀ U : Set G, IsOpen U → (K : Set G) ⊆ U →
      ∃ V ⊆ U, IsCompact V ∧ ∃ c,
        (PointTest.booster R).Supported c (translates g V x) ∧
        (PointTest.booster R).Supported c (translates g V y)) :
    ∃ z ∈ K, g z x = y := by
  suffices q : ¬Disjoint (translates g K x) (translates g K y) by
    obtain ⟨_,⟨z,hz,rfl⟩,⟨w,hw,e⟩⟩ := Set.not_disjoint_iff.mp q
    refine ⟨_,K.mul_mem (K.inv_mem hw) hz, ?_⟩
    change g w y = g z x at e
    rw [h.mul, ← e, ← h.mul, inv_mul_cancel, h.one]
  intro bad
  have ng : ¬x.IsGeneric ∨ ¬y.IsGeneric := by
    by_contra! ng
    have : x = y := Point.ext fun X => (ng.1 X).trans (ng.2 X).symm
    subst y
    exact Set.disjoint_left.mp bad ⟨1,K.one_mem,rfl⟩ ⟨1,K.one_mem,rfl⟩
  obtain ⟨A,B,oA,oB,Ax,By,d⟩ := SeparatedNhds.of_isCompact_isCompact
    (hk.image (h.orbit x)) (hk.image (h.orbit y)) bad
  obtain ⟨V,hV,kv,c,cx,cy⟩ := hc _
    ((oA.preimage (h.orbit x)).inter (oB.preimage (h.orbit y)))
    (fun z hz => ⟨Ax ⟨z,hz,rfl⟩,By ⟨z,hz,rfl⟩⟩)
  have kx := kv.image (h.orbit x)
  have ky := kv.image (h.orbit y)
  rcases ng with hx|hy
  · obtain ⟨_,⟨z,hz,rfl⟩,_,⟨w,hw,rfl⟩,le⟩ := exists_le_of_supported kx ky cx cy
    have eq := h.maximal (h.translate_ng hx z) le
    exact Set.disjoint_left.mp d (hV hz).1 (show g z x ∈ B by rw [eq]; exact (hV hw).2)
  · obtain ⟨_,⟨w,hw,rfl⟩,_,⟨z,hz,rfl⟩,le⟩ := exists_le_of_supported ky kx cy cx
    have eq := h.maximal (h.translate_ng hy w) le
    exact Set.disjoint_left.mp d (hV hz).1 (eq ▸ (hV hw).2)

end Shells
end OAI.NumberTheory.Langlands.FundamentalCurve
