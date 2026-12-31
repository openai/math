module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Intersection on two axes
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Langlands

open scoped Langlands.Ac
open Langlands.ArithmeticIntersections Langlands.WireSys

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [T.ProductLaws]
  {J : Type} [Finite J] {X : B.R.N} {x y : J}

/-- Cross-axis intersection: rank characterized by translating to one common axis. -/
theorem isGLB_axis_pair (hne : x ≠ y) (p q : T.unary.pred X) :
    IsGLB (Set.range fun z : J → T.Z ↦
      rk (T.D.action.act (z x) p ⊓ T.D.action.act (z y) q))
      (rk (T.axis x p ⊓ T.axis y q)) := by
  classical
  simpa [axis, hne.symm] using
    T.product.rank_law {x, y} (fun j ↦ if j = x then p else q)


theorem rk_axis_pair_le (hne : x ≠ y) (p q : T.unary.pred X) :
    rk (T.axis x p ⊓ T.axis y q) ≤ rk (p ⊓ q) :=
  (T.isGLB_axis_pair hne p q).1 ⟨fun _ ↦ 1, by simp⟩

theorem eq_axis_of_fixed (p : T.unary.pred X) (hp : ∀ z, T.D.action.act z p = p)
    (x y : J) : T.axis x p = T.axis y p := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  have h : rk p ≤ rk (T.axis x p ⊓ T.axis y p) := (T.isGLB_axis_pair hne p p).2 (by
    rintro _ ⟨z, rfl⟩
    simp [hp])
  exact (eq_of_le_of_rk_ge inf_le_left (by rwa [Emb.rk_app])).symm.trans
    (eq_of_le_of_rk_ge inf_le_right (by rwa [Emb.rk_app]))

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI]

omit [T.ProductLaws] in
theorem mem_of_clear {p : B.R.wires.pred X}
    (hp : (B.R.ofN X).Clear p) : T.D.sub.mem p :=
  ((Level.full (T := T)).mem_iff_core p).mpr
    ((Level.full (T := T)).sample_action.core_clear (B.R.neutral_ofN X) hp)

theorem enter_clear {p : B.R.wires.pred X}
    (hp : (B.R.ofN X).Clear p) (x y : J) :
    T.enter x p = T.enter y p := by
  let L : T.Level := .full
  rw [T.enter_of_mem x (T.mem_of_clear hp), T.enter_of_mem y (T.mem_of_clear hp)]
  refine T.eq_axis_of_fixed _ (fun z ↦ T.D.sub.incl.injective ?_) x y
  erw [← T.D.eval_incl]
  exact (L.eval_eq_act z p).trans (L.sample_action.act_clear (B.R.neutral_ofN X) hp z)

omit [LevelSourceAPI] in
private theorem apart {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] (f g : Profile G) :
    ∃ z, f ⊓ g.right z = 0 := by
  let t (x : TimeGroup G) := x.1.toAdd
  have ht : Continuous t := continuous_fst.toAdd
  obtain ⟨b,hb⟩ := IsCompact.bddAbove_image f.hasCompactSupport ht.continuousOn
  obtain ⟨a,ha⟩ := IsCompact.bddBelow_image g.hasCompactSupport ht.continuousOn
  let z : TimeGroup G := (.ofAdd (b - a + 1), 1)
  refine ⟨z, Profile.ext fun x ↦ ?_⟩
  rw [Profile.inf_apply, Profile.right_apply, Profile.zero_apply]
  refine le_antisymm ?_ (le_min (f.nonneg_apply _) (g.nonneg_apply _))
  by_contra! h
  obtain ⟨hf,hg⟩ := lt_min_iff.mp h
  have hf' : t x ≤ b := hb ⟨x, subset_tsupport _ hf.ne', rfl⟩
  have hg' : a ≤ t (x * z⁻¹) := ha ⟨_, subset_tsupport _ hg.ne', rfl⟩
  change a ≤ t x + -(b - a + 1) at hg'
  linarith


namespace Atlas

variable {T} (A : T.Atlas) [A.Valid] {w : ℝ}

/-- Exact rank of the intersection, in the arbitrary-profile case. -/
theorem rk_kernel_pair (hne : x ≠ y) (hw : 0 ≤ w) (f g : Profile T.K) :
    rk (A.kernel x hw f ⊓ A.kernel y hw g) =
    A.tape.mult * max (w - (f.mass + g.mass)) 0 := by
  have aux (a : T.Z) (b : Profile T.K) :
      T.axis x (T.D.action.act a (A.unaryKernel hw b)) =
        A.kernel x hw (b.right a) := by
    rw [← T.actAt_axis, ← kernel_axis, actAt_kernel]
  rw [kernel_axis, kernel_axis]
  refine (T.isGLB_axis_pair hne _ _).unique ⟨?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    beta_reduce
    rw [← (T.axis x).rk_app, RawPP.Hom.app_inf, aux, aux, ← kernel_sup, rk_kernel]
    refine mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left ?_ _) le_rfl)
      A.tapeValid.mult_pos.le
    simpa using (f.right (z x)).mass_sup_le_add (g.right (z y))
  · obtain ⟨z,hz⟩ := apart f g
    intro c hc
    refine hc ⟨T.here y z, ?_⟩
    beta_reduce
    rw [← (T.axis x).rk_app, RawPP.Hom.app_inf, aux, aux, ← kernel_sup, rk_kernel,
      T.here_self, T.here_ne hne, Profile.right_one]
    have h := f.mass_sup_add_mass_inf (g.right z)
    rw [hz, Profile.mass_zero, add_zero, Profile.mass_right] at h
    rw [h]

theorem inf_kernel_pair_eq_bot (hne : x ≠ y) (hw : 0 ≤ w)
    {f g : Profile T.K} (h : w ≤ f.mass + g.mass) :
    A.kernel x hw f ⊓ A.kernel y hw g = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [rk_kernel_pair A hne, max_eq_right (sub_nonpos.mpr h), mul_zero]
  simp

end Atlas

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
