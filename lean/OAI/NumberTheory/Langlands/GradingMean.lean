module

public import OAI.Logic.Langlands.PathInternal
public import OAI.NumberTheory.Langlands.CutSeq
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.End
import OAI.NumberTheory.Langlands.GradingCutMap
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Ring.Real

/-!
Linear mean on paths selecting one entry per row of a batch.
On internal real-valued functions this is positive and computed as the
limit of the weighted means in each row.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Logic.Langlands
open Filter

variable {I : Type*} {U : UFrame I} {M : I → Type*}

/-- Internal real-valued function on paths. -/
def UFrame.RealInternal (U : UFrame I) (f : (∀ i, M i) → ℝ) : Prop :=
  PathInternal (fun x a => Tendsto x U.f (nhds a)) f

namespace UFrame.RealInternal

variable {f g : (∀ i, M i) → ℝ}

theorem const (c : ℝ) : U.RealInternal (fun _ : ∀ i, M i => c) :=
  ⟨fun _ _ => c, fun _ => tendsto_const_nhds⟩

theorem add (hf : U.RealInternal f) (hg : U.RealInternal g) :
    U.RealInternal (fun s => f s + g s) :=
  hf.elim fun x hx => hg.elim fun y hy =>
    ⟨fun i j => x i j + y i j, fun s => (hx s).add (hy s)⟩

theorem sub (hf : U.RealInternal f) (hg : U.RealInternal g) :
    U.RealInternal (fun s => f s - g s) :=
  hf.elim fun x hx => hg.elim fun y hy =>
    ⟨fun i j => x i j - y i j, fun s => (hx s).sub (hy s)⟩


theorem mul (hf : U.RealInternal f) (hg : U.RealInternal g) :
    U.RealInternal (fun s => f s * g s) :=
  hf.elim fun x hx => hg.elim fun y hy =>
    ⟨fun i j => x i j * y i j, fun s => (hx s).mul (hy s)⟩

theorem pow (hf : U.RealInternal f) (n : ℕ) :
    U.RealInternal (fun s => f s ^ n) :=
  hf.elim fun x hx => ⟨fun i j => x i j ^ n, fun s => (hx s).pow _⟩

end UFrame.RealInternal

theorem Shares.avg_mul (S : Shares) (c : ℝ) (f : S → ℝ) :
    S.avg (fun j => c * f j) = c * S.avg f := by
  rw [avg, avg, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

namespace Batch

variable (B : Batch U) {f g : B.Path → ℝ}

private theorem exists_lim {x : ∀ i, B.shares i → ℝ}
    (hx : ∀ s : B.Path, Tendsto (fun i => x i (s i)) U.f (nhds (f s))) :
    ∃ a, (∃ lo, f lo ≤ a) ∧ Tendsto (fun i => (B.shares i).avg (x i)) U.f (nhds a) := by
  choose lo _ hlo using fun i => Finset.exists_min_image Finset.univ (x i) Finset.univ_nonempty
  choose hi _ hhi using fun i => Finset.exists_max_image Finset.univ (x i) Finset.univ_nonempty
  let A i := (B.shares i).avg (x i)
  let c (s : B.Path) i := (B.shares i).avg (fun _ => x i (s i))
  have ht (s) : Tendsto (c s) U.f (nhds (f s)) := by
    simpa only [c, Shares.avg_const, one_mul] using B.tendsto_total.mul (hx s)
  have hl (i) : c lo i ≤ A i := Shares.avg_mono _ (fun j => hlo i j (Finset.mem_univ _))
  have hu (i) : A i ≤ c hi i := Shares.avg_mono _ (fun j => hhi i j (Finset.mem_univ _))
  have hc : Set.Icc (f lo - 1) (f hi + 1) ∈ U.ultra.map A := by
    change ∀ᶠ i in U.f, A i ∈ _
    filter_upwards [(ht lo).eventually (le_mem_nhds (sub_one_lt _)),
      (ht hi).eventually (ge_mem_nhds (lt_add_one _))] with i h h'
    exact ⟨h.trans (hl i), (hu i).trans h'⟩
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (U.ultra.map A) (le_principal_iff.mpr hc)
  have hm : Tendsto A U.f (nhds a) := ha
  exact ⟨a, ⟨lo, le_of_tendsto_of_tendsto' (ht lo) hm hl⟩, hm⟩


def IsMean (L : (B.Path → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ {f : B.Path → ℝ} {x : ∀ i, B.shares i → ℝ},
    (∀ s : B.Path, Tendsto (fun i => x i (s i)) U.f (nhds (f s))) →
    Tendsto (fun i => (B.shares i).avg (x i)) U.f (nhds (L f))

theorem exists_mean : ∃ L, B.IsMean L := by
  let V : Submodule ℝ (B.Path → ℝ) :=
    { carrier := { f | U.RealInternal f }
      add_mem' := UFrame.RealInternal.add
      zero_mem' := UFrame.RealInternal.const 0
      smul_mem' := fun c _ hf => (UFrame.RealInternal.const c).mul hf }
  have hex (f : V) : ∃ a, ∀ x : ∀ i, B.shares i → ℝ,
      (∀ s, Tendsto (fun i => x i (s i)) U.f (nhds (f.val s))) →
      Tendsto (fun i => (B.shares i).avg (x i)) U.f (nhds a) := by
    obtain ⟨y, hy⟩ := f.property
    obtain ⟨a, _, ha⟩ := B.exists_lim hy
    refine ⟨a, fun x hx => ?_⟩
    have ht := B.tendsto_avg (c := 0) (fun i j => x i j - y i j) (fun s => by
      simpa only [sub_self] using (hx s).sub (hy s))
    simpa only [Shares.avg_sub, sub_add_cancel, zero_add] using ht.add ha
  choose l hl using hex
  let l' : V →ₗ[ℝ] ℝ :=
    { toFun := l
      map_add' := by
        intro f g
        obtain ⟨x, hx⟩ := f.property
        obtain ⟨y, hy⟩ := g.property
        apply tendsto_nhds_unique _ ((hl f x hx).add (hl g y hy))
        simpa only [Shares.avg_add] using hl (f + g) (fun i j => x i j + y i j)
          (fun s => (hx s).add (hy s))
      map_smul' := by
        intro c f
        obtain ⟨x, hx⟩ := f.property
        apply tendsto_nhds_unique _ ((hl f x hx).const_mul c)
        simpa only [Shares.avg_mul] using hl (c • f) (fun i j => c * x i j)
          (fun s => (hx s).const_mul c) }
  obtain ⟨L, hL⟩ := l'.exists_extend
  refine ⟨L, ?_⟩
  intro f x hx
  let g : V := ⟨f, x, hx⟩
  have he : L f = l g := DFunLike.congr_fun hL g
  rw [he]
  exact hl g x hx

def mean : (B.Path → ℝ) →ₗ[ℝ] ℝ := B.exists_mean.choose

theorem tendsto_mean : B.IsMean B.mean := B.exists_mean.choose_spec

theorem mean_add (f g : B.Path → ℝ) :
    B.mean (fun s => f s + g s) = B.mean f + B.mean g := map_add B.mean f g

theorem mean_sub (f g : B.Path → ℝ) :
    B.mean (fun s => f s - g s) = B.mean f - B.mean g := map_sub B.mean f g

theorem mean_mul (c : ℝ) (f : B.Path → ℝ) :
    B.mean (fun s => c * f s) = c * B.mean f := B.mean.map_smul c f

@[simp] theorem mean_const (c : ℝ) : B.mean (fun _ => c) = c :=
  tendsto_nhds_unique
    (B.tendsto_mean (x := fun _ _ => c) (fun _ => tendsto_const_nhds))
    (B.tendsto_avg _ (fun _ => tendsto_const_nhds))

theorem exists_le_mean (hf : U.RealInternal f) : ∃ s, f s ≤ B.mean f := by
  obtain ⟨_, hx⟩ := hf
  obtain ⟨a, h, ha⟩ := B.exists_lim hx
  rwa [tendsto_nhds_unique (B.tendsto_mean hx) ha]

theorem le_mean (hf : U.RealInternal f) {c : ℝ} (h : ∀ s, c ≤ f s) : c ≤ B.mean f := by
  obtain ⟨s, hs⟩ := B.exists_le_mean hf
  exact (h s).trans hs

theorem mean_mono (hf : U.RealInternal f) (hg : U.RealInternal g)
    (h : ∀ s, f s ≤ g s) : B.mean f ≤ B.mean g := by
  rw [← sub_nonneg, ← mean_sub]
  exact B.le_mean (hg.sub hf) (fun s => sub_nonneg.mpr (h s))

theorem mean_le (hf : U.RealInternal f) {c : ℝ} (h : ∀ s, f s ≤ c) : B.mean f ≤ c := by
  rw [← B.mean_const c]
  exact B.mean_mono hf (.const c) h

end OAI.NumberTheory.Langlands.Batch
