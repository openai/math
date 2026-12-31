module

public import OAI.NumberTheory.Langlands.ULPlan.TotalSub
public import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Length convergence using total representatives on admissible inputs
-/

public section
namespace OAI.NumberTheory.Langlands.ULPlan.Transfers

open Filter
open scoped Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable {P : ULPlan U C} [Serre.Available.{max u v}]

section
variable {G : Type*} [AddCommMonoid G] [PartialOrder G] [TopologicalSpace G]
variable {k : ∀ i, Length (C i) G} {L : Length P.cat G} (h : P.Transfers k L)
include h
variable (X Y : ∀ i, C i)

theorem totalObj (hx : P.ok X) :
    Tendsto (fun i => k i (X i)) U.f (𝓝 (L (P.totalObj X))) := by
  rw [P.totalObj_eq X hx]
  exact h (P.obj X hx)

theorem totalSub (hx : P.ok X) (s : ∀ i, Sb (X i)) :
    Tendsto (fun i => (k i).sb (s i)) U.f (𝓝 (L.sb (P.totalSub X s))) := by
  rw [P.totalSub_eq X hx, L.sb_push_monic (P.totalIso X hx).inv_monic]
  exact h.sb (P.obj X hx) s

theorem totalMap (hx : P.ok X) (hy : P.ok Y) (f : ∀ i, Mor (X i) (Y i)) :
    Tendsto (fun i => (k i).rk (f i)) U.f (𝓝 (L.rk (P.totalMap X Y f))) := by
  rw [← L.rk_seq_monic _ (P.totalIso Y hy).hom_monic, P.totalMap_hom X Y hx hy,
    L.rk_epic_seq (P.totalIso X hx).hom_epic]
  exact h.rk (P.obj X hx) (P.obj Y hy) f

end

theorem totalDist {k : ∀ i, Length (C i) ℝ} {L : Length P.cat ℝ} (h : P.Transfers k L)
    (X) (hx : P.ok X) (s t : ∀ i, Sb (X i)) :
    Tendsto (fun i => (k i).sbDist (s i) (t i)) U.f
      (𝓝 (L.sbDist (P.totalSub X s) (P.totalSub X t))) := by
  unfold Length.sbDist
  rw [← P.totalSub_sup, ← P.totalSub_inf]
  exact (h.totalSub X hx _).sub (h.totalSub X hx _)

end OAI.NumberTheory.Langlands.ULPlan.Transfers
