module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Lock
import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Topology.Sequences

/-!
# Extracting an invariant cut from shifted cut trajectories

Closure in trajectory space is still isometric under shifts. Apply `Lock.capture`
to cut out a shift-invariant trajectory capturing many others.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose

open Delta

variable {L : Type*} [CompleteLattice L] [MetricSpace L]

structure Rail (S : Set (ℝ → L)) : Prop where
  bot : (fun _ => ⊥) ∈ S
  inf {x y} : x ∈ S → y ∈ S → (fun t => x t ⊓ y t) ∈ S
  sup {x y} : x ∈ S → y ∈ S → (fun t => x t ⊔ y t) ∈ S
  translate {x} : x ∈ S → ∀ r, (fun t => x (r+t)) ∈ S
  iso {x y} : x ∈ S → y ∈ S → ∀ t, dist (x t) (y t) = dist (x 0) (y 0)

namespace Rail

variable {S : Set (ℝ → L)} (h : Rail S)
include h

open scoped RankMetric

private theorem closed [CompleteSpace L] (hc : IsClosed S) :
    IsClosed {a | ∃ x ∈ S, x 0 = a} := by
  apply IsSeqClosed.isClosed
  intro a c ha lim
  choose x hx h0 using ha
  have ca (t) : CauchySeq (fun n => x n t) := by
    rw [Metric.cauchySeq_iff]
    simpa only [h.iso (hx _) (hx _) t, h0] using (Metric.cauchySeq_iff.mp lim.cauchySeq)
  choose y hy using fun t => cauchySeq_tendsto_of_complete (ca t)
  refine ⟨y, hc.mem_of_tendsto (tendsto_pi_nhds.mpr hy) (Eventually.of_forall hx), ?_⟩
  exact tendsto_nhds_unique (hy 0) (lim.congr fun n => (h0 n).symm)

variable [Ranked L] [RankMetric L]

private theorem rail_closure : Rail (closure S) where
  bot := subset_closure h.bot
  inf hx hy := map_mem_closure₂ (f := fun x y : ℝ → L => fun t => x t ⊓ y t)
    (by unfold Function.uncurry; fun_prop) hx hy (fun _ hx _ => h.inf hx)
  sup hx hy := map_mem_closure₂ (f := fun x y : ℝ → L => fun t => x t ⊔ y t)
    (by unfold Function.uncurry; fun_prop) hx hy (fun _ hx _ => h.sup hx)
  translate hx r :=
    MapsTo.closure (f := fun x : ℝ → L => fun t => x (r+t))
      (fun _ hx => h.translate hx r) (by fun_prop) hx
  iso {x y} hx hy t := by
    have c : IsClosed {p : (ℝ → L) × (ℝ → L) |
        dist (p.1 t) (p.2 t) = dist (p.1 0) (p.2 0)} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have m : (x,y) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
    exact closure_minimal (fun _ p => h.iso p.1 p.2 t) c m

private theorem exists_step [CutOK L] (hc : IsClosed S) :
    ∃ s : L → L, Lock {a | ∃ x ∈ S, x 0 = a} s ∧
      ∀ x ∈ S, ∀ n : ℕ, s^[n] (x 0) = x (-n) := by
  have sh (a : L) : ∃ b, ∀ x ∈ S, x 0 = a → b = x (-1) := by
    by_cases p : ∃ x ∈ S, x 0 = a
    · obtain ⟨x,hx,rfl⟩ := p
      refine ⟨x (-1), fun y hy e => dist_eq_zero.mp ?_⟩
      rw [h.iso hx hy,e,dist_self]
    · exact ⟨⊥, fun x hx e => (p ⟨x,hx,e⟩).elim⟩
  choose s hs using sh
  have step {x} (hx : x ∈ S) := hs _ x hx rfl
  refine ⟨s, ?_, ?_⟩
  · exact {
      bottom := ⟨_,h.bot,rfl⟩
      inf := by rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩; exact ⟨_,h.inf hx hy,rfl⟩
      sup := by rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩; exact ⟨_,h.sup hx hy,rfl⟩
      closed := h.closed hc
      shifts := by
        rintro _ ⟨x,hx,rfl⟩
        rw [step hx]
        exact ⟨_,h.translate hx (-1), by simp⟩
      shift_rk := by
        rintro _ ⟨x,hx,rfl⟩
        rw [step hx]
        simpa only [dist_eq_rdist, rdist_of_le bot_le, rk_bot, sub_zero]
          using h.iso h.bot hx (-1)
      shift_inf := by
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        rw [step hx, step hy]
        exact step (h.inf hx hy)
      shift_sup := by
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        rw [step hx, step hy]
        exact step (h.sup hx hy)
      }
  · intro x hx n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simpa only [add_zero, Nat.cast_succ, neg_add] using step (h.translate hx (-n))

theorem capture [CutOK L] {f : L → ℝ} (hf : Gain f) {e : ℝ}
    (cap : ∀ a, f a ≤ e * rk a) (t : ℝ) :
    ∃ a, (∀ δ > (0 : ℝ), ∃ x ∈ S, ∀ n : ℕ, dist (x (-n)) a < δ) ∧
      t * rk a ≤ f a ∧ ∀ x ∈ S, ∀ ε,
        (∀ n : ℕ, e * rk (x 0) - ε ≤ f (x (-n))) →
        (e-t) * gap (x 0) a ≤ ε := by
  have R := h.rail_closure
  obtain ⟨s,lock,iter⟩ := R.exists_step isClosed_closure
  obtain ⟨_,⟨y,hy,rfl⟩,fixed,ha,capt⟩ := lock.capture hf cap t
  refine ⟨y 0, ?_, ha, ?_⟩
  · intro δ hd
    have ev : Continuous (fun x : ℝ → L => x 0) := continuous_apply _
    obtain ⟨x,hdx,hx⟩ := mem_closure_iff_nhds.mp hy _ (ev.continuousAt (Metric.ball_mem_nhds (y 0) hd))
    refine ⟨x,hx,fun n => ?_⟩
    rw [← Function.iterate_fixed fixed n, iter y hy,
      R.iso (subset_closure hx) hy]
    exact hdx
  · intro x hx ε hε
    exact capt _ ⟨x,subset_closure hx,rfl⟩ ε fun n =>
      (iter x (subset_closure hx) n).symm ▸ hε n

end Rail
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose
