module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb.ClimbSlice
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.FareUtil

/-!
# Passing the probe coefficient bound through deferral

After deferring (taking a Book on the face), both fares and
polynomial coefficients are recovered by limits on representatives.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb

open Langlands
open Lab Podium Polynomial _root_.Filter Topology

def Univar : Prop :=
  ∀ {I : Type} {l : Filter I} [l.NeBot]
    {p : I → Polynomial ℂ} {q : Polynomial ℂ} (D : ℕ),
    (∀ i, (p i).natDegree ≤ D) →
    (∀ t : ℝ, Tendsto (fun i => (p i).eval (t:ℂ)) l (𝓝 (q.eval (t:ℂ)))) →
    ∀ k, Tendsto (fun i => (p i).coeff k) l (𝓝 (q.coeff k))

variable {ι : Type} {L : Lab ι}
  {W : Venue L} {p : Route Bool ι}
  {d D : ℕ} {A : ℝ} {V : Venue (orthant Bool)} {z : ℂ}

theorem Cheap.transfer (cheap : Cheap W p d A)
    (b : W.P.Bench D) (safe : p.Safe (orthant Bool) L) (v : V.P.Bench D)
    {I : Type} (l : Filter I) [l.NeBot]
    (rep : ∀ X : V.C.Obj, ∃ x : I → W.C.Obj, ∀ a ∈ (orthant Bool).tube,
      Tendsto (fun i => W.P.fare (p a) (x i)) l (𝓝 ((V.P.price a).fare X)))
    (univar : Univar) (hd : 0 < d) (le : d ≤ D) (hA : 0 ≤ A) (hz : 0 < z.im) :
    ∃ F, Price.Drop (fun w => V.P.price (pos z w)) F D d z.im A := by
  obtain ⟨F,poly,init⟩ := slice v hz
  refine ⟨F,hd,le,hz,hA,poly,init,?_⟩
  intro w hw h X₀ k hk
  obtain ⟨x,rx⟩ := rep X₀
  rw [← Price.fare_m]
  refine le_of_tendsto_of_tendsto
    (univar D (fun i => degree_probe (p := p) b z w (x i)) ?_ k).norm
    ((rx _ (pos_tube hz hw)).fare_m.const_mul _)
    (.of_forall fun i => cheap z w hz hw h _ k hk)
  intro t
  have ht : 0 < (w+w.im*t).im := by simpa
  rw [eval_comp, eval_add, eval_mul, eval_X, eval_C, eval_C,
    poly.eval ht, ← Price.fare_Z]
  simpa only [probe_eval b safe hz hw] using (rx _ (pos_tube hz ht)).fare_Z

theorem Cheap.defer [Finite ι] [BookLaw] (cheap : Cheap W p d A)
    (b : W.P.Bench D) (safe : p.Safe (orthant Bool) L)
    (univar : Univar) (hd : 0 < d) (le : d ≤ D) (hA : 0 ≤ A) (hz : 0 < z.im) :
    ∃ F, Price.Drop (fun w => (W.defer (orthant Bool) p).P.price (pos z w)) F D d z.im A := by
  have s := (Venue.stock_deferCat b safe).inPrint
  refine cheap.transfer b safe s.bench UFrame.omega.f ?_ univar hd le hA hz
  intro X
  obtain ⟨x,⟨e⟩⟩ := s.valid.exists_rep X
  refine ⟨x.1,fun a ha => ?_⟩
  rw [← Price.fare_iso _ e, ← s.bench.fare_eq ha]
  exact (s.fare ((orthant Bool).tube_subset_ctube ha) x).congr fun _ => one_smul ℝ _

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Climb
