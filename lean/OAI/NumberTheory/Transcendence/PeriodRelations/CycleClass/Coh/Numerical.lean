module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Numerical
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Components

/-!
# Homological versus numerical
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open SFT

variable {k E : Type} [Field k] [Field E]
variable {X Y Z : SchFT k} {d : ℕ}
variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace}

lemma extract_alg {cl : H.Cl} {x : H.Total X} (h : x ∈ H.alg cl X) (i : ℤ) :
    H.incl X _ (H.proj X i x) ∈ H.alg cl X := by
  by_cases e : ∃ r : ℕ, i = 2*r
  · obtain ⟨r,rfl⟩ := e
    exact incl_mem_alg (proj_mem_classes h r)
  · rw [supported_of_mem_alg h i e, map_zero]; exact AddSubgroup.zero_mem _

variable (s : H.Strong c t)
include s

lemma Radical.extract_pure (hx : SP X) (hd : SmoothOfRelativeDimension d X.π)
    {x} (h : H.Radical c t x) (i : ℤ) :
    H.Radical c t (H.incl X _ (H.proj X i x)) := by
  intro y hy
  have e : i+(2*d-i)=2*d := by omega
  rw [s.trace_incl_mul hx hd e, ← s.trace_mul_incl hx hd e]
  exact h _ (extract_alg hy _)

lemma radical_partition (hx : SP X)
    {ι : Type} [Fintype ι] {U : ι → SchFT k} (f : ∀ i, U i ⟶ X)
    (hf : Partition (fun i => (f i).hom)) (x : H.Total X) :
    H.Radical c t x ↔ ∀ i, H.Radical c t (H.pullTotal (f i) x) := by
  refine ⟨fun h i => h.pull s (hx.piece f hf i) hx _, fun h y hy => ?_⟩
  rw [s.trace_partition hx f hf]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [s.pullTotal_mul (hx.piece f hf i) hx]
  exact h i _ (s.alg_pull (hx.piece f hf i) hx _ hy)

lemma Radical.extract (hx : SP X) {x : H.Total X} (h : H.Radical c t x) (i : ℤ) :
    H.Radical c t (H.incl X _ (H.proj X i x)) := by
  let p := hx.parts
  rw [radical_partition s hx p.f p.part] at h ⊢
  intro j
  rw [pullTotal_incl, ← proj_pullTotal]
  exact (h j).extract_pure s (p.pc j).sp (p.pc j).dim _

variable [CharZero E]

open RationalCycle

lemma Strong.hom_num (g : H.Numbers c t) :
    (∀ X, SP X → ConnectedSpace X.X → ∀ r (z : X.Cycles r),
      NumericallyTrivial (ofCycles X r z) ↔ H.cycle c X r z = 0) ↔
    (∀ X, SP X → ∀ x ∈ H.alg (H.cycle c) X, H.Radical c t x → x = 0) := by
  constructor
  swap
  · intro h X hx _ r z
    rw [g.iff hx, qcl_ofCycles, ← incl_cycle, ← (H.incl_injective X _).eq_iff,
      map_zero]
    exact ⟨h X hx _ (incl_mem_alg (H.cl_mem_classes _ _ _ _)),
      fun e => e.symm ▸ (H.radical c t X).zero_mem⟩
  intro h X hx x alg rad
  apply Total.ext; intro i; rw [map_zero]
  by_cases e : ∃ r : ℕ, i=2*r
  swap; · exact supported_of_mem_alg alg i e
  obtain ⟨r,rfl⟩ := e
  let p := hx.parts
  refine (s.partition hx (fun j => (p.pc j).sp) p.f p.part _).1 (funext fun j => ?_)
  dsimp only
  rw [map_zero, ← proj_pullTotal]
  have hu := (p.pc j).sp
  obtain ⟨n,hn,z,hz⟩ := proj_mem_classes (s.alg_pull hu hx (p.f j) alg) r
  have e := h _ hu (p.pc j).conn _ z
  rw [g.iff hu, qcl_ofCycles, ← incl_cycle, hz, ← Nat.cast_smul_eq_nsmul E,
      map_smul] at e
  exact (smul_eq_zero_iff_right (show (n : E) ≠ 0 by exact_mod_cast hn.ne')).mp
    (e.mp ((H.radical _ _ _).smul_mem _ ((rad.pull s hu hx _).extract s hu _)))

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
