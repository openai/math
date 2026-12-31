module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Edition

/-! # Finite marking sums -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Moray Wall AG AG.Space _root_.MeasureTheory
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {Q : (g.shape g.base).Center}
  [ChowBM (l.roster Unit).k] [Biv (Space (l.roster Unit).k)]
  [Good (pt (l.roster Unit).k)] [AG.Orientation (l.roster Unit).k]
  [MarkActionLaws (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [ChainOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [TileOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [MarkProper (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]


structure Item (g : Rise l Unit) (C : Canvas (l.setting Unit)) where
  depth : ℕ
  x : (g.shape g.base).Scroll () depth
  homogeneous : ∃ n : ℤ, x.HasDegree n
  u : C.space
  e : Powers g
  inside : e ≤ (plan g).dim

variable (C : Canvas (l.setting Unit))
  (t : Locker.Request Q) (v : t.Valid) (stock : Nonempty t.Package)
  {ι : Type} [Fintype ι] (b : ι → Item g C)

/-- State of a finite marked family. -/
def joint : State g C := fun e =>
  ∑ i, if e = (b i).e then MarkCH.inject C.rep (b i).x (b i).u else 0

lemma joint_voice : voice t C (joint C b) =
    ∑ i, tone t C (b i).e (MarkCH.inject C.rep (b i).x (b i).u) := by
  unfold voice joint tone
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem (b i).e (Finset.mem_Iic.mpr (b i).inside), ite_eq_left rfl]
  intro e _ h
  rw [ite_eq_right h,map_zero,map_zero]


variable
  [JetOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [MarkerOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  (ed : Edition g)
include v stock ed

/-- On finite marked states: the plaque integrand is the sum of the
J-Haar incidences of the specified center. Every coefficient uses
the integral of the class on any leaf of the specified peg; `leaf`
and Silk ensure these include leaves with chosen base marking. Recall
also `Edition.fixed` for reading at plaque frames. -/
lemma journal :
    ∃ r : ι → (l.roster Unit).J → ℂ,
      (∀ i, Stamp (subject t) (b i).x (b i).e (r i)) ∧
      ∀ d,
        (voice t C (joint C b)).val d =
          ∑ i, ∫ j, (C.rep j (b i).u).val d * r i j ∂(l.roster Unit).toGround.Haar := by
  choose r h w using fun i => ed.reading t v stock (b i).homogeneous.choose_spec (b i).inside
  refine ⟨r,h,?_⟩
  rw [joint_voice]
  intro d
  let f := (Plaques.evalCLM d).toLinearMap.comp (Canvas.full (l.setting Unit)).space.subtype
  change f (∑ i, _) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (w i C _ d).2

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

