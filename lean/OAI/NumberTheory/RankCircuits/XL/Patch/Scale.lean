module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Plot
public import OAI.NumberTheory.RankCircuits.XL.Patch.WashFree
public import OAI.NumberTheory.RankCircuits.XL.Patch.WashMerge

/-!
Combining the tones and presenting the plot ring.
-/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {a : Anchor p} {S : Finset Primes}

variable {b : Gauges a S}
open Wash

def quota (a : Anchor p) (S : Finset Primes) (e : ℕ) :=
  e + (∑ q : S, (a.bar.here q.val).h0) + 1

namespace Bed
variable (d : Bed b) (e : ℕ)

def chart (q : S) : Chart (b q) (d q).chamber := (d q).chartable.some

def Index : Option S → Type
  | none => Fin e
  | some q => (d.chart q).Index

def Labels : Option S → Type
  | none => Fin e
  | some q => (d.chart q).Labels

instance (i : Option S) : Finite (d.Index e i) := by cases i <;> unfold Index <;> infer_instance
instance (i : Option S) : Finite (d.Labels e i) := by cases i <;> unfold Labels <;> infer_instance

def block : ∀ i, Tone (d.Index e i) (d.Labels e i)
  | none => Tone.free (Fin e)
  | some q => (d.chart q).tone

def tone := merge (d.block e)

theorem dim (hp : p ∈ S) :
    Nat.card (Sigma (d.Labels e)) = quota a S e + 2 := by
  have h (q : S) : q.val = p ↔ q = ⟨p, hp⟩ := ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
  simp [Nat.card_sigma, Fintype.sum_option, Labels, Chart.dim, h,
    Finset.sum_add_distrib, quota, add_assoc]

def cost (B N : ℕ) := (d.tone e).cost B N

theorem clear (hp : p ∈ S) : ∀ i, i ≠ some (⟨p, hp⟩ : S) → (d.block e i).Clear
  | none, _ => Tone.clear_free (Fin e)
  | some q, h => (d.chart q).clear (fun he => h (congrArg _ (Subtype.ext he)))

end Bed

namespace Plot
variable {e : ℕ} (P : Plot b e) (d : Bed b)

def Fits : Prop := ∀ i : P.sites, d.Fits i.val

def baseline (j : Fin e) (_ : P.sites) := ink p (resTr a (P.gs j))

def coord : Sigma (d.Index e) → (P.sites → QL p)
  | ⟨none, j⟩ => P.extra j - P.baseline j
  | ⟨some q, j⟩ => (d.chart q).coord j ∘ P.here q

namespace Fits
variable {P d} (fit : P.Fits d)
include fit

theorem here (q : S) : ∀ i, P.here q i ∈ (d q).chamber := fun i => fit i q

theorem gen {D : Subalgebra ℤ_[p] (P.sites → QL p)} :
    P.ring ≤ D ↔ ∀ j, P.coord d j ∈ D := by
  have hbase (j) : P.baseline j ∈ D := sample_ink _ _
  constructor
  · rintro h (⟨_|q, j⟩)
    · exact D.sub_mem (h (P.extra_mem j)) (hbase j)
    · exact ((d.chart q).generation (fit.here q)).mp
        (fun g a b => h (P.slice_mem q g a b)) j
  · intro h
    refine P.ring_le (fun q => ((d.chart q).generation (fit.here q)).mpr
      (fun j => h ⟨some q, j⟩)) ?_
    intro j
    rw [← sub_add_cancel (P.extra j) (P.baseline j)]
    exact D.add_mem (h ⟨none, j⟩) (hbase j)

def c (j : Sigma (d.Index e)) : P.ring := ⟨P.coord d j, fit.gen.mp le_rfl j⟩

theorem adjoin :
    Algebra.adjoin ℤ_[p] (Set.range fit.c) = ⊤ := by
  let D := Algebra.adjoin ℤ_[p] (Set.range fit.c)
  have h : P.ring ≤ D.map P.ring.val :=
    fit.gen.mpr (fun j => ⟨fit.c j, Algebra.subset_adjoin (Set.mem_range_self _), rfl⟩)
  refine top_unique ?_
  intro x _
  obtain ⟨y, hy, he⟩ := h x.property
  rwa [← show y = x from Subtype.ext he]

theorem small (j) : ‖P.eval (fit.c j)‖ < 1 := by
  rw [← ink_norm, ink_eval]
  rcases j with ⟨_|q, j⟩
  · exact (P.y.red (P.gs j)).close (ink_reduces_iff.mpr (resTr_val _ _))
  · exact (d.chart q).small (fit.here q _) _

theorem ties (hp : p ∈ S) : Ties p (d.tone e) fit.c := by
  refine Ties.pull P.ring.val Subtype.val_injective ?_
  refine merge.ties (d.block e) (P.coord d) _ (d.clear e hp) ?_
  rintro (_|q)
  · exact ties_free p _
  · exact (d.chart q).ties (fit.here q)

end Fits

variable {H : Type} [AddCommGroup H] [Module ℤ_[p] H]

/-- A vector witnessing the root of the plot. -/
structure Witness (tr : GQ → End ℤ_[p] H) (x : H) : Prop where
  proj : P.Exact
  run (a f) : pages P.s f = P.proj a → play tr f x = P.eval a • x

variable {tr : GQ → End ℤ_[p] H} {X : Submodule ℤ_[p] H}
variable {P d}

/-- Application of the wash entropy argument at the predicted dimension. -/
theorem witness {B N t} (hp : p ∈ S) (fit : P.Fits d) (he : P.Exact)
    (g : Garden tr P.s X B (d.cost e B N) (quota a S e + 2) t) :
    ∃ x ∈ X, p.val ^ N • x ≠ 0 ∧ P.Witness tr x := by
  rw [← d.dim e hp] at g
  obtain ⟨x, hx, hN, h⟩ := Garden.specialize P.proj P.eval he
    (fun x Z => P.red x (P.packet Z))
    (d.tone e) fit.c fit.adjoin fit.small (fit.ties hp) g
  exact ⟨x, hx, hN, he, h⟩

end Plot
end
end OAI.NumberTheory.RankCircuits.XL.Patch
