module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift
import OAI.NumberTheory.Langlands.AFBasic

/-! Sending graphs. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle Filter Topology
open scoped Ac

set_option autoImplicit false

variable {I : Type} {U : UFrame I}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D]
variable {h : Hub U C D}
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]


omit [Tensor D] in
private lemma rk_graph {B : D} (g : Mor B B) : rk g.graph = len D B := by
  rw [←bip.range_graph]
  exact (len D).rk_monic (bip.monic_graph g)

omit [Tensor D] in
private lemma portion {A B : D} {ρ : Type} [Fintype ρ] [LinearOrder ρ]
    {G : Grading A B ρ} {f g} (a : G.Maps G f g) (k) :
    rk (((G.prod G).cut k).push f.graph) = rk (G.split.block k) := by
  have le (k) : rk (G.split.block k) ≤ rk (((G.prod G).cut k).push f.graph) := by
    rw [←G.range,Sb.rk_eq,←(len D).sb_push_monic (bip.monic_graph g)]
    refine (len D).sb_mono ?_
    rintro _ ⟨y,⟨x,h⟩,rfl⟩
    exact ⟨bip.pair x (f x),by simp,by simpa using And.intro h (a k h)⟩
  by_contra e
  have lt := Finset.sum_lt_sum (s:=Finset.univ) (fun k _ => le k)
    ⟨k,Finset.mem_univ k,(le k).lt_of_ne (Ne.symm e)⟩
  simp only [Sb.rk_eq,Grading.len_sum,← Split.len_eq,G.len_eq] at lt
  exact lt.ne (rk_graph f).symm


namespace Skylift

abbrev two := Col.plus .one .one

variable {X : I → C} {A : D} {s : Skylift h κ X A} {f : ∀ i, Mor (X i) (X i)} {g : Mor A A}

lemma Goes.graph_rank (a : s.Goes s f g) (i k) :
    rk ((((s.col two).gr i).cut k).push (f i).graph) = rk ((s.gr i).split.block k) := by
  obtain ⟨_,a,_⟩ := a
  exact portion (a i) k

lemma Goes.graph (a : s.Goes s f g) :
    (s.col two).land (fun i => (f i).graph) = g.graph := by
  have w : s.Goes (s.col two) (fun i => bip.lift (aid _) (f i)) (bip.lift (aid _) g) := by
    refine s.goes_col _ _ ?_
    rintro (_|_)
    · simpa [two,Col.pack,Pack.plus,Pack.one] using s.goes_aid
    · simp [two,Col.pack,Pack.plus,Pack.one] ; exact a.seq s.goes_aid
  have le := w.sends (u:=fun _ => ⊤) (v:=fun i => (f i).graph) (by
    intro i x _
    rw [←bip.range_graph]
    exact ⟨x,rfl⟩)
  rw [land_top] at le
  have lower : g.graph ≤ (s.col two).land (fun i => (f i).graph) := by
    rw [←bip.range_graph]
    rintro _ ⟨x,rfl⟩; exact le trivial
  have upper : rk ((s.col two).land (fun i => (f i).graph)) = rk g.graph := by
    rw [rk_graph]
    exact tendsto_nhds_unique ((s.col two).cost _)
      (s.cost_top.congr (fun _ => (rk_graph _).symm))
  exact (eq_of_le_of_rk_ge lower upper.le).symm
end Skylift

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
