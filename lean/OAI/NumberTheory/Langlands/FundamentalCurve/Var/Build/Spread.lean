module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Aggregate


/-!
# Spreading an arrangement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] {t : VTape R G}
variable {D : Deck t} {ι κ : Type}

abbrev fringe (a : ι → Layout) := (i : ι) × Fin (a i).count

def tiles (s : ι → Slat D x) (a : ι → Layout) (i : fringe a) : Tile D x :=
  (s i.1).at_ i.2

def bare (a : ι → Layout) (b : ι → Tickets) (i : fringe a) : Band := b i.1 i.2

def Layout.out (a : Layout) (D : Deck t) (b : Tickets) : ℝ :=
  a.bonus * ∏ j : Fin a.count, D.pay a.w (b j)

lemma Layout.out_all (a : Layout) (D : Deck t) :
    a.out D a.all = a.bonus * (D.pay a.w a.full) ^ a.count := by simp [out, all]

namespace Fits
open Finset

variable [Fintype ι] {s : ι → Slat D x} {a : ι → Layout} (h : Fits s a)
include h

lemma separate : Separate (tiles s a) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ ne
  apply h.sep j.isLt l.isLt
  obtain ⟨j,_⟩ := j
  obtain ⟨l,_⟩ := l
  rintro ⟨⟩
  exact ne rfl

lemma widths : widths (tiles s a) = fun i ↦ (a i.1).w := funext fun _ ↦ h.width ..

lemma extra : extra (tiles s a) univ = ∏ i, (a i).bonus := by
  rw [Build.extra, div_eq_iff (widths_pos ..).ne', h.space, Fintype.prod_sigma, ← prod_mul_distrib]
  simp [tiles, h.width, Layout.cost]

lemma tickets (b : ι → Tickets) :
    bill s b = loss (tiles s a) univ (bare a b) := by
  apply eq_of_forall_ge_iff
  intro X
  simp [bill_le, h.count, loss, tiles, bare, fringe, Sigma.forall, Fin.forall_iff]

lemma codim_bill (b : ι → Tickets) :
    codim (bill s b) = ∏ i, (a i).out D (b i) := by
  rw [h.tickets, h.separate.codim_loss, h.extra, Fintype.prod_sigma, ← prod_mul_distrib]
  simp [tiles, bare, h.width, Layout.out]

open VTape

variable [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] [Ready t] {I : Type} {d : I → Deck t}

omit h in
lemma graph (P : ι → ι → I → LProfile G) (i : I)
    {u : ι → Slat (d i) x} (g : Fits u a) :
    (Rule.graph P).run i u = t.sec univ (seats (tiles u a)) (fun j k ↦ P j.1 k.1 i) := by
  apply eq_of_forall_le_iff
  intro X
  simp [Rule.graph, Finset.le_inf_iff, Rule.le_run_cable, le_sec, g.count, fringe, Sigma.forall]
  exact ⟨fun h j l k b ↦ h _ _ l l.isLt b b.isLt,
    fun h j k l hl b hb ↦ h j ⟨_,hl⟩ k ⟨_,hb⟩⟩

end Fits
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
