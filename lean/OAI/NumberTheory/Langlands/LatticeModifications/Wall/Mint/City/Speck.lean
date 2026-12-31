module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Road.Spot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Ore
public import OAI.NumberTheory.Langlands.AG.GD.Floor.PixelFloor
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.AG.GD.Trim

/-! # Testing on a minimal failing pixel -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

open TopologicalSpace

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City.{u} S σ T} [C.Flourishes] {i j : C.Site}

structure Speck (i : C.Site) (z : i.Q.Pixel) (P : i.Q.desk.Poly) : Prop where
  fails : ¬ Fades i z.set P
  minimal (t) (h : t < z) : Fades i t.set P

namespace Speck

variable {z : i.Q.Pixel} {P : i.Q.desk.Poly}

section
variable [ChartDimAPI R.k]

lemma below (h : ¬ Fades i z.set P) : ∃ t ≤ z, Speck i t P := by
  let := (C.battalion.floor i).chart.noetherian
  have w : WellFounded (α := i.Q.Pixel) (· < ·) :=
    InvImage.wf (fun t => (⟨_,t.closed⟩ : Closeds _)) wellFounded_lt
  induction z using w.induction with
  | h z ih =>
    by_cases a : ∀ t < z, Fades i t.set P
    · exact ⟨_,le_rfl,h,a⟩
    · push Not at a
      obtain ⟨t,e,b⟩ := a
      obtain ⟨s,f,d⟩ := ih t e b
      exact ⟨_,f.trans e.le,d⟩

lemma step (h : Speck i z P) (f : C.Road i j) :
    ∃ t ≤ f.pixel z, Speck j t (f.poly P) :=
  below fun p => h.fails (Flourishes.ore.fades f p)

end

lemma ne (h : Speck i z P) : Nonempty z.space.Pt := by
  by_contra! a
  apply h.fails
  rw [← z.range,Set.range_eq_empty]
  exact .empty

def haze (z : i.Q.Pixel) (P : i.Q.desk.Poly) (s : Set z.space.Pt) :=
  ∃ t : i.Q.Pixel, Fades i t.set P ∧ s = ptMap z.inc ⁻¹' t.set

lemma haze.pull {s} (w : haze z P s) (f : C.Road i j)
    {t} (a : t ≤ f.pixel z) :
    haze t (f.poly P) (ptMap (f.toSpace a) ⁻¹' s) := by
  obtain ⟨e,h,rfl⟩ := w
  refine ⟨f.pixel e,h.move f,?_⟩
  ext
  simp only [Set.mem_preimage,GD.Pixel.set_pull]
  rw [← ptMap_comp]
  rw [GD.Pixel.send_inc,ptMap_comp]

variable [GD.FloorAPI R.k] [ChartedAPI R.k]

lemma thin (h : Speck i z P) {s} (w : haze z P s) : Dense sᶜ := by
  obtain ⟨t,f,rfl⟩ := w
  have b := C.battalion.floor i
  suffices e : b.strip z t = z by
    have r := b.strip_dense z t
    rw [e] at r; exact r
  by_contra c
  have g := h.minimal _ (lt_of_le_of_ne (b.strip_le ..) c)
  apply h.fails
  rw [← b.strip_cover z t]
  exact g.union (f.mono Set.inter_subset_right)

lemma hazy (h : Speck i z P) {s}
    (c : IsClosed s) (d : z.gd.Stable s) (e : s ≠ Set.univ) : haze z P s := by
  have f := C.battalion.floor i
  obtain ⟨I,u,v,rfl⟩ := (f.pixel z).trim c d
  obtain ⟨J,g,_,a,rfl⟩ := f.lift z I u v
  rw [QIdeal.vanishing_pull] at e ⊢
  refine ⟨⟨_,J.isClosed_vanishing,g.stable⟩,h.minimal _ (lt_of_le_not_ge a ?_),rfl⟩
  exact fun b => e (Set.eq_univ_of_forall fun p => b (z.mem p))

end Speck
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
