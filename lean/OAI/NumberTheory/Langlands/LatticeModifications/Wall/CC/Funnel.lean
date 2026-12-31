module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.AG.Specializes
import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic
import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-!
# Near a top root
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG Space

variable {X Y : Space R.k}

lemma isoUnion [Zariski X] [ZariskiSep Y] {f : X ⟶ Y} {s t}
    (hs : IsOpen s) (ht : IsOpen t) (a : IsoAbove f s) (b : IsoAbove f t) :
    IsoAbove f (s ∪ t) := by
  intro A y hy
  let w : Subsp (Spec A) :=
    { mem := fun φ => (Y.onSet s).mem (Y.map φ y) ∨ (Y.onSet t).mem (Y.map φ y)
      map := fun ψ φ h => by
        change (Y.onSet s).mem (Y.map (φ ≫ ψ) y) ∨ (Y.onSet t).mem (Y.map (φ ≫ ψ) y)
        erw [Y.map_comp]
        exact h.imp ((Y.onSet s).map ψ) ((Y.onSet t).map ψ) }
  have cover : ZLocal A w.mem := by
    intro p
    rcases hy p with h|h
    · exact ((pt_isOpen_iff_near _).mp hs y p h).mono fun _ v => Or.inl v
    · exact ((pt_isOpen_iff_near _).mp ht y p h).mono fun _ v => Or.inr v
  have ex {B} (φ : w.space B) : ∃! x, f.app x = Y.map φ.val y :=
    φ.property.elim (a _) (b _)
  let g : w.space ⟶ X :=
    { app := fun φ => (ex φ).exists.choose
      naturality := fun ψ φ =>
        (ex _).unique (ex _).exists.choose_spec (by
          erw [f.naturality,(ex φ).exists.choose_spec,← Y.map_comp]
          rfl) }
  obtain ⟨x,hx,u⟩ := Zariski.existsUnique_glue w cover g
  refine ⟨x, ZariskiSep.eq_of_locEq (cover.mono ?_), fun v (hv : f.app v = y) => u v ?_⟩
  · intro B φ hφ
    rw [← f.naturality,hx φ hφ]
    exact (ex ⟨φ,hφ⟩).exists.choose_spec
  · intro B φ hφ
    exact (ex ⟨φ,hφ⟩).unique (by rw [f.naturality,hv]) (ex _).exists.choose_spec

variable {x y : X.Pt} {n : ℤ}

lemma dim_min (h : HasDim x n) (d : DimLE X n) : IsMin x := by
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le h.nonneg
  intro y le
  by_contra g
  have h' : dimCl y ≤ k := WithBot.coe_le_coe.mp ((dimCl_le_dim y).trans d)
  have v := (dimCl_add_one_le (lt_of_le_not_ge le g)).trans h'
  rw [(hasDim_natCast _ k).mp h] at v
  exact (by exact_mod_cast Nat.not_succ_le_self k : ¬(k:ℕ∞)+1 ≤ k) v

lemma funnel [ChartDimAPI R.k] (c : Charted X) (normal : NormalP X)
    (h : HasDim x n) (d : DimLE X (n+1))
    {u v} (hu : IsOpen u) (hv : IsOpen v) (hx : x ∉ u) (hy : y ∈ u ∩ v)
    (rel : y ⤳ x) :
    x ∉ closure (u \ v) := by
  intro bad
  have := c.noetherian
  have := c.quasiSober
  have := c.t0
  obtain ⟨z,hz,zx,w,hw,zw⟩ := closure_bridge bad
  obtain ⟨s,o,xs,i⟩ := normal.exists_preirreducible x
  obtain ⟨g,hg⟩ := QuasiSober.sober (IsIrreducible.closure ⟨⟨_,xs⟩,i⟩) isClosed_closure
  have unique p (px : p ⤳ x) (pu : p ∈ u) : g = p := by
    have gp : g ≤ p := hg.specializes (subset_closure (px.mem_open o xs))
    refine le_antisymm gp (dim_min ?_ d gp)
    apply le_antisymm ((dimCl_le_dim p).trans d)
    obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le h.nonneg
    change WithBot.some (k.succ:ℕ∞) ≤ _
    apply WithBot.coe_le_coe.mpr
    rw [Nat.cast_succ, ← (hasDim_natCast _ k).mp h]
    apply dimCl_add_one_le
    exact lt_of_le_of_ne px (by rintro rfl; contradiction)
  rw [← unique z zx (zw.mem_open hu hw.1), unique y rel hy.1] at hz
  exact (closure_minimal (fun _ m => m.2) hv.isClosed_compl hz) hy.2

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
