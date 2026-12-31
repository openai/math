module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallMeadow
import OAI.NumberTheory.Langlands.AG.Panel
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.MeadowOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Breeze
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Strand

/-!
# Geometry checks: the atlas lies openly in a meadow; upon raising the level, a
further meadow factor appears.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke

open Shape

variable {R : Roster}

private lemma size_pt (k : Type) [Field k] : DimLE (pt k) 0 := by
  let e := (ptHomeo (ptIso k)).trans (ptSpec _)
  have : Subsingleton (pt k).Pt := ⟨fun x y => e.injective
    (show (e x : PrimeSpectrum k) = _ from Subsingleton.elim ..)⟩
  apply dim_le_iff.mpr
  intro x
  rw [dimCl_eq_zero.mpr (fun y _ => by rw [Subsingleton.elim y x])]
  exact le_rfl

lemma field_size (G : Ground) [ChartDimAPI G.k] [CourtyardAPI G.k]
    (ι : Type) [Fintype ι] :
    PerfectQP (G.meadow ι) ∧ DimLE (G.meadow ι) (Fintype.card ι) := by
  obtain ⟨h,-,d⟩ := CourtyardAPI.layout (OpenImm.of_isIso (𝟙 (G.unitFlat ι)))
  have p := PerfectQP.of_iso (asIso (G.meadowPerf ι)) (h.perfection _)
  have := p.charted.quasiSober
  refine ⟨p, PureDim.dim_le ?_⟩
  exact d.of_homeo ((ptHomeo (asIso (G.meadowPerf ι))).trans
    (PerfectEquiv.proj G.p _).isHomeomorph.homeomorph).symm

variable [ChartDimAPI R.k] [CourtyardAPI R.k]

private lemma chart_size {ι : Type} [Fintype ι] {X : Space R.k}
    {i : X ⟶ R.meadow ι} (hi : OpenImm i) :
    PerfectQP X ∧ DimLE X (Fintype.card ι) := by
  obtain ⟨h,d⟩ := field_size R.toGround ι
  have p := h.openImm hi
  exact ⟨p,p.charted.dimLE_etale h.charted hi.etale d⟩

private lemma raw_size (S : Shape R) (l : ℕ) [NeZero l] :
    PerfectQP (S.atlas l) ∧ DimLE (S.atlas l) (S.overhead l + S.dim) := by
  rw [overhead_dim]
  exact chart_size reed_open.2

private lemma line_size : PerfectQP R.line ∧ DimLE R.line 1 := by
  simpa using chart_size (R := R) (OpenImm.of_isIso R.lineMeadow.hom)

theorem sound : Sound R where
  point := size_pt _
  line := line_size.1
  line_dim := line_size.2
  generic := by
    rw [Ground.generic_eq]
    exact (R.coordinate.isClosed_zeroSet (QC.unit_isLine _).isBundle).isOpen_compl
  raw S l _ := (raw_size S l).1
  raw_dim S l _ := (raw_size S l).2
  rect_dim s hx hy _ _ dx dy := hx.dimLE_panel hy s dx dy
  room S {l m} _ _ h := {
    charted := fun s hx => (raw_size S l).1.charted.pullback hx
      (raw_size S m).1.charted s
    dim := by
      classical
      intro X X' f f' a n s hx d
      have e := Fintype.card_of_bijective (S.fullIn_bijective h)
      rw [Fintype.card_sum] at e
      change Fintype.card (S.Full m) + Fintype.card (S.Extra m l) = Fintype.card (S.Full l) at e
      replace e : n - (S.overhead m - S.overhead l) = n + Fintype.card (S.Extra m l) := by
        have h₁ := S.overhead_dim l
        have h₂ := S.overhead_dim m
        omega
      rw [e]
      obtain ⟨p,d'⟩ := field_size R.toGround (S.Extra m l)
      exact hx.dimLE_panel p.charted (s.paste_horiz (S.extraSquare h (1 : S.Matrices _)).flip).flip d d'
  }

end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
