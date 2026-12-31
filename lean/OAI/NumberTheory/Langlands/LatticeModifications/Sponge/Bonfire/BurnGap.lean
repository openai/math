module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Bonfire
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auction
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.Stock.Inert
public import OAI.NumberTheory.Langlands.GateBound
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.PairWide
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Pontoon
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GalleryWash
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Foam

/-!
Width-ray heatwave rectangle inequality.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge

open Pair.Illum Cuisine Supply Tide Stereo Exchange Borealis Filter DG
open scoped Ac

variable [Serre.Available.{0}] [Db.Law]
variable {I : Type} {U : UFrame I} {f : Starlight} {m : f.records I}
variable {Z : Type} [GeneralizedBooleanAlgebra Z] {r : Recipe U (f.lamp m) Z}
variable {area : Z → ℝ} {κ : ℝ} {t : Twin} {σ : Strait t}
variable {p : (f.years I).Buttons} {d : ℕ → ℕ} {fee : PIT.Qty → Z → ℝ}
variable {e : Spool f U} {c c' : Seal.Mode}

theorem Bonfire.burn_gap
    (inert : f.W.Inert) (ready : Ready U p d t m) (sound : σ.Sound)
    (good : r.Good (m.station U t.face) σ.Wide fee)
    (h : Bonfire (m.station U t.face) r σ area κ)
    (y : Bare e t.fx m c σ.left.Wide)
    (x : Bare e t.fy m c' σ.right.Wide)
    (dim : ℕ) :
    ∃ wx wy, x.allows wx ∧ y.allows wy ∧ (∀ k ∈ t.fx, 0 < wy k) ∧
      ∀ ε > 0, ∀ᶠ v : ℚ in atTop,
        ∀ (j : y.Eye) (i : x.Eye), j.w = v • wy → i.w = wx →
        ∀ Ω, ∀ᶠ π : Finpartition Ω in atBot, ∀ z ∈ π.parts,
          GapBound ((y.lens.shot j).kernel (x.lens.shot i) r z)
            (κ * area z) (ε * area z * (v:ℝ)^dim) := by
  obtain ⟨wy,wx,left,right,pos,bank⟩ := h
  refine ⟨wx,wy,⟨right.1,right⟩,⟨left.1,left⟩,pos,?_⟩
  intro ε he
  filter_upwards [bank, eventually_gt_atTop 0] with v b hv j i bj bi Ω
  rw [← bj, ← bi] at b
  have wj : σ.left.Wide j.w := j.ok.sel
  have wi : σ.right.Wide i.w := i.ok.sel
  have test := Soak.auction ready (soaks e.toEcho inert good) y.lens x.lens j i
    wj.1 wi.1 (pair_wide sound wj wi)
  have gap := Banked.photo e.step (y.lens.shot j) (x.lens.shot i) b
    (Focus.beat ready y.focus x.focus j i wj.1 wi.1)
    (IsoA.refl _).hom_isIso (fun z => (test z).le)
    (ε * (v:ℝ)^dim) (mul_pos he (pow_pos (Rat.cast_pos.mpr hv) _)) Ω
  filter_upwards [gap] with π hπ z hz
  rw [mul_right_comm ε]
  exact hπ z hz

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
