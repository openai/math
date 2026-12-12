module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.CloudComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.FiniteVolumes
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Panels
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ValuationSection

/-!
# Switches

Finite switches using exact branch payments in the **ambient** field.
A branch is stored as a tile with a real pay; a strike lowers
the pay on the **second** branch.

This adapts Conjecture.Template (Stage, Bin), in particular reusing
its finite syntax as-is wherever possible.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation
open GHZ (Tile Bin)
open Matrix

/-- Exact payment for 1 unit-charge in ambient field. -/
@[implicit_reducible]
def cash (f : ValuationType) (s : ℝ) : ℂ :=
  match f with
  | .arch => Real.exp s
  | @ValuationType.frost _ _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup.exp s

@[simp] lemma v_cash (f : ValuationType) (s : ℝ) : f.v (cash f s) = Real.exp s := by
  cases f
  · exact Complex.norm_of_nonneg (Real.exp_pos s).le
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup.ν_exp s

lemma cash_ne (f : ValuationType) (s : ℝ) : cash f s ≠ 0 :=
  f.v.pos_iff.mp (by simp only [v_cash, Real.exp_pos])

@[simp] lemma cash_zero (f : ValuationType) : cash f 0 = 1 := by cases f <;> simp [cash]

section
variable {X : Type} (p q : Tile X) (b : Bin p.gen.portLayout q.gen.portLayout)

-- Like load; in this file loading is done in the ambient field.
@[implicit_reducible]
def paid (f : ValuationType) (t : ℝ) : Gen X where
  portLayout := p.gen.portLayout
  mat := cash f (p.pay / t) • p.gen.mat
  surj v := by
    obtain ⟨u,h⟩ := p.gen.surj ((cash f (p.pay / t))⁻¹ • v)
    exact ⟨u, by rw [smul_mulVec,h,smul_inv_smul₀ (cash_ne _ _)]⟩

@[implicit_reducible]
def ticker (f : ValuationType) (t s : ℝ) : Gen X :=
  b.gen ⟨paid p f t,0⟩ ⟨paid (q.shift (-s)) f t,0⟩

variable [Fintype X]

/-- The scored switch volume (not subtracting first branch).
See `GHZ.Bin.ice` for the cold switch volume in deterministic
sector semantics. -/
def bid (s : ℝ) (o : Wheel) : ℝ :=
  o.vol (ticker p q b o.fire o.t s)

end

variable {ι : Type} {m : ValuedScale ι} {X : Safe m}

/-- Series of bins (controls analogous to Track). -/
structure Booth (x y : Track X) where
  bin : ∀ i, Bin (x.tile i).gen.portLayout (y.tile i).gen.portLayout
  rad : Cap m.U (fun i => (bin i).dst.rad / m.step i)
  sites : Cap m.U (fun i => (bin i).dst.sites.card)

namespace Booth

variable {x y : Track X} (b : Booth x y)

def ice (v : Tensor.Flat.Profile) (i : ι) (side : Side) (s : ℝ) : ℝ :=
  (b.bin i).ice (x.tile i) (y.tile i) s v side

abbrev quoteAt (i : ι) (o : Wheel) (s : ℝ) : ℝ :=
  bid (x.tile i) (y.tile i) (b.bin i) s o

@[implicit_reducible]
def play (g : Screen m) : Booth (g.play x) (g.play y) where
  bin j := b.bin (g.atIndex j)
  rad := by
    rw [show g.C.step = _ from funext g.step]
    exact g.cap b.rad
  sites := g.cap b.sites

variable (x y)

/-- Any series of physical positions for the tag. -/
@[implicit_reducible]
def make (pos : ι → ℝ) (h : Cap m.U (fun i => |pos i| / m.step i)) : Booth x y where
  bin i := (x.tile i).box (y.tile i) (pos i)
  rad := ((x.rad.bothMax y.rad).bothMax h).of_le fun i => by
    simp only [max_div_div_right (m.step_pos i).le]
    exact div_le_div_of_nonneg_right (Bin.rad_std ..) (m.step_pos i).le
  sites := by
    obtain ⟨a,ha⟩ := x.sites
    obtain ⟨c,hc⟩ := y.sites
    refine ⟨a+c+2, ?_⟩
    filter_upwards [ha,hc] with i u v
    exact (PortLayout.card_sites_prodAB ..).trans (Nat.add_le_add
      ((PortLayout.card_sites_prodAB ..).trans (Nat.add_le_add u v)) (atom_sites_card ..))

abbrev zero : Booth x y :=
  make x y (fun _ => 0) (by simp only [abs_zero, zero_div]; exact .const _)

end Booth

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
