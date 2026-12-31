module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Weir
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.BatanAPI

/-!
# Price via flags
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space GD

lemma frost_pull {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}
    {f g} {F : G.Map H f} {F' : G.Map H g}
    (h : F.arr = F'.arr) : linePull F = linePull F' := by
  obtain rfl := GD.sameObj h
  cases F
  cases F'
  cases h
  rfl

variable {R : Roster} {S : Shape R} {r : S.Rattle}

lemma Fits.thick {m l : ℕ∞} (k : S.Fits m l) : 1 ≤ m :=
  Order.one_le_iff_pos.mpr k.pos

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E] [Good (pt R.k)] [ChernAPI R.k]

namespace Batan
variable (b : S.Batan) {m l : ℕ∞}

def fondant (w : S.Panel → ℝ) : RA S.arena := ∑ j, S.signed w j • b.X j

def icing (hm : 1 ≤ m) (w : S.Panel → ℝ) : (S.street m).lineR :=
  linePull (S.lowerTrimMap hm) (b.trimPrice w)

lemma coat (hm : 1 ≤ m) (w) :
    (S.street m).stain (b.icing hm w) = RA.pull (S.leave m) (b.fondant w) := by
  rw [icing,stain_pull,b.leavePrice, ← RA.pull_comp,lowerTrim_leave]; rfl

lemma melt (k : S.Fits m l) (w) :
    linePull (S.bridgeMap k) (b.icing k.thick w) =
    linePull (S.forgetMap (k.thick.trans k.le)) (S.widthPrice w) := by
  have k₁ := k.left zero_lt_one k.thick
  rw [icing, ← linePull_trans, ← b.bridgePrice k₁]
  refine DFunLike.congr_fun (frost_pull ?_) _
  have h : (S.forgetMap (le_refl l)).arr = 𝟙 _ :=
    Space.hom_ext fun _ _ => Reframe.Arrow.ext (forget_refl _) (Actor.lower_refl _)
  exact (S.cross_bridge_arr k₁ k k.thick le_rfl).trans (h =≫ _)

end Batan

namespace Rattle

structure Recipe (r : S.Rattle) where
  old : S.Batan
  new : r.dst.Batan

/-- Coefficients in old and new panel order, respectively. -/
abbrev Mix (r : S.Rattle) := (S.Panel → ℝ) × (r.dst.Panel → ℝ)

namespace Recipe
variable (b : Recipe r)

def top (a : r.Mix) : RA r.pool :=
  RA.pull (pb.snd ..) (b.old.fondant a.1) +
    RA.pull r.pours.arena (b.new.fondant a.2)

variable {l m : ℕ∞}

def base (h : 1 ≤ m) (a : r.Mix) : (r.reed m).gd.lineR :=
  linePull (r.reed m).dryMap (b.old.icing h a.1) +
    linePull (r.pours.pipe m) (b.new.icing h a.2)

lemma coat (h : 1 ≤ m) (a : r.Mix) :
    (r.reed m).gd.stain (b.base h a) = RA.pull (r.drain m) (b.top a) := by
  rw [base, map_add,stain_pull,stain_pull,Batan.coat,Batan.coat,
    ← RA.pull_comp, ← RA.pull_comp,Shelf.leave,
    top,map_add, ← RA.pull_comp, ← RA.pull_comp]
  rfl

def cream (k : S.Fits m l) (a : r.Mix) : (r.rod k).gd.lineR :=
  linePull (r.jug k) (b.base k.thick a)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Recipe
