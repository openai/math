module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Diopter
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Rep
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll

/-!
# Orienting limit representatives

Represent an actual site tuple by strings at the limit tags.
Uniform transport of CrossNear through changes of orientation.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall Scene

namespace Piece

variable (w) (s : w.Face)

/-- To limit strings, block by block. -/
def back {z} (x : w.Sites z) : (w.sheet s).Strings :=
  fun i => ((w.rise i.1).scene _ (z i.1)).rep (w.page s i.1) (Rise.strings _ (x i.1)) i.2

lemma back_cross {z r} (h : (w.scene s z).TagsNear (w.sheet s) r) (x : w.Sites z) :
    CrossNear (.const r) (w.strings s x) (w.back s x) := by
  have h' (b) : ((w.rise b).scene _ (z b)).TagsNear (w.page s b) r :=
    fun j => h (w.panel s b j)
  have g b := (h' b).rep_cross (Rise.strings (s b) (x b))
  exact ⟨fun i => (g i.1).lat i.2, fun i => (g i.1).aux i.2⟩

end Piece

namespace Trial

variable (a : Trial w) (s : w.Face)

private lemma tag (r) (b) (j) : ∀ᶠ i in a.U.f, TagSynch r (a.tags i b j) (w.tags b j) :=
  eventually_all.mpr fun k => (a.valid b).depth j j.2 k r

lemma near (r) : ∀ᶠ i in a.U.f, (w.scene s (a.tags i)).TagsNear (w.sheet s) r := by
  filter_upwards [eventually_all.mpr fun b => eventually_all.mpr (a.tag r b)] with i h k
  exact h k.1.1 k.1.2 _

open FieldSetup.Scope.Quake

private lemma synch (b : w.B) (j : w.Slots b) (r : ℝ) :
    ∀ᶠ i in a.U.f, ∀ (x : w.Sites (a.tags i)) (y : w.Sites w.tags),
      w.back s x = w.strings s y →
      ∀ t, Tags.String.Synch r ((x b j).string t) ((y b j).string t) := by
  obtain ⟨c, toll⟩ := Open.toll (w.legal b j).orders
  filter_upwards [a.tag (r+c) b j, a.near s (r+c)] with i hi hn x y eq t
  have g := (w.back_cross s hn x).symm
  rw [eq] at g
  exact (toll.synch hi.symm (y b j) (x b j) (s b j) t
    ⟨g.lat ⟨b, j⟩, g.aux ⟨b, j⟩⟩).symm

/-- Lift a representative to limit sites however you want;
the result will also be close to the original sites seen from *any* face. -/
lemma echoes (r) :
    ∀ᶠ i in a.U.f, ∀ (x : w.Sites (a.tags i)) (y : w.Sites w.tags),
      w.back s x = w.strings s y →
      ∀ t, CrossNear (.const r) (w.strings t x) (w.strings t y) := by
  filter_upwards [eventually_all.mpr fun b => eventually_all.mpr fun j => a.synch s b j r]
    with i h x y eq t
  have g (j : w.Slot) := h j.1 j.2 x y eq (t j.1 j.2)
  exact ⟨fun j => (g j).lat, fun j => (g j).aux⟩

end Trial
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
