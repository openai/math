module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FlagGhost
import OAI.NumberTheory.Langlands.ScoreTensorSpace
import OAI.NumberTheory.Langlands.IndepPair.TensorPolarization
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# External sums of two words
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse

/-- Independence property of a rack at two ports. -/
structure Fabric (R : Rack) {A B D} (p : Port A D) (q : Port B D) : Prop where
  rank : R.rank = 1
  indep (x : R.Cut A) (y : R.Cut B) : rk (R.push p x ⊓ R.push q y) = rk x * rk y

section
variable {R : Rack} {A B D : Alphabet} {p : Port A D} {q : Port B D}

private def Fabric.weave (h : Fabric R p q) : IndepPair (R.Cut A) (R.Cut B) (R.Cut D) where
  left := (R.pushHom p).toBoundedLatticeHom
  right := (R.pushHom q).toBoundedLatticeHom
  rk_inf := h.indep

lemma Fabric.exchange (h : Fabric R p q) (x z : R.Flag A) (y w : R.Flag B) :
    R.run p (x+z) + R.run q (y+w) =
      (R.run p x + R.run q y) + (R.run p z + R.run q w) :=
  h.weave.tensor2_add x y z w

lemma Fabric.pair (h : Fabric R p q) (x z : R.Flag A) (y w : R.Flag B) :
    pairing (R.run p x + R.run q y) (R.run p z + R.run q w) =
      pairing x z + pairing y w + x.mean * w.mean + z.mean * y.mean := by
  simp only [Score2.pairing_eq]
  have t := h.weave.pair_tensor x.l2 y.l2 z.l2 w.l2
  simp only [Rack.rk_top,h.rank,one_mul] at t
  exact t

end

-- Sector operations
lemma plus_comm {X : Type*} [MetricSpace X] [Zero X] [Add X] [CAT0Cone X] [SectorPlus X]
    (x y : X) : x+y = y+x := by rw [SectorPlus.plus,SectorPlus.plus,coneAdd_comm]

lemma plus_zero {X : Type*} [MetricSpace X] [Zero X] [Add X] [CAT0Cone X] [SectorPlus X]
    (x : X) : x+0 = x := by rw [SectorPlus.plus]; exact coneAdd_zero x

lemma zero_plus {X : Type*} [MetricSpace X] [Zero X] [Add X] [CAT0Cone X] [SectorPlus X]
    (x : X) : 0+x = x := by rw [plus_comm,plus_zero]

variable [Scope] [Clock] {R : ∀ [Tick], Rack} {A B D : ∀ [Tick], Alphabet}
  {p : ∀ [Tick], Port A D} {q : ∀ [Tick], Port B D}
  {x z : ∀ [Tick], R.Flag A} {y w : ∀ [Tick], R.Flag B}

/-- Centered and tame. -/
structure Blank (x : ∀ [Tick], R.Flag A) : Prop where
  tame : Tame x
  mean : ink x.mean = 0

lemma blank_zero : Blank (0 : ∀ [Tick], R.Flag A) where
  tame := tame_zero
  mean := by simp [ink_zero]

lemma Blank.plus (hx : Blank x) (hz : Blank z) : Blank (x+z) where
  tame := hx.tame.plus hz.tame
  mean := by
    have : glim ((x+z).mean) = glim (x.mean+z.mean) := by
      pulse; exact Score.mean_add x.l2.l1 z.l2.l1
    rw [ink_congr this,ink_add,hx.mean,hz.mean,add_zero]

lemma Blank.bleach (hx : Blank x) (hy : Blank y) : ink (x.mean * y.mean) = 0 := by
  rw [ink_mul (moderate_ink.mp (hx.mean ▸ moderate_zero))
    (moderate_ink.mp (hy.mean ▸ moderate_zero)),hx.mean,zero_mul]

/-- Two independent ports. -/
structure Plaid (R : ∀ [Tick], Rack) (p : ∀ [Tick], Port A D) (q : ∀ [Tick], Port B D) :
    Prop where
  fabric : Often (Fabric R p q)

namespace Plaid
variable (h : Plaid R p q)
include h

lemma mix (hx : Blank x) (hy : Blank y) (hz : Blank z) (hw : Blank w) :
    dot (R.run p x + R.run q y) (R.run p z + R.run q w) = dot x z + dot y w := by
  have e : dot (R.run p x + R.run q y) (R.run p z + R.run q w) =
      ink (pairing x z + pairing y w + x.mean * w.mean + z.mean * y.mean) := by
    apply ink_congr; pulse [h.fabric] with h; exact h.pair ..
  rw [e,ink_add,ink_add,ink_add,hx.bleach hw,hz.bleach hy,add_zero,add_zero]
  rfl

lemma left (hx : Blank x) (hy : Blank y) (hz : Blank z) :
    dot (R.run p x + R.run q y) (R.run p z) = dot x z := by
  simpa only [Rack.run_zero,plus_zero,dot_zero,add_zero] using h.mix hx hy hz blank_zero

lemma right (hx : Blank x) (hy : Blank y) (hw : Blank w) :
    dot (R.run p x + R.run q y) (R.run q w) = dot y w := by
  simpa only [Rack.run_zero,zero_plus,dot_zero,zero_add] using h.mix hx hy blank_zero hw

lemma clear (hx : Blank x) (hy : Blank y) :
    dot (R.run p x) (R.run q y) = 0 := by
  simpa only [Rack.run_zero,plus_zero,zero_dot] using h.right hx blank_zero hy

variable (x y z w)

lemma exchange :
    Hazy (R.run p (x+z) + R.run q (y+w))
      ((R.run p x + R.run q y) + (R.run p z + R.run q w)) := by
  apply hazy_of_eq; pulse [h.fabric] with h; exact h.exchange ..

lemma dropL :
    gap ((R.run p x + R.run q y) + R.run p z) (R.run q y) ≤ gap (x+z) 0 := by
  have e : Hazy (R.run p (x+z) + R.run q y) ((R.run p x + R.run q y) + R.run p z) := by
    simpa only [plus_zero,Rack.run_zero] using h.exchange x z y 0
  rw [← e.gsubst]
  have g := gap_tr (R.run p (x+z)) (R.run p (0 : R.Flag A)) (R.run q y)
  rw [gap_run] at g
  simpa only [Rack.run_zero,zero_plus] using g

omit [Clock] in
lemma symm : Plaid R q p where
  fabric := by
    pulse [h.fabric] with a
    exact ⟨a.rank,fun u v => by rw [inf_comm,a.indep,mul_comm]⟩

lemma dropR :
    gap ((R.run p x + R.run q y) + R.run q w) (R.run p x) ≤ gap (y+w) 0 := by
  suffices e : (fun [Tick] => (R.run p x + R.run q y) + R.run q w) =
      (fun [Tick] => (R.run q y + R.run p x) + R.run q w) by
    rw [e]
    exact h.symm.dropL ..
  funext; rw [plus_comm (R.run p x)]

end Plaid
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
