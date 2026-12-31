module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Setting
public import OAI.NumberTheory.Langlands.Stock.Basic
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Rank setting

Annual observations sitting in a stock on a possibly bigger
passive category.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench
open scoped Ac

section
variable (B : Bench) {A : Ac.{0}} [Tensor A] (W : Stock A B.S)

abbrev stockHeart : Heart := ⟨W.C⟩

/-- Annual setting datum. -/
structure Bind where
  eye : B.Eye (stockHeart B W)
  t : TFun B.N A
  iso (x) : IsoA (eye.eval x) (W.F (t x))

variable {B W}

namespace Bind
variable (l : B.Bind W) {x y z : B.N}

def arr (f : B.Arr x y) : W.arr (l.t x) (l.t y) :=
  (l.iso x).inv ≫ₐ l.eye.map f ≫ₐ (l.iso y).hom

abbrev clasp (x y) := W.F.map (l.t.mul x y).hom

structure Fits : Prop where
  one : l.eye.scale = 1
  onto {x y : B.N} (f : Mor (l.eye.eval x) (l.eye.eval y)) : ∃ g, l.eye.map g = f
  move {x y : B.N} (f : B.Arr x y) (m) : l.arr (B.s.move m f) = W.stored.move m (l.arr f)
  passive {x y : B.N} (f : Mor x y) : l.arr (B.F.map f) = W.F.map (l.t.map f)
  wr {x y : B.N} (f : B.Arr x y) (z : B.N) :
    W.A.wr (l.arr f) (l.t z) ≫ₐ l.clasp y z = l.clasp x z ≫ₐ l.arr (B.A.wr f z)

lemma arr_seq (f : B.Arr x y) (g : B.Arr y z) :
    l.arr (f ≫ₐ g) = l.arr f ≫ₐ l.arr g := by
  simp only [arr, Eye.map_seq, Mor.seq_assoc, raₐ% IsoA.hom_inv]

lemma read (f : B.Arr x y) :
    l.eye.map f ≫ₐ (l.iso y).hom = (l.iso x).hom ≫ₐ l.arr f := by
  rw [arr,raₐ% IsoA.hom_inv]

variable {l}

lemma Fits.full (h : l.Fits) (g : W.arr (l.t x) (l.t y)) : ∃ f : B.Arr x y, l.arr f = g := by
  obtain ⟨f,u⟩ := h.onto ((l.iso x).hom ≫ₐ g ≫ₐ (l.iso y).inv)
  refine ⟨f,?_⟩
  rw [arr,u,Mor.seq_assoc,raₐ% IsoA.inv_hom,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]

lemma Fits.weight [Abel A] [Measured A] (h : l.Fits) (k : W.F.Scales 1) (x) :
    len A (l.t x) = B.rank x := by
  rw [← k.len_eq, ← (len _).iso (l.iso x), l.eye.len_eval,h.one,one_mul]

end Bind
end

variable {I : Type} {A : Ac.{0}} [Tensor A]

structure Binding (B : I → Bench) (W : ∀ i, Stock A (B i).S) where
  year (i) : (B i).Bind (W i)
  fits (i) : (year i).Fits

variable {B : I → Bench} {W : ∀ i, Stock A (B i).S}

abbrev Binding.setting (U : UFrame I) (l : Binding B W) : Setting U B where
  H i := stockHeart _ (W i)
  eye i := (l.year i).eye
  one := tendsto_const_nhds.congr fun i => (l.fits i).one.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Bench
