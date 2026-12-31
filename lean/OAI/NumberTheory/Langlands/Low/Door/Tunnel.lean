module

public import OAI.NumberTheory.Langlands.Low.Door.Shape
public import OAI.NumberTheory.Langlands.Clear
public import OAI.NumberTheory.Langlands.Cloud.SpreeSeq
import OAI.NumberTheory.Langlands.Wires.Lattice

/-! # Exact comparison through embedding -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Low.Door

open CategoryTheory.Langlands

open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
  {C C' : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
  [Abel C'] [TauDepth C'] [Measured C'] [LocalCore C'] [SemTensor C'] [TailTensor C']
  [Subsingleton (Eval C')]
  {A B : Cloud} [A.Central] [B.Central]
  {F : TFun A.N (FB C)} {G : TFun B.N (FB C')}

/-- Exact comparison. -/
structure Tunnel (L : Door A F) (K : Door B G) where
  e : A.Emb B
  clear : e.Clear

namespace Tunnel

variable {L : Door A F} {K : Door B G}
  (t : Tunnel L K) {c d : ℝ} {X Y : A.N} {hd : 0 < d}
  {u v : Sb (win d (F X))}

def soap : Wash L K t.e.F where
  s := t.e.spree
  one := rfl
  scalar := t.clear.central.spree_scalar
  whisk := t.e.spree_whisk
  free := (t.clear.sub_empty _).mpr
  cover p := by
    obtain ⟨f,rfl⟩ := A.W.column p
    exact ⟨_,rfl,t.e.covers _⟩

abbrev wash (hd : 0 < d) (u : Sb (win d (F X))) := t.soap.wash hd u

lemma pair {p} (h : L.Pair hd u p) : K.Pair hd (t.wash hd u) (t.e.sub p) := t.soap.pair h

lemma le (hu : L.On hd u) (hv : L.On hd v) :
    t.wash hd u ≤ t.wash hd v ↔ u ≤ v := by
  rw [← (t.pair hu.pair).le (t.pair hv.pair), t.e.sub_le_sub, hu.pair.le hv.pair]
lemma sup (hu : L.On hd u) (hv : L.On hd v) :
    t.wash hd (u ⊔ v) = t.wash hd u ⊔ t.wash hd v :=
  ((t.pair (L.sup hu.pair hv.pair)).eq (K.sup (t.pair hu.pair) (t.pair hv.pair))).mp
    (t.e.sub_sup ..)

lemma inf (hu : L.On hd u) (hv : L.On hd v) :
    t.wash hd (u ⊓ v) = t.wash hd u ⊓ t.wash hd v :=
  ((t.pair (L.inf hu.pair hv.pair)).eq (K.inf (t.pair hu.pair) (t.pair hv.pair))).mp
    (t.e.sub_inf ..)

lemma push (hu : L.On hd u) (f : Mor X Y) :
    t.wash hd (((eval F d).map f).push u) =
      ((eval G d).map (t.e.F.map f)).push (t.wash hd u) := by
  apply ((t.pair (L.push f hu.pair)).eq (K.push _ (t.pair hu.pair))).mp
  rw [t.e.sub_push,t.e.arr_eval]

lemma pull (hu : L.On hd u) (f : Mor Y X) :
    t.wash hd (((eval F d).map f).pull u) =
      ((eval G d).map (t.e.F.map f)).pull (t.wash hd u) := by
  apply ((t.pair (L.pull f hu.pair)).eq (K.pull _ (t.pair hu.pair))).mp
  rw [t.e.sub_pull,t.e.arr_eval]

lemma rectangle {v : Sb (win d (F Y))} (hu : L.On hd u) (hv : L.On hd v) :
    t.wash hd ((gadget F hd).rectangle u v) =
      ((eval G d).map (t.e.F.mul X Y).hom).push
        ((gadget G hd).rectangle (t.wash hd u) (t.wash hd v)) := by
  obtain ⟨p,h⟩ := hu
  obtain ⟨q,k⟩ := hv
  obtain ⟨Z,g,rfl⟩ := A.W.X_range_surj p
  let f := A.W.coeff g d
  apply ((t.pair (h.shape k (f := f) rfl)).eq
    (K.push _ ((t.pair h).shape (t.pair k) (t.e.sub_range f).symm))).mp
  exact sub_shape t.e f q

lemma down_push (hu : L.On hd u) (hc : 0 < c) (le : c ≤ d) :
    t.wash hc ((down _ le).push u) = (down _ le).push (t.wash hd u) := by
  apply ((t.pair (L.down_push hc le hu.pair)).eq (K.down_push hc le (t.pair hu.pair))).mp
  rw [t.e.sub_push,t.e.arr_down]

lemma up_pull (hu : L.On hd u) (hc : 0 < c) (le : c ≤ d) :
    t.wash hc ((up _ le).pull u) = (up _ le).pull (t.wash hd u) := by
  have e : t.e.arr (A.W.up le X) = B.W.up le (t.e.F X) := by
    apply (B.W.down_epic le (t.e.F X)).cancel.mp
    rw [B.W.down_up, ← t.e.arr_down, ← t.e.arr_seq, A.W.down_up, t.clear.central.arr_tau]
  apply ((t.pair (L.up_pull hc le hu.pair)).eq (K.up_pull hc le (t.pair hu.pair))).mp
  rw [t.e.sub_pull,e]

end Tunnel
end OAI.NumberTheory.Langlands.Low.Door
