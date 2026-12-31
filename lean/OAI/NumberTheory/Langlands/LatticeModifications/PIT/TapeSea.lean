module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TapeSpar
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Respool

/-!
# Tape comparison under squeezing

Ordinary tape preservation. Reverse comparison too if the tape
is neutral after all text extensions by billows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter Topology

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {P Q : Plate p} {z w : Qty} {a b : Batch M.N}
variable {x : Stamping a} {y : Stamping b} {C : I → Tokens}

def Tonnage.one (I : Type) : Tonnage I := ⟨fun _ => 1,fun _ => one_pos⟩

theorem Tonnage.one_zero (e : I → ℝ) :
    (one I).Zero s e ↔ Tendsto e s.U.f (𝓝 0) := by
  simp only [Zero,one,div_one]

theorem Floats.right (h : Floats s z x) :
    ∀ᶠ i in s.U.f, x.Right i :=
  let ⟨_,_,e⟩ := h.width
  e.mono fun _ e j => (e j).1

theorem Floats.manifest (h : Floats s z x) (k : s.Adjusted)
    (sp : RoleSpare s.U C) (st : ∀ i, a.use i ⊆ C i) :
    x.skiff.Manifest s (.one I) C z where
  bound := by
    obtain ⟨K,e⟩ := h.bound
    refine ⟨K,e.mono fun i b => ?_⟩
    rw [Tonnage.one]
    change _ ≤ _ * 1
    rw [mul_one]
    exact b
  roll W m e := (h.roll k W m e).1
  spare := sp
  stowed := .of_forall fun i j => (a.subset_use i j).trans (st i)

theorem Stamping.good (h : x.skiff.Manifest s (.one I) C z) (k : Aboard s p)
    {r : Receipts M a} (e : Receipts.Valid s.U r) :
    (x.running r).tackle.Good s p (.one I) C z :=
  Running.Valid.good e h k

theorem Tape.fair (f : Tape M a b)
    (hx : ∀ᶠ i in s.U.f, x.Right i) (hy : ∀ᶠ i in s.U.f, y.Right i)
    (ha : x.skiff.Manifest s (.one I) C z) (hb : y.skiff.Manifest s (.one I) C w) :
    (f.spar x y).Natural s C := by
  filter_upwards [hx,hy,ha.stowed,hb.stowed] with i a b e u
  exact f.square x y i (C i) a b e u

theorem Aboard.tight (k : Aboard s p) (sq : Squeeze s z w P Q) :
    Tight s z w P Q := by
  intro a b ha hb f r t er et
  obtain ⟨x,hx⟩ := ha.floats
  obtain ⟨y,hy⟩ := hb.floats
  have sp := ha.spare.union hb.spare
  have u := hx.manifest k.toAdjusted sp fun _ => Finset.subset_union_left
  have v := hy.manifest k.toAdjusted sp fun _ => Finset.subset_union_right
  have fair := f.fair hx.right hy.right u v
  have e := (Tonnage.one_zero _).mp ((Stamping.good u k er).sends (Stamping.good v k et)
    k.toAdjusted k.full fair sq)
  apply e.congr'
  filter_upwards [hx.right,hy.right] with i a b
  exact f.sent x y P Q r t i (k.full i) a b

theorem Tape.returns {f : Tape M a b}
    (h : f.Floats s p) (k : Aboard s p) (ha : Swarm s z a) (hb : Swarm s w b)
    (sq : Squeeze s w z Q P) :
    f.Fills s P Q := by
  obtain ⟨X,e,o⟩ := h
  obtain ⟨x,hx⟩ := ha.floats
  obtain ⟨y,hy⟩ := hb.floats
  let C i := X i ∪ (a.use i ∪ b.use i)
  have sp : RoleSpare s.U C := e.union (ha.spare.union hb.spare)
  have u := hx.manifest k.toAdjusted sp fun _ =>
    Finset.subset_union_left.trans Finset.subset_union_right
  have v := hy.manifest k.toAdjusted sp fun _ =>
    Finset.subset_union_right.trans Finset.subset_union_right
  have fair := f.fair hx.right hy.right u v
  have clear : (f.spar x y).Clear s p (.one I) C := by
    intro _ Z n
    have b := o _ Z n.toBillow (n.fresh.mono fun _ d => d.mono_left Finset.subset_union_left)
    apply (Tonnage.one_zero _).mpr
    apply ((Tape.neutral_damage s p _).mp b).congr'
    filter_upwards [hx.right,hy.right,u.stowed,v.stowed,n.fresh] with i g h c d j
    exact ((f.trail x y i Z (x.shift i g c j) (y.shift i h d j)).damage (k.full i).toGood).symm
  intro r t er et
  have z := (Tonnage.one_zero _).mp ((Stamping.good u k er).fills (Stamping.good v k et)
    k.toAdjusted k.full fair clear sq)
  apply z.congr'
  filter_upwards [hx.right,hy.right] with i g h
  exact f.filled x y P Q r t i (k.full i) g h

theorem crosswind_follows : Crosswind where
  fills k a b h sq := Tape.returns h k a b sq

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
