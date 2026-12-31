module

public import OAI.NumberTheory.Langlands.Stock.Pull
public import OAI.NumberTheory.Langlands.Stock.Step
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.TightArmor
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Transport of spectator equations

Tools for assembling squares intertwining whiskering through a chosen
placement. The process:

1. squares yearwise, using stock pulled back to the passive wires of the bench;
2. hence in the yearly stock itself (first half of file);
3. hence in stepped stock (almost-all-years suffices); second half
   gives a small API to calculate with the aggregates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw

open scoped Ac

namespace Pull

variable {N H : Ac} [Tensor N] [Tensor H] {S : Store}
  (W : Stock H S) (T : TFun N H)
  {a b x y z w : N}

local notation "V" => W.pull T

/-- Through a change of passive wires, read a placement of the spectator.
`wr`, `wl`: a square in the pullback stock then gives one in the stock itself. -/
abbrev seat (u : Mor (x ⊗ₒ a) z) : W.arr (T x ⊗ₒ T a) (T z) :=
  W.F.map ((T.mul x a).hom ≫ₐ T.map u)

lemma wr (u : Mor (x ⊗ₒ a) z) (v : Mor (y ⊗ₒ a) w)
    {f : W.arr (T x) (T y)} {g : W.arr (T z) (T w)}
    (h : (V).A.wr f a ≫ₐ (V).F.map v = (V).F.map u ≫ₐ g) :
    W.A.wr f (T a) ≫ₐ seat W T v = seat W T u ≫ₐ g := by
  rw [seat, seat, W.F.map_seq, W.F.map_seq, raₐ% W.pull_wr, Mor.seq_assoc]
  exact congrArg (_ ≫ₐ ·) h

lemma wl (u : Mor (x ⊗ₒ a) z) (v : Mor (x ⊗ₒ b) w)
    {f : W.arr (T a) (T b)} {g : W.arr (T z) (T w)}
    (h : (V).A.wl x f ≫ₐ (V).F.map v = (V).F.map u ≫ₐ g) :
    W.A.wl (T x) f ≫ₐ seat W T v = seat W T u ≫ₐ g := by
  rw [seat, seat, W.F.map_seq, W.F.map_seq, raₐ% W.pull_wl, Mor.seq_assoc]
  exact congrArg (_ ≫ₐ ·) h

abbrev col (f : W.arr (tUnit _) (T a)) : (V).arr (tUnit _) a :=
  W.F.map T.unit.inv ≫ₐ f

abbrev row (f : W.arr (T a) (tUnit _)) : (V).arr a (tUnit _) :=
  f ≫ₐ W.F.map T.unit.hom

lemma supports_col {t} {f : W.arr (tUnit _) (T a)}
    (h : W.stored.Supports t f) : (V).stored.Supports t (col W T f) :=
  (W.supports_pull_transport T _ _).mpr ((W.stored.supports_passive _ _).seq h)

lemma supports_row {t} {f : W.arr (T a) (tUnit _)}
    (h : W.stored.Supports t f) : (V).stored.Supports t (row W T f) :=
  (W.supports_pull_transport T _ _).mpr (h.seq (W.stored.supports_passive ..))

private lemma unit (x) :
    W.A.wl (T x) (W.F.map T.unit.hom) ≫ₐ seat W T (tRUnit x).hom =
      W.F.map (tRUnit (T x)).hom := by
  rw [seat, W.A.wl_passive, ← W.F.map_seq, T.runit]

lemma wl_col (v : Mor (x ⊗ₒ a) z)
    {f : W.arr (tUnit _) (T a)} {g : W.arr (T x) (T z)}
    (h : (V).A.wl x (col W T f) ≫ₐ (V).F.map v = (V).F.map (tRUnit x).hom ≫ₐ g) :
    W.A.wl (T x) f ≫ₐ seat W T v = W.F.map (tRUnit (T x)).hom ≫ₐ g := by
  rw [← unit, Mor.seq_assoc, ← wl W T _ _ h, ← Mor.seq_assoc, ← W.A.wl_seq, col,
    ← raₐ% W.F.map_seq, IsoA.hom_inv, W.F.map_aid, Mor.aid_seq]

lemma wl_row (u : Mor (x ⊗ₒ a) z)
    {f : W.arr (T a) (tUnit _)} {g : W.arr (T z) (T x)}
    (h : (V).A.wl x (row W T f) ≫ₐ (V).F.map (tRUnit x).hom = (V).F.map u ≫ₐ g) :
    W.A.wl (T x) f ≫ₐ W.F.map (tRUnit (T x)).hom = seat W T u ≫ₐ g := by
  rw [← unit, ← Mor.seq_assoc, ← W.A.wl_seq]
  exact wl W T _ _ h

/-- Last and join transport through one passive functor; in our application,
through via itself. No passivity input on g. Cf. `../Bench/Thread/Renderer/Genuine/Peg`. -/
lemma last (u : Mor (x ⊗ₒ tUnit _) y) (g : W.arr (T y) (T x))
    (h : W.F.map (T.map u) ≫ₐ g = W.F.map (T.map (tRUnit x).hom)) :
    W.F.map (T x ◁ₐ T.unit.hom) ≫ₐ seat W T u ≫ₐ g = W.F.map (tRUnit (T x)).hom := by
  rw [seat, W.F.map_seq, Mor.seq_assoc, h, ← W.F.map_seq, ← W.F.map_seq, T.runit]

lemma join (u : Mor (x ⊗ₒ a) y) (v : Mor (y ⊗ₒ b) z)
    (w' : Mor (x ⊗ₒ (a ⊗ₒ b)) w) (g : W.arr (T z) (T w))
    (h : W.F.map (T.map (u ▷ₐ b)) ≫ₐ W.F.map (T.map v) ≫ₐ g =
      W.F.map (T.map (tAssoc ..).hom) ≫ₐ W.F.map (T.map w')) :
    W.F.map (((T.mul x a).hom ≫ₐ T.map u) ▷ₐ T b) ≫ₐ seat W T v ≫ₐ g =
      W.F.map (tAssoc ..).hom ≫ₐ W.F.map (_ ◁ₐ (T.mul a b).hom) ≫ₐ seat W T w' := by
  rw [seat, seat, wr_seq, ← raₐ% W.F.map_seq, Mor.seq_assoc, raₐ% T.mul_nat_right]
  simp only [W.F.map_seq, Mor.seq_assoc]
  rw [h]
  simp only [← W.F.map_seq]
  rw [raₐ% T.assoc]

end Pull

open Filter

variable {I : Type} {U : UFrame I} {H : I → Ac.{0}} [∀ i, Abel (H i)]
  [∀ i, Tensor (H i)] [∀ i, Measured (H i)] [∀ i, TensorMeasured (H i)]
  {S : I → Store.{0}} {W : ∀ i, Stock (H i) (S i)} {h : ∀ i, (W i).F.Scales 1}
  [Serre.Available.{0}] (R : Stock.Step U W h)

local notation "P" => U.ranked H
local notation "Q" => U.ranked fun i => Stock.C (W i)
variable {x y z : (U.ranked H).cat}

/-- The given stepped active arrow is represented by the given family. -/
def Aggregates (f : R.stock.arr x y)
    (k : ∀ i, (W i).arr (x.rep i) (y.rep i)) : Prop :=
  f = (Q).map (R.stock.F x) (R.stock.F y) k

namespace Aggregates

lemma passive (f : Mor x y) (k : ∀ i, Mor (x.rep i) (y.rep i))
    (e : f = (P).map x y k) :
    Aggregates R (R.stock.F.map f) (fun i => (W i).F.map (k i)) := by
  subst f
  exact R.map ..

lemma runit (w) :
    Aggregates R (R.stock.F.map (tRUnit w).hom)
      (fun i => (W i).F.map (tRUnit (w.rep i)).hom) :=
  passive R (tRUnit w).hom (fun i => (tRUnit (w.rep i)).hom) rfl

lemma lift {t} (ht : (U.store S).Bank (U.cls t)) (f : R.stock.arr x y)
    (hf : R.stock.stored.Supports (U.cls t) f) :
    ∃ k, Aggregates R f k ∧ ∀ i, (W i).stored.Supports (t i) (k i) := by
  obtain ⟨k, hk, e⟩ := R.lift t ht _ _ f hf
  exact ⟨k, e.symm, hk⟩

variable {R} {f : R.stock.arr x y} {k : ∀ i, (W i).arr (x.rep i) (y.rep i)}

lemma seq (hf : Aggregates R f k) {g : R.stock.arr y z} {l} (hg : Aggregates R g l) :
    Aggregates R (f ≫ₐ g) (fun i => k i ≫ₐ l i) := by
  cases hf; cases hg
  exact ((Q).map_seq ..).symm

lemma wr (hf : Aggregates R f k) (w) :
    Aggregates R (R.stock.A.wr f w) (fun i => (W i).A.wr (k i) (w.rep i)) := by
  cases hf
  exact R.wr_map ..

lemma wl (hf : Aggregates R f k) (w) :
    Aggregates R (R.stock.A.wl w f) (fun i => (W i).A.wl (w.rep i) (k i)) := by
  cases hf
  exact R.wl_map ..

lemma eq (hf : Aggregates R f k) {g : R.stock.arr x y} {l} (hg : Aggregates R g l)
    (e : ∀ᶠ i in U.f, k i = l i) : f = g := by
  cases hf; cases hg
  exact (Q).map_congr_ae _ _ e

lemma supports (hf : Aggregates R f k) (t)
    (hs : ∀ᶠ i in U.f, (W i).stored.Supports (t i) (k i)) :
    R.stock.stored.Supports (U.cls t) f := by
  cases hf
  exact R.supports_map _ _ _ _ hs

end Aggregates
end OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw
