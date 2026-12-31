module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Run
public import OAI.NumberTheory.Langlands.AG.VanishIdeal
public import OAI.NumberTheory.Langlands.AG.GD.Floor.PixelFloor
public import OAI.NumberTheory.Langlands.AG.EStamp.EDiv

/-! # Appending a measured line along a section -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion
open AG Space _root_.CategoryTheory Farm Collapse Lab

variable {R : Roster} {S : Shape R} {σ : Type}

variable {B : Battalion S σ} {i j k : B.I} [B.Rich] [Finite σ]

open GD
variable {s : (B.q i).Pixel}

/-- Resolve an ideal on a carrier into dense and empty cases. -/
lemma split_ideal [FloorAPI R.k] [ChartedAPI R.k] (I : QIdeal s.space)
    (a : s.gd.KeepsIdeal I) (b : I.FG) :
    Later i (fun j f =>
      ∃ r : (B.q j).Receipt, ∃ t,
        ∃ h : t ≤ f.pixel s, ∃ k : r.pixel ≤ f.pixel s,
          t ⊔ r.pixel = f.pixel s ∧
          I.pull (f.toSpace k) = ⊥ ∧
          I.pull (f.toSpace h) = r.ideal.pull t.inc ∧
          (r.stamp.pull t.map).stamp.Air t.gd) := by
  refine (later_lift s I a b).mono ?_
  rintro j f ⟨r,k,l⟩
  have g := B.floor j
  let t := g.strip (f.pixel s) r.pixel
  have gt := g.pixel t
  refine ⟨r,t,g.strip_le ..,k,
    by simpa [inf_eq_right.mpr k] using g.strip_cover (f.pixel s) r.pixel, ?_, (l _).symm, ?_⟩
  · rw [← l k]
    exact QIdeal.bot_vanishing r.pixel.reduced (by
      rw [QIdeal.vanishing_pull]; exact r.pixel.mem)
  · refine ⟨gt.chart,gt.airy,?_, EStamp.invariant _⟩
    change Dense (r.ideal.pull t.inc).good
    rw [QIdeal.good_pull]
    exact g.strip_dense _ _


omit [B.Rich] in
lemma receipt_value (r : (B.q i).Receipt) :
    (B.q i).value s (-(B.q i).desk.v r.d) = EPicR.cls (r.stamp.pull s.map).L := by
  change EPicR.pull _ ((B.q i).H _) = _
  rw [r.wt]; simp [EStamp.pull]

lemma append [FloorAPI R.k] [ChartedAPI R.k] [StampAPI] (w : EStamp s.gd)
    (m : EPicR.cls w.L ∈ measured i s)
    (x : Run i s.set)
    (z : ∀ j (f : B.Move i j) (t) (h : t ≤ f.pixel s),
      w.stamp.ideal.pull (f.toSpace h) = ⊥ → f.read h x = 0) :
    price i s (EPicR.cls w.L) * x = 0 := by
  apply zero_of_later
  refine (split_ideal (s := s) _ w.invariant w.stamp.fg).mono ?_
  rintro j f ⟨r,t,h,k,c,e,d,a⟩
  have zx := z j f r.pixel k e
  apply f.read_cover c
  · have p : (B.q j).value t (-(B.q j).desk.v r.d) =
          EPicR.pull (f.toGD h) (EPicR.cls w.L) := by
      rw [receipt_value,EPicR.pull_cls]
      let w' := w.pull (f.toGD h)
      have iso : w'.L.sheaf ≅ _ := EStamp.iso a d
      exact congrArg RealCoeff.of (ELine.cls_eq iso.symm)
    rw [map_mul,f.read_price h m,← p,price_value,map_neg,neg_mul (runDeriv j t.set _) _]
    rw [f.read_factor h k zx r.d,neg_zero]
    rw [r.pixel_set]
    exact Set.inter_subset_right
  · rw [map_mul,zx,mul_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion
