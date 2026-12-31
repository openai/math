module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.SharpSplit

/-! # Sharpness criterion on a tensor -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open Filter Topology
open scoped Ac
open Shadow Wires
variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {P : Pool W.Live} {d : Model k P} {F : W.Frame d} {s : Scores A d.R}

/-- Sharpness after placing a pair of automorphisms on separate factors. -/
def SharpTensor {X Y : W.C} (f : IsoA X X) (g : IsoA Y Y) : Prop :=
  ∀ a : Dyad (X ⊗ₒ Y), a.x = f.tensor (.refl _) →
    a.y = (IsoA.refl _).tensor g → a.Sharp

lemma apart_of_tensor [W.Laws] (h : F.Good s) (hw : Hereditary W)
    (w v : P.Word) (hd : Disjoint w.rows v.rows)
    (f : IsoA w.obj w.obj) (g : IsoA v.obj v.obj)
    (rf : W.score.rat f.hom) (rg : W.score.rat g.hom)
    (hs : SharpTensor f g)
    {x y : d.Rˣ} (hx : F.put w f.hom = x) (hy : F.put v g.hom = y) :
    F.Apart s x y := by
  refine ⟨_, sharp_relation h hw, ?_⟩
  let t := w.pair v hd
  let x' : IsoA t.obj t.obj := f.tensor (.refl _)
  let y' : IsoA t.obj t.obj := (IsoA.refl _).tensor g
  have ax : F.put t x'.hom = F.put w f.hom := by
    change F.put (w.pair v hd) (f.hom ⊗ₐ aid v.obj) = _
    rw [h.pair, h.aid, mul_one]
  have ay : F.put t y'.hom = F.put v g.hom := by
    change F.put (w.pair v hd) (aid w.obj ⊗ₐ g.hom) = _
    rw [h.pair, h.aid, one_mul]
  let a : Dyad t.obj := ⟨x',y',by
    rw [← (h.pres t).rat_iff, ax, (h.pres w).rat_iff]; exact rf, by
    rw [← (h.pres t).rat_iff, ay, (h.pres v).rat_iff]; exact rg, by
    apply h.inj
    rw [h.seq, h.seq, ax, ay]
    exact (d.commute (h.mem w _) (h.mem v _) hd).eq.symm⟩
  exact (a.sharp_put h (ax.trans hx) (ay.trans hy)).mpr (hs a rfl rfl)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
