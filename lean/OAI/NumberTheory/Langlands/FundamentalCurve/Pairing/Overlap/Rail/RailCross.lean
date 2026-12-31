module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Rail
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Cross.CrossTensor

/-! # Disjoint wires give covering parts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open ArithmeticIntersections Arith
open scoped Ac
variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k} {R : Arith}

namespace Rail
variable (r : Rail W R) {X Y : W.C}

def Covers (f g : Mor X X) : Prop :=
  Cross (r.form X) (r.gen.map f) (r.gen.map g)

lemma bundle_rat (U : Frame (r.gen X)) (h : U.bundle.form = r.form X)
    {f : Mor X X} (hf : W.score.rat f) :
    U.bundle.Rat U.bundle (r.gen.map f) := by
  have fin : (r.form X).pole (r.form X) (r.gen.map f) < ⊤ :=
    r.finite hf (r.base _) (r.base _)
  rw [← h, Form.pole_lt_top, Bundle.bip_form,Bundle.rational_form] at fin
  exact fin

lemma covers (ht : r.Tensorial)
    {f : Mor X X} {g : Mor Y Y}
    (hf : W.score.rat f) (hg : W.score.rat g)
    (sep : r.Foreign f g) : r.Covers (f ▷ₐ Y) (X ◁ₐ g) := by
  obtain ⟨U,V,hu,hv,hz⟩ := sep
  obtain ⟨i,hi,hm⟩ := ht X Y
  have cross : Cross ((r.form X).tensor (r.form Y))
      (r.gen.map f ▷ₐ r.gen Y) (r.gen X ◁ₐ r.gen.map g) := by
    rw [← hu,← hv]
    exact Cross.tensor (r.bundle_rat U hu hf) (r.bundle_rat V hv hg) hz
  have e := hm f (aid _)
  have e' := hm (aid _) g
  rw [AF.map_aid] at e e'
  rw [Covers, ← hi]
  exact cross.reframe i e e'

end Rail
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
