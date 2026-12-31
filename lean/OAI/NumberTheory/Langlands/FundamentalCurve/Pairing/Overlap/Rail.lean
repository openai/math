module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Rider
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Meter.Overlap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Component.FormLattice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Costs between forms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open ArithmeticIntersections Arith
open scoped Ac
variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k} {R : Arith}

/-- Interpretation with pole accounting. -/
structure Rail (W : Wires A k) (R : Arith) extends Rider W R where
  reads : toRider.Reads

namespace Rail
variable (r : Rail W R) {X Y Z : W.C}

/-- Component of forms. -/
abbrev Page (X : W.C) := (r.form X).Component

def base (X : W.C) : r.Page X := (r.form X).base

def meter (X : W.C) : Meter (r.Page X) where
  d := Form.Component.deg
  mono _ _ h := Form.deg_mono h
  add := Form.Component.deg_sup_add_deg_inf

def price (f : Mor X Y) (x : r.Page X) (y : r.Page Y) : ENNReal :=
  x.val.pole y.val (r.gen.map f)

def cost (f : Mor X Y) (x : r.Page X) (y : r.Page Y) : ℝ := (r.price f x y).toReal

lemma price_seq (f : Mor X Y) (g : Mor Y Z)
    (x : r.Page X) (y : r.Page Y) (z : r.Page Z) :
    r.price (f ≫ₐ g) x z ≤ r.price f x y + r.price g y z := by
  unfold price
  rw [AF.map_seq]
  exact Form.pole_seq ..

lemma aid_finite (x y : r.Page X) : r.price (aid X) x y < ⊤ := by
  rw [price, AF.map_aid]
  exact Form.edist_lt_top.mp (x.edist_val_lt y)

lemma finite {f : Mor X Y} (hf : W.score.rat f)
    (x : r.Page X) (y : r.Page Y) : r.price f x y < ⊤ := by
  have core : r.price f (r.base _) (r.base _) < ⊤ :=
    (r.reads hf).trans_lt ENNReal.ofReal_lt_top
  rw [← Mor.aid_seq f, ← Mor.seq_aid f]
  refine lt_of_le_of_lt (r.price_seq _ _ x (r.base _) y)
    (ENNReal.add_lt_top.mpr ⟨r.aid_finite ..,?_⟩)
  exact lt_of_le_of_lt (r.price_seq _ _ _ (r.base _) _)
    (ENNReal.add_lt_top.mpr ⟨core, r.aid_finite ..⟩)

lemma seq {f : Mor X Y} {g : Mor Y Z}
    (hf : W.score.rat f) (hg : W.score.rat g)
    (x : r.Page X) (y : r.Page Y) (z : r.Page Z) :
    r.cost (f ≫ₐ g) x z ≤ r.cost f x y + r.cost g y z := by
  have h₁ := r.finite hf x y
  have h₂ := r.finite hg y z
  unfold cost
  rw [← ENNReal.toReal_add h₁.ne h₂.ne]
  exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨h₁,h₂⟩).ne (r.price_seq ..)

lemma aid_cost (x y : r.Page X) : r.cost (aid X) x y = (r.meter X).gain y x := by
  rw [cost, price, AF.map_aid, ← x.gap_eq, gap_eq, sup_comm]; rfl

lemma nonneg (f : Mor X Y) (x : r.Page X) (y : r.Page Y) :
    0 ≤ r.cost f x y := ENNReal.toReal_nonneg

lemma base_cost [W.Laws] {f : Mor X Y} (hf : W.score.rat f) :
    r.cost f (r.base X) (r.base Y) = W.score.height f :=
  (congrArg ENNReal.toReal (r.reads hf)).trans
    (ENNReal.toReal_ofReal (W.score.height_nonneg hf))

end Rail
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
