module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Swing
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tax

/-!
# Scroll (escrow) rules and primitive bounds
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Rule
namespace Arc
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d : Machine D.P} {E F G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {c p : Loom D.P m.A} {w u : c.pos → Portion M}

def hold (D : Arc M N) (m : Machine D.P) (c : Loom D.P m.A) (E : N) :
    Rule m (E ⊗ₒ cash c) :=
  fun n i => sail (D.S.link n (shiftL i.a c)) E

def scroll (D : Arc M N) {m : Machine D.P} (c : Loom D.P m.A) (w : c.pos → Portion M) (T : Rule m E) :
    Rule m (E ⊗ₒ cash c) :=
  fun n i => pledge (D.S.link n (shiftL i.a c)) (D.L.batch c w).map (T n i)

lemma formula_hold (D : Arc M N) (m : Machine D.P) (c : Loom D.P m.A) (E) :
    D.Formula (D.hold m c E) :=
  Template.push (Template.amplify (Template.link D.scene m c) ⊤) (tBraid (cash c) E).hom

lemma scroll_formula (ht : D.Formula T) (c : Loom D.P m.A) (w) :
    D.Formula (D.scroll c w T) :=
  Template.sortLo (D.formula_hold ..) (Template.amplify ht ⊤) (E ◁ₐ (D.L.batch c w).map)

def Frugal (D : Arc M N) (m : Machine D.P) (X : M.Sq m.A.pos) (c : Loom D.P m.A)
    (u : c.pos → Portion M) (η : ℝ) :=
  ∀ {n} (i : m.Emb n), D.At i X →
    D.L.defect D.S n (shiftL i.a c) u ≤ D.S.total n * η

def paylen (D : Arc M N) (c : Loom D.P A) (w) :=
  len N (D.L.batch c w).code

def Factors (D : Arc M N) (c : Loom D.P A) (w u) :=
  ∃ f, (D.L.batch c w).map ≫ₐ f = (D.L.batch c u).map

variable {i : m.Emb n}
lemma At.pos (hi : D.At i X) : 0 < D.S.total n := D.jewel.positive hi.green

variable [SurfaceTheorem]

lemma At.measure (hi : D.At i X) (hx : D.Legal m X) (ht : D.Formula T) :
    rk (T n i) = D.S.total n * D.mass T X := by
  rw [hi.weight hx ht, Rule.weight, mul_div_cancel₀ _ hi.pos.ne']

lemma At.gauge (hi : D.At i X) (hx : D.Legal m X) (ht : D.Formula T) (hu : D.Formula U) :
    gap (T n i) (U n i) = D.S.total n * D.short T U X := by
  rw [Arc.short,mul_sub,← hi.measure hx ht,← hi.measure hx (Template.inf ht hu)]; rfl

lemma Legal.mass_hold (hx : D.Legal m X) (c : Loom D.P m.A) (E : N) :
    D.mass (D.hold m c E) X = D.L.fare c X * len N E := by
  obtain ⟨_,i,hi⟩ := hx.exists_at
  rw [hi.weight hx (D.formula_hold ..),weight,hold,Wings.sail_rank,Scene.rk_link,
    D.total_take _ _ hi.green,hi.cov,mul_assoc,mul_div_cancel_left₀ _ hi.pos.ne']

lemma Legal.short_scroll (hx : D.Legal m X) (ht : D.Formula T) (hu : D.Formula U)
    (c : Loom D.P m.A) (w) :
    D.short (D.scroll c w T) (D.scroll c w U) X ≤ D.short T U X * D.paylen c w := by
  obtain ⟨_,i,hi⟩ := hx.exists_at
  apply le_of_mul_le_mul_left _ hi.pos
  rw [← hi.gauge hx (scroll_formula ht ..) (scroll_formula hu ..),
    ← mul_assoc, ← hi.gauge hx ht hu]
  exact pledge.gap_le ..

lemma Frugal.bound {η} (h : D.Frugal m X c u η) (e : D.Factors c w u)
    (hx : D.Legal m X) (ht : D.Formula T) :
    D.mass (D.scroll c w T) X ≤ D.mass T X * D.paylen c u + η * len N E := by
  obtain ⟨n,i,hi⟩ := hx.exists_at
  apply le_of_mul_le_mul_left _ hi.pos
  rw [← hi.measure hx (scroll_formula ht ..), mul_add, ← mul_assoc, ← hi.measure hx ht,
    ← mul_assoc]
  exact (pledge.bound _ _ _ e).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (h i hi) ((len N).nonneg E)))

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
