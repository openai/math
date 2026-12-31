module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Desk
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Extend

/-!
Toll as price tax
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m n d : Machine D.P} {E F G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}

namespace Arc

def short (D : Arc M N) {m : Machine D.P} (T U : Rule m E) (X : M.Sq m.A.pos) :=
  D.mass T X - D.mass (T ⊓ U) X

variable [SurfaceTheorem]

lemma At.rank {i : m.Emb n} (hi : D.At i X) (hx : D.Legal m X) (ht : D.Formula T) :
    rk (T n i) = D.mass T X * D.S.total n := by
  rw [hi.weight hx ht,Rule.weight,div_mul_cancel₀ _ (D.jewel.positive hi.green).ne']

lemma At.short {i : m.Emb n} (hi : D.At i X) (hx : D.Legal m X)
    (ht : D.Formula T) (hu : D.Formula U) :
    gap (T n i) (U n i) = D.short T U X * D.S.total n := by
  rw [gap, Arc.short, sub_mul, ← hi.rank hx ht, ← hi.rank hx (ht.inf hu)]
  rfl

lemma Legal.short_extend {i : m.Emb n} (hi : D.Free i) {Y} (hy : D.Legal n Y)
    (ht : D.Formula T) (hu : D.Formula U) :
    D.short (T.extend i) (U.extend i) Y = D.short T U (Y.submatrix i.a i.a) :=
  congrArg₂ _ (hy.mass_extend hi ht) (hy.mass_extend hi (ht.inf hu))

end Arc

namespace Voice

def tax (V : Voice D) (X : M.Sq m.A.pos) (z : M.Rect m.A.pos Unit)
    (t s : ℝ) (T : Rule m E) :=
  t * D.mass T X - V.price X z t (levy t s T)

structure Teller (V : Voice D) (X : M.Sq m.A.pos) (z : M.Rect m.A.pos Unit)
    (i : m.Emb n) (a : Desk V n) : Prop where
  atX : D.At i X
  fee {E : N} (t s : ℝ) {T : Rule m E} : D.Formula T →
    a.fee t s (T n i) = V.tax X z t s T * D.S.total n

namespace Regulated
variable [SurfaceTheorem] [PriceTheorem] (v : V.Regulated)

lemma fit {p : V.Air A} (hp : V.live p = true) {Y} (hy : D.Legal (m.plus A) Y)
    {i : (m.plus A).Emb n} (hi : D.At i Y) :
    V.Teller Y.toBlocks₁₁ (Y.toBlocks₁₂ * V.col p) ((Machine.Emb.plus _ _).trans i)
      ⟨v,hi.green,_,p,hp,(sndA ..).trans i.a⟩ where
  atX := hi.restrict (D.free_plus ..)
  fee := by
    intro E t s T ht
    have h : D.At ((Machine.Emb.plus _ _).trans i) Y.toBlocks₁₁ :=
      hi.restrict (D.free_plus ..)
    rw [Desk.fee, h.rank hy.plus_left ht, tax,
      v.toAudible.rules.consistent _ p t i (uses_levy ht t s) hy hi,
      sub_mul,mul_assoc]
    rfl

include v

lemma teller (hx : D.Legal m X) (z) :
    ∃ (n : Machine D.P) (i : m.Emb n) (a : Desk V n), V.Teller X z i a := by
  obtain ⟨p,hp,e⟩ := v.key
  obtain ⟨w,h,n,i,hi⟩ := Audible.quote_exists hx z
  have t := v.fit hp h hi
  rw [e,M.mul_eye] at t
  exact ⟨_,_,_,t⟩

lemma tax_nonneg (hx : D.Legal m X) (z) (ht : D.Formula T) {r s} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ V.tax X z r s T := by
  obtain ⟨n,i,a,h⟩ := v.teller hx z
  apply (mul_le_mul_iff_left₀ (D.jewel.positive h.atX.green)).mp
  rw [zero_mul, ← h.fee _ _ ht]
  exact a.nonneg (ht.le ..) hr hs

lemma tax_lip (hx : D.Legal m X) (z) (ht : D.Formula T) (hu : D.Formula U)
    {r s} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    V.tax X z r s T ≤ V.tax X z r s U + (r * D.short T U X + s * D.short U T X) := by
  obtain ⟨n,i,a,h⟩ := v.teller hx z
  apply (mul_le_mul_iff_left₀ (D.jewel.positive h.atX.green)).mp
  rw [← h.fee _ _ ht,add_mul,← h.fee _ _ hu,add_mul,mul_assoc,mul_assoc s,
    ← h.atX.short hx ht hu, ← h.atX.short hx hu ht]
  exact a.lip (ht.le ..) (hu.le ..) hr hs

lemma tax_extend {i : m.Emb n} (hi : D.Free i) {Y} (h : D.Legal n Y)
    (ht : D.Formula T) (z t s) :
    V.tax Y z t s (T.extend i) =
      V.tax (Y.submatrix i.a i.a) (z.submatrix i.a id) t s T := by
  rw [tax,tax,h.mass_extend hi ht,
    ← v.toAudible.price_extend hi h z t _ (uses_levy ht t s)]; rfl

lemma tax_amp (hx : D.Legal m X) (ht : D.Formula T) (z t s) (F : N) :
    V.tax X z t s (T.amplify (⊤ : Sb F)) = V.tax X z t s T * len N F := by
  obtain ⟨n,i,a,h⟩ := v.teller hx z
  apply mul_right_cancel₀ (D.jewel.positive h.atX.green).ne'
  rw [← h.fee _ _ (ht.amplify _), mul_right_comm, ← h.fee _ _ ht]
  exact a.amp (ht.le ..) ..

lemma tax_exchange (hx : D.Legal m X) (ht : D.Formula T) (f : Mor E F)
    {W} (hw : D.Formula W) (z) {t s} (p : 0 ≤ t+s) :
    V.tax X z t s (Rule.sortLo f T W) + V.tax X z t s (Rule.sortHi f T W) ≤
      V.tax X z t s T + V.tax X z t s W := by
  obtain ⟨n,i,a,h⟩ := v.teller hx z
  apply (mul_le_mul_iff_left₀ (D.jewel.positive h.atX.green)).mp
  rw [add_mul,add_mul, ← h.fee _ _ ht,← h.fee _ _ hw,← h.fee _ _ (ht.sortLo hw f),
    ← h.fee _ _ (ht.sortHi hw f)]
  exact a.exchange (ht.le ..) (hw.le ..) p f

end Regulated

/-- A scale under which all tax rates rescale. -/
structure Rate (V : Voice D) (r : ℝ) (u : M.Mat) : Prop where
  unit : u * star u = 1
  scale {m : Machine D.P} {E : N} {T : Rule m E} {X} :
    D.Legal m X → D.Formula T → ∀ z t s,
      V.tax X (Real.sqrt r • (z * M.twin u)) (r*t) (r*s) T = r * V.tax X z t s T

open scoped NNReal
lemma Regulated.rate (v : V.Regulated) {r : ℝ} (hr : 0 < r) : ∃ u, V.Rate r u := by
  let c : ℝ≥0 := ⟨r,hr.le⟩
  obtain ⟨u,hu,h⟩ := v.scale c hr
  refine ⟨u,hu,?_⟩
  intro m E T X hx ht z t s
  have e : levy (r*t) (r*s) T = (levy t s T).rescale c := by
    rw [levy, levy, ← mul_add, Real.toNNReal_mul hr.le,
      show r.toNNReal = c from NNReal.eq (Real.coe_toNNReal _ hr.le)]
    rfl
  change V.tax X (Real.sqrt c • _) (c*t) _ T = c * _
  change levy (c*t) _ _ = _ at e
  rw [tax,tax,e,h hx z t _ (uses_levy ht t s), mul_sub,mul_assoc]

end Voice

lemma WindowPane.Licensed.tax
    {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {g : Gallery D} {ι : Type} [Fintype ι] {P : WindowPane g ι E L}
    {x φ} (h : P.Licensed V x φ)
    (b : Book g ι m) (ht : D.Formula T) (t s) :
    V.tax b.X (b.aim * M.col x) t s T = toll φ t s (P.view b T) := by
  rw [Voice.tax,toll,P.rk_view b ht,← h.price _ _ _ (uses_levy ht t s)]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
