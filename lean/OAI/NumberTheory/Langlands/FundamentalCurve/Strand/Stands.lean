module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Deep
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Lens
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Wind
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalBounds

/-!
# Intermediate certification of the cell places

The key ingredient will be the availability of gauges with specified
minimum displacement, also after translating. Tested for cells contained
in a translate of a given cell.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}


variable (p : Set L.Pt → B.R.Place)

/-- Translated gauges deep for subcells. -/
def Imprints (V : Set L.Pt) (s : ℝ) (f : Gauge L.H) : Prop :=
  ∀ (z : L.Z) (U), Cell U → U ⊆ (z • ·) ⁻¹' V →
    Gauge.Deep ((realizer L).c ((gust z).c f.U.quot)) f.B.rank (p U) (z.scale * s)

def Cheap (V : Set L.Pt) : Prop :=
  ∀ (s ε : ℝ), 0 < s → 0 < ε →
    ∃ f : Gauge L.H, f.mass ≤ s * (p V).weight + ε ∧ Imprints p V s f

structure Stand : Prop where
  compact (x : L.CompactPt) : p (track x.pt) = B.compact x.label
  weight {V} : Cell V → ENNReal.ofReal (p V).weight = eta L V
  cheap {V} : Cell V → Cheap p V

structure Stage : Prop extends Stand p where
  lights {V} : Cell V → ∃ A : Lens L (p V), A.Fits V

variable {p} {V : Set L.Pt} {f : Gauge L.H} {s : ℝ}

section

variable [Wind L] [SlopeTensor B.R]

lemma Imprints.deep (h : Imprints p V s f) {U} (c : Cell U) (k : U ⊆ V) :
    Gauge.Deep ((realizer L).c f.U.quot) f.B.rank (p U) s := by
  have t := h 1 U c (fun x hx => by simpa using k hx)
  rw [TimeGroup.scale_one, one_mul] at t
  exact t.iso ((realizer L).c.iso (gust_one _).some)

lemma Imprints.below (h : Imprints p V s f) {g} (a : Gauge.Sent (realizer L).c f g)
    (hs : 0 ≤ s) {U} (c : Cell U) (k : U ⊆ V) :
    g.Below (.ofIdeal ((p U).lock s)) :=
  (g.below_lock_iff hs).mpr (a.deep_iff.mpr (h.deep c k))

lemma Imprints.delta (h : Imprints p V s f) {g} (a : Gauge.Sent (realizer L).c f g)
    (hs : 0 ≤ s) (c : Cell V) :
    g.delta (.ofIdeal ((p V).lock s)) = f.mass - s * (p V).weight := by
  rw [(h.below a hs c Subset.rfl).delta, (fare_realizer L).mass a,
    Gauge.ideal_mass, Place.mass_lock _ hs, one_mul]

lemma Cheap.nest (h : Cheap p V) (c : Cell V) (hs : 0 < s) {U} (u : Cell U) (k : U ⊆ V) :
    (p V).lock s ≤ (p U).lock s := by
  rw [← Gauge.below_ideals, Gauge.below_iff_gap]
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨f,a,b⟩ := h s ε hs he
  obtain ⟨g,t⟩ := (fare_realizer L).sends f
  apply (Gauge.gap_triangle _ g _).trans
  rw [(b.below t hs.le u k).gap, add_zero, zero_add]
  apply (Gauge.gap_le_delta ..).trans
  rw [Gauge.delta_comm, b.delta t hs.le c]
  linarith

variable [EvalPointKit B.R] [HaveSpectrum] [B.Valid] [T.Valid]

lemma Cheap.lens (h : Cheap p V) (c : Cell V) : Nonempty (Lens L (p V)) := by
  have t : IsTangent (realizer L).toTMap (fun e : (p V).Eval => L.tangent e) :=
    isTangent_restrict (realizer L).toMap _
  obtain ⟨f,_,b⟩ := h 1 1 one_pos one_pos
  have ng (e : (p V).Eval) : ¬ (L.tangent e).IsGeneric := by
    intro x
    have l := b.deep c Subset.rfl e
    have a := (e.trace_bounds ((realizer L).c f.U.quot) zero_le_one).2
    rw [← t, x, IsTorsion.rk_eq] at a
    linarith [f.pos]
  let y := fun e => (⟨L.tangent e, ng e⟩ : L.Pt)
  have cy : Continuous y :=
    WireSys.SubRightAct.Pt.embedding.isEmbedding.continuous_iff.mpr
      (t.continuous fun e => L.structured.maximal (y e))
  exact ⟨⟨y,cy,t⟩⟩

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
