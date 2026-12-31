module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.PrismModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadDeficit
import OAI.NumberTheory.Langlands.RectReads
import OAI.NumberTheory.Langlands.Prism.LossDiamond

/-!
# ReadDeficit via prism models

Also abstract reading of prism deficit (for instance at rebased prisms).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open MeasureTheory

variable {Z Z' : Type} [Lattice Z] [Ranked Z] [BT Z] [RankCC Z] {o : Z}
    [Lattice Z'] [Ranked Z'] [BT Z'] [RankCC Z'] {o' : Z'}
    {Ω : Type} [Preorder Ω] [MeasurableSpace Ω]

lemma _root_.OAI.NumberTheory.Langlands.RectReader.prism_deficit
    {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    (P : Prism L o) (Q : Prism M o') {r : RectReader Ω L M} {d : PosReal}
    (r' : RectReader Ω (BTWin o d) (BTWin o' d))
    (hl : r'.law = r.law)
    (ha : ∀ a {s}, UpperEvent s → r'.rect (P.rect d a) s ≤ Q.rect d (r.rect a s))
    {ι : Type*} [Countable ι] {f : Ω → ι → L} {y : ι → M}
    (hr : ∀ i, r.Reads (fun ω => f ω i) (y i)) :
    Integrable (fun ω => P.deficit d (f ω)) r.law ∧
    Q.deficit d y = ∫ ω, P.deficit d (f ω) ∂r.law := by
  have h₁ := RectReader.reads_iSup hr
  have h₂ : r'.Reads (fun ω => P.added d (f ω)) (Q.added d y) :=
    RectReader.reads_iSup fun i =>
      (hr i).map r' _ _ 1 (P.rect_mono d) (Q.rect_mono d) hl
        (by simp [P.rk_rect]) (by simp [Q.rk_rect]) ha
  have hi := h₂.integrable
  rw [hl] at hi
  refine ⟨(h₁.integrable.sub hi).const_mul _, ?_⟩
  unfold Prism.deficit
  rw [integral_const_mul, integral_sub h₁.integrable hi, h₁.rk_eq, h₂.rk_eq, hl]

lemma readDeficit_of_prism
    {R : Arith} [R.Coherent] {v : R.Place} {s : Specialization v} {len : R.C → ℝ}
    {X Y : R.Bundle} {G : Grid Ω Y.Cut}
    {P : Prism X.Cut o} {Q : Prism (X.tensor Y).Cut o'}
    (hP : s.PrismModel len X P) (hQ : s.PrismModel len (X.tensor Y) Q)
    (h : ∀ d, ∃ r' : RectReader Ω (BTWin o d) (BTWin o' d),
      r'.law = G.law ∧
      ∀ a {s}, UpperEvent s →
        r'.rect (P.rect d a) s ≤ Q.rect d ((X.reader Y G).rect a s)) :
    s.ReadDeficit len X Y G := by
  intro d ι _ f y hr
  obtain ⟨r', hl, ha⟩ := h d
  simp only [hP.deficit, hQ.deficit]
  exact RectReader.prism_deficit P Q r' hl ha hr

section

variable {R : Arith} [R.Coherent] {v : R.Place}
    (s : Specialization v) (len : R.C → ℝ) (X : R.Bundle)

/-- Zero excess at every width. -/
def NoOverlap (x y : X.Cut) : Prop :=
  ∀ d : PosReal, len (s.sp 0 d X x ⊓ s.sp 0 d X y).obj = d * rk (x ⊓ y)

variable {s len X}

omit [R.Coherent] in
lemma NoOverlap.symm {x y : X.Cut} (h : s.NoOverlap len X x y) :
    s.NoOverlap len X y x :=
  fun d => by rw [inf_comm, inf_comm y, h d]

omit [RankCC Z] in
lemma PrismModel.noOverlap {P : Prism X.Cut o} (h : s.PrismModel len X P) (x y) :
    s.NoOverlap len X x y ↔ ∀ d, P.overlap d x y = 0 := by
  simp only [NoOverlap, ← h.overlap, sub_eq_zero]

lemma Prismatic.noOverlap_of_le (hs : s.Prismatic len) {x y : X.Cut} (h : x ≤ y) :
    s.NoOverlap len X x y := by
  obtain ⟨_,_,_,_,_,_,P,m⟩ := hs X
  exact (m.noOverlap ..).mpr (P.overlap_of_le h)

private lemma noOverlap_duo (hs : s.Prismatic len) (x y : X.Cut) :
    s.NoOverlap len X x y ↔ ∀ d, s.deficitAt len d X (Prism.duo x y) = 0 := by
  obtain ⟨_,_,_,_,_,_,P,m⟩ := hs X
  simp only [m.noOverlap, m.deficit, P.deficit_duo]

lemma ReadDeficit.noOverlap {Y : R.Bundle} {G : Grid Ω Y.Cut}
    (h : s.ReadDeficit len X Y G) (hs : s.Prismatic len)
    {f g : Ω → X.Cut} {x y}
    (hf : (X.reader Y G).Reads f x) (hg : (X.reader Y G).Reads g y)
    (hz : ∀ᵐ ω ∂G.law, s.NoOverlap len X (f ω) (g ω)) :
    s.NoOverlap len (X.tensor Y) x y := by
  have hr (i) : (X.reader Y G).Reads
      (fun ω => Prism.duo (f ω) (g ω) i) (Prism.duo x y i) := by
    cases i
    · exact hg
    · exact hf
  refine (noOverlap_duo hs ..).mpr fun d => ?_
  rw [(h d hr).2]
  exact integral_eq_zero_of_ae (hz.mono fun _ hw => (noOverlap_duo hs ..).mp hw d)

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
