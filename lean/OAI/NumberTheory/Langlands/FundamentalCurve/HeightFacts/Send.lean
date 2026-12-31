module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts.Signal
public import OAI.NumberTheory.Langlands.ED.Section.Geo.Horizon.Daylight
import OAI.NumberTheory.Langlands.ED.Horizontal

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts

open scoped Ac InnerProductSpace
open AG ED ArithmeticIntersections
open Division Section Section.Geo

variable [Curve] [OriginData] [LineData] [Division] [Realize]
variable [ClearNight]
attribute [local instance] ClearNight.panes
variable {R : Arith} {s : Scalar R}
variable {d e : Type} [Fintype d] [Fintype e]


open LineData

private def unit (F : Assignment d R.B) :
    IsoA (F (trivialLine d)) (lines F 0) :=
  F.iso (QC.unit_isLine _).isBundle (vb_line _) (iso (unitIso d))

private def rise (F : Assignment d R.B) (x : d → GaussRat) :
    IsoA (F (markLine x)) (lines F (Width.sq x)) :=
  F.iso (theta.isLine.isBundle.pull _) (vb_line _) (iso (evalIso x))

variable {F : Assignment d R.B} {G : Assignment e R.B}
variable (a : EllipticEquivalence d s.target)

namespace BundleFamily

include a in
lemma lines_family (f : BundleFamily s F) : Family s (lines F) where
  pencil := a.lines_pencil f.toElliptic
  pos := (brank_iso (unit F)) ▸ f.pos

include a in
lemma prolonged {X : Diagram d R.B} (x : Family s X) :
    ∃ F, BundleFamily s F ∧ X.IsoOn (lines F) Set.univ := by
  obtain ⟨F,f,i⟩ := a.essential x.pencil
  refine ⟨F,⟨f,?_⟩,i⟩
  rw [brank_iso (unit F),← brank_iso (i.app (Set.mem_univ (0 : Width d))).some]
  exact x.pos

include a in
lemma mark [PencilExtension.{0}] (v : s.Valid) (f : BundleFamily s F)
    (x : d → GaussRat) :
    brank (F (markLine x)) = brank (F (trivialLine d)) ∧ Q F x = q (lines F) x := by
  have b : s.Family Set.univ (lines F) := ⟨v,.univ,(f.lines_family a).pencil⟩
  rw [Q, q, bdeg_iso (unit F), bdeg_iso (rise F x),
    brank_iso (unit F), brank_iso (rise F x), b.brank_apply (Width.sq x), sub_div]
  exact ⟨rfl,rfl⟩

variable (b : EllipticEquivalence e s.target)
  (z : EllipticEquivalence (d ⊕ e) s.target)

include a b z in
lemma product {H} (f : BundleFamily s F) (g : BundleFamily s G)
    (h : BundleProduct s F G H) :
    BundleFamily s H ∧ Product s (lines F) (lines G) (lines H) := by
  obtain ⟨p⟩ := h.natural
  let w := (skyNoon d e).restrict p
  have t : BundleFamily s H := by
    refine ⟨h.toElliptic,?_⟩
    rw [brank_iso (unit H),brank_iso (w.isoAt (Set.mem_univ _) (Set.mem_univ _)
      Width.sum_zero_zero.symm)]
    change 0 < brank (lines F 0 ⊗ₒ lines G 0)
    rw [brank_tensor]
    exact mul_pos (f.lines_family a).pos (g.lines_family b).pos
  exact ⟨t,t.lines_family z,⟨w⟩⟩

include a b z in
lemma exists_product [PencilExtension.{0}] [Laws]
    (t : s.target.Effective) (f : BundleFamily s F) (g : BundleFamily s G) :
    ∃ H, BundleProduct s F G H := by
  obtain ⟨H,h,n⟩ := Horizon.daybreak (skyNoon d e) a b z t
    s.preservesTensor f.toElliptic g.toElliptic
  exact ⟨H,h,n⟩

end BundleFamily

variable [R.NeutralTensor] {U : R.wires.Sub} {c : Bool}

theorem Hilbert.signal [PencilExtension.{0}] [Laws]
    (h : Hilbert U s c)
    (k : ∀ d : Type, [Fintype d] → EllipticEquivalence d (U.scalar s c).target) :
    Signal U s c where
  equivalence := k
  restrict := BundleFamily.lines_family (k _)
  prolong := BundleFamily.prolonged (k _)
  product := BundleFamily.exists_product (k _) (k _) (k _) h.effective
  restrict_product := BundleFamily.product (k _) (k _) (k _)
  mark := BundleFamily.mark (k _) h.scalar
  dense := by
    apply h.dense.mono
    rintro _ ⟨X,x,rfl⟩
    obtain ⟨F,f,i⟩ := BundleFamily.prolonged (k _) x
    exact ⟨F,f,h.iso x (f.lines_family (k _)) i 1⟩
  pairing f g p x y := by
    obtain ⟨l,o⟩ := f.product (k _) (k _) (k _) g p
    rw [(l.mark (k _) h.scalar _).2,(f.mark (k _) h.scalar _).2,(g.mark (k _) h.scalar _).2]
    exact h.pairing (f.lines_family (k _)) (g.lines_family (k _)) o x y
  defect f p x := by
    obtain ⟨l,o⟩ := f.product (k _) (k _) (k _) f p
    rw [(l.mark (k _) h.scalar _).2,(f.mark (k _) h.scalar _).2]
    exact h.defect (f.lines_family (k _)) o x

theorem Hilbert.signal_of_geometry [PencilExtension.{0}] [Laws] [FiberLaw] [GeometryLaw]
    (h : Hilbert U s c) : Signal U s c :=
  h.signal fun _ _ => ellipticEquivalence h.effective

end OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts
