module

public import OAI.NumberTheory.Langlands.HeightActionAPI
public import OAI.NumberTheory.Langlands.WireSys.Sub.IsInclusion.Inclusion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UniqueContinuous

/-!
# Identification of families after two base changes

On a horizontal arithmetic, it is enough to compare the images of generic
cuts on wires. This also shows that changing horizontal system by an inclusion
does not change vectors (in the ambient).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open ED ArithmeticIntersections Arith
open scoped Ac

variable {C : Ac} [Tensor C] {R S U : Arith}
variable {F : TFun C R.B} {G : TFun C S.B} {H : TFun C U.B}

namespace ArithmeticIntersections.Arith

/-- Purely multiplicative effect on degrees. -/
def BasedTMap.LinearDegree (m : BasedTMap F G) : Prop := ∃ a, m.Affine a 0

theorem BasedMap.linearDegree (m : BasedMap F G) : m.LinearDegree := by
  refine ⟨1, fun X => ?_⟩
  simpa only [one_mul, zero_mul, add_zero] using m.deg_eq X

theorem BasedTMap.LinearDegree.seq {m : BasedTMap F G} {n : BasedTMap G H}
    (ha : m.LinearDegree) (hb : n.LinearDegree) : (m.seq n).LinearDegree := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  refine ⟨b*a, fun X => ?_⟩
  change U.deg (n.c (m.c X)) = _
  rw [hb, ha]
  ring

end ArithmeticIntersections.Arith

variable [Division] {d : Type} [Fintype d]

theorem ED.Diagram.iso_postAI (A : Diagram d R.B) (m n : AddMap R S) (i : AI m.c n.c) :
    (A.post m.bundleAF).IsoOn (A.post n.bundleAF) Set.univ :=
  .mk (fun W _ => Arith.isoObj (i.app (R.obj (A W)))) (by
    intro _ _ _ _ f
    exact i.natural (R.obj.map (A.map f)))

theorem ED.Diagram.iso_postSeq (A : Diagram d R.B) (m : BasedTMap F G)
    (n : BasedTMap G H) :
    ((A.post m.bundleAF).post n.bundleAF).IsoOn
      (A.post (m.seq n).bundleAF) Set.univ :=
  .mk (fun _ _ => Arith.isoObj (.refl _)) (by
    intro W V _ _ f
    change n.c.map (m.c.map (R.obj.map (A.map f))) ≫ₐ aid _ =
      aid _ ≫ₐ n.c.map (m.c.map (R.obj.map (A.map f)))
    rw [Mor.seq_aid, Mor.aid_seq])

variable [BasedUniqueAPI]

theorem WireSys.Sub.iso_post [R.NeutralTensor] {V : R.wires.Sub} {c : Bool}
    (v : (V.horiz c).Valid c) {N : TFun R.N S.B}
    (A : Diagram d (V.horiz c).R.B)
    {m n : BasedTMap (V.horiz c).F N}
    (hm : m.LinearDegree) (hn : n.LinearDegree)
    (hcut : ∀ ⦃X⦄ (p : V.sys.pred X),
      m.cut ((V.horiz c).cut p) = n.cut ((V.horiz c).cut p)) :
    (A.post m.bundleAF).IsoOn (A.post n.bundleAF) Set.univ := by
  obtain ⟨_,hm⟩ := hm
  obtain ⟨_,hn⟩ := hn
  have i : Nonempty (m.Iso n) := by
    refine (m.nonempty_iso_iff n v.generates (fun _ => hm.continuousForms)
      (fun _ => hn.continuousForms)).mpr ?_
    intro X q
    obtain ⟨p,rfl⟩ := v.full q
    exact hcut p
  exact A.iso_postAI _ _ i.some.c.toAI

namespace WireSys.Sub

variable [R.NeutralTensor] {V W : R.wires.Sub} {c c' : Bool}
variable {m : BasedMap (V.horiz c).F (W.horiz c').F}

theorem IsInclusion.iso_realize (h : V.IsInclusion W m)
    (v : (V.horiz c).Valid c) (w : (W.horiz c').Valid c')
    (A : Diagram d (V.horiz c).R.B) :
    (A.post (V.horiz c).realize.bundleAF).IsoOn
      ((A.post m.bundleAF).post (W.horiz c').realize.bundleAF) Set.univ := by
  refine Diagram.IsoOn.symm ((A.iso_postSeq m.toBasedTMap
    (W.horiz c').realize.toBasedTMap).trans ?_)
  apply iso_post v A (m.linearDegree.seq (W.horiz c').realize.linearDegree)
    (V.horiz c).realize.linearDegree
  intro X p
  rw [v.realize_cut, BasedTMap.seq_toBasedAddMap, BasedAddMap.seq_cut, h.cut, w.realize_cut]
  rfl

variable {s : Scalar R} (hs : s.Valid)
include hs

omit [Division] [BasedUniqueAPI] in
theorem based_similarity (m : BasedMap (V.horiz c).F (W.horiz c').F) :
    (V.scalar s c).Similarity (W.scalar s c') m.bundleT 1 :=
  m.heightSimilarity (V.scalar_valid hs c) (W.scalar_valid hs c') (fun _ => m.mapUnit_base _)

variable [Division.Laws] [PencilExtension.{0}] [R.Coherent]

theorem IsInclusion.hvec (h : V.IsInclusion W m)
    (v : (V.horiz c).Valid c) (w : (W.horiz c').Valid c')
    {A : Diagram d (V.horiz c).R.B} (ha : (V.scalar s c).Horizontal A)
    (x : d → ℂ) :
    (V.hvec s c A x).val = (W.hvec s c' (A.post m.bundleAF) x).val := by
  have hb : (W.scalar s c').Horizontal (A.post m.bundleAF) := (based_similarity hs m).horiz ha
  rw [V.coe_hvec s c ha, W.coe_hvec s c' hb]
  simpa using! ((V.realize_similarity hs c).horiz ha).vec_compare hs
    ((W.realize_similarity hs c').horiz hb) (h.iso_realize v w A).compare x

theorem IsInclusion.height (h : V.IsInclusion W m)
    (v : (V.horiz c).Valid c) (w : (W.horiz c').Valid c') :
    V.HeightInclusion W s c c' where
  le := by
    intro x hx
    refine closure_minimal ?_ ((W.isClosed_height s c').preimage continuous_subtype_val)
      (V.dense_hvec hs c ⟨x,hx⟩)
    rintro _ ⟨A,ha,rfl⟩
    change (V.hvec s c A 1).val ∈ W.height s c'
    rw [h.hvec hs v w ha]
    exact Subtype.prop _
  families ha :=
    ⟨_, (based_similarity hs m).horiz ha,
      (by ext x y; rw [(based_similarity hs m).gram_post ha x y, Complex.ofReal_one, one_mul]),
      h.hvec hs v w ha⟩

end WireSys.Sub
end OAI.NumberTheory.Langlands
