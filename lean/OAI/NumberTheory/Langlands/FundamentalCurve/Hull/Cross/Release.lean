module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross.Early
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross.Late
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Bundle.SampleTransport
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Stable

/-!
# Releasing on a slice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross

open ED ED.Torsion ED.Code
open Mirror Spindle
open scoped Ac Space Matrix

open Down

variable [Division] [TorsionData] [Phases]

variable {G D : Ac.{0}} [Abel G] [Space G] [Abel D] [Space D]
    {J : Type} {S : Atelier G J} {n : Type} [Fintype n] {A : Diagram n G}
    {g : AF G D} {Y : D} {U : Sb Y}

section Slice

omit [Space G] [Phases] in
lemma sliced {K} (k : Invariant A K) (W V) (f) :
    k.slice.act W V f ≫ₐ k.inc V = k.inc W ≫ₐ A.act W V f :=
  k.map_inc _

variable [Measured G]

omit [Space G] in
lemma sliced_den (r : Patch A) {K} (k : Invariant A K)
    {p} (h : Denominators A p) :
    Denominators k.slice p := by
  intro W
  have m := (k.inc_monic W).seq (h W).monic
  rw [← sliced] at m
  rw [(len_faithful G).isIso_iff,(len G).rk_monic m.of_seq]
  exact ⟨rfl,k.rank r ..⟩

omit [Space G] in
lemma sliced_ratio (r : Patch A) {K} (k : Invariant A K)
    {p} (h : Denominators A p) (t W) :
    ratio k.slice p t W ≫ₐ k.inc W = k.inc W ≫ₐ ratio A p t W := by
  apply (h W).monic.cancel.mp
  have e : W + Width.sq p - W = Width.sq p := by simp
  rw [Mor.seq_assoc,← sliced,← Mor.seq_assoc,ratio_comp (sliced_den r k h) _ e,sliced,
    Mor.seq_assoc,ratio_comp h _ e]

end Slice

namespace Fits

variable {F : Cloth S A} {x : Lens g (A 0) Y} {b : Bundle n U.obj}
    (h : Fits F x b)

include h

lemma gaugeSlice {K} (k : Invariant A K) (y : Lens g (k.slice 0) U.obj)
    (hy : y.send x (k.inc 0) = U.incl) (a) :
    ∃ f, y.send y f = b.V a ∧ S.Sound ((F.slice k).m 0) ((F.slice k).m 0) f := by
  obtain ⟨f,hf,s⟩ := h.gauge a
  have e : y.send x (k.inc 0 ≫ₐ f) = b.V a ≫ₐ U.incl := by
    rw [y.send_seq x,hy,hf]
  have l : (k.inc 0 ≫ₐ f).range ≤ K 0 := by
    apply (x.cut_le h.faithful).mp
    conv_rhs => rw [← k.inc_range 0]
    rw [y.cut_range x h.exact,y.cut_range x h.exact,e,hy]
    exact Mor.range_seq_le ..
  let z : Mor (k.slice 0) (k.slice 0) := (K 0).lift _ l
  have hz : z ≫ₐ k.inc 0 = k.inc 0 ≫ₐ f := (K 0).lift_incl ..
  refine ⟨z,U.incl_monic.cancel.mp ?_,(F.slice_sub k 0).lift ?_⟩
  · rw [← e,← hy,← y.send_seq,hz]
  · rw [hz]
    exact (F.slice_sub k 0).good.seq s

lemma release [Measured G] [TorsionLaws] [UnaryLaws] [PhaseLaws]
    [Division.Laws] [StarLaw] : Seal F x b where
  linear := h.linear
  tints := h.tints
  openSeal k y hy := by
    choose v ev sv using h.gaugeSlice k y hy
    let c : Bundle n (k.slice 0) := ⟨b.T,fun p t => ratio k.slice (vp p) t 0,v⟩
    have through : Bundle.Through y c b := by
      refine ⟨?_, rfl, ?_, ev⟩
      · intro t
        apply y.i.hom_epic.cancel.mp
        rw [y.commute,h.linear _ _,Space.nat]
      · intro p hp t
        apply U.incl_monic.cancel.mp
        rw [← h.realize hp t,← hy,← y.send_seq,← y.send_seq]
        exact congrArg (y.send x) (sliced_ratio F.patch k (h.denominators hp) ..)
    refine ⟨c.scanner, through.copiesThrough h.exact _, ?_⟩
    have paint := k.paints h.tints.toTints F.patch h.sketch
    let z : Gear c :=
      { T := gallery (ink G)
        A := k.slice
        e := IsoA.refl _
        stars := StarLaw.stars h.tints.toTints.effective paint.pencil
        short := fun sh =>
          have sh : ShortExactA _ _ := sh
          ⟨sh.monic,sh.epic,sh.exact.range⟩
        scalar := fun _ => rfl
        matches' := fun hp =>
          ⟨sliced_den F.patch k (h.denominators hp), fun _ =>
            (Mor.aid_seq _).trans (Mor.seq_aid _).symm⟩
        valid := through.valid h.faithful h.valid }
    intro L full
    exact z.post (F.slice k) (S.iso_refl ..) sv full

end Fits

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross
