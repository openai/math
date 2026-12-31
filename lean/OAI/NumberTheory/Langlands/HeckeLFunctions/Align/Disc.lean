module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.ProfileRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Bulge

/-!
# Smooth coupons with controlled support
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open FundamentalCurve Pattern CompactlySupported

variable {K : Type} [Group K] [TopologicalSpace K]

@[expose] public section

@[ext]
structure Disc (S : Set (TimeGroup K)) where
  face : Pattern (TimeGroup K)
  prof : face.IsProfile
  fits : face.carrier ⊆ S

namespace Disc

variable {S : Set (TimeGroup K)} (a b : Disc S)

def cc : C_c(TimeGroup K, ℝ) where
  toFun := a.face
  continuous_toFun := a.prof.cutoff.continuous
  hasCompactSupport' := by
    rw [HasCompactSupport, a.prof.cutoff.tsupport_eq]
    exact a.face.isCompact

lemma supp : tsupport a.cc = a.face.carrier :=
  a.prof.cutoff.tsupport_eq

lemma nn : 0 ≤ a.cc :=
  a.face.nonneg

lemma bulge : Pattern.bulge a.face.foot a.cc = a.face := by
  apply Pattern.ext
  · change a.face.carrier ∪ tsupport a.cc = _
    rw [a.supp, Set.union_self]
  · exact funext fun x => Pattern.bulge_of_nonneg _ a.nn x

lemma off {x} (h : x ∉ S) : a.face x = 0 :=
  not_not.mp fun hx => h (a.fits (a.face.support_subset hx))

def Inside : Prop := a.face.Envelope b.face

variable {a b} {c : Disc S}

lemma Inside.trans (h : a.Inside b) (k : b.Inside c) : a.Inside c :=
  Envelope.trans h k

lemma Inside.le (h : a.Inside b) : a.cc ≤ b.cc :=
  h.2.le.2

lemma Inside.sub (h : a.Inside b) : a.face.carrier ⊆ b.face.carrier :=
  h.2.le.1


variable [CylRules K]

instance : Zero (Disc S) := ⟨⟨0,isProfile_zero,Set.empty_subset _⟩⟩

@[simp] lemma face_zero : (0 : Disc S).face = 0 := rfl
@[simp] lemma cc_zero : (0 : Disc S).cc = 0 := rfl

lemma eq_zero : a.face = 0 ↔ a = 0 := ⟨fun h => Disc.ext h, by rintro rfl; rfl⟩

lemma Inside.ne (h : a.Inside b) (ha : a ≠ 0) : b ≠ 0 := by
  rw [Ne, ← eq_zero] at *
  exact Envelope.ne_zero h ha

lemma Inside.middle (h : a.Inside b) : ∃ c, a.Inside c ∧ c.Inside b :=
  let ⟨_,p,e,f⟩ := Envelope.profile_between h
  ⟨⟨_,p,f.le.1.trans b.fits⟩,e,f⟩

lemma Inside.middle_ne [T2Space K] (h : a.Inside b) (hb : b ≠ 0) :
    ∃ c, a.Inside c ∧ c.Inside b ∧ c ≠ 0 :=
  let ⟨_,p,n,e,f⟩ := Envelope.profile_between_nonzero h (mt eq_zero.mp hb)
  ⟨⟨_,p,f.le.1.trans b.fits⟩,e,f,mt eq_zero.mpr n⟩

end Disc

end

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
