module

public import OAI.NumberTheory.Langlands.PointQuotient
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic

/-! Existence/coherence of restriction. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RestrictsProof

open ArithmeticIntersections Arith WireSys

public theorem agree [BasedUniqueAPI] {C : Ac.{0}} [Tensor C] {R S : Arith}
    {F : TFun C R.B} {G : TFun C S.B}
    (hf : F.FormGenerates false)
    (m n : BasedTMap F G) (h : ∀ {X} (p : (F.bundle X).Cut), m.cut p = n.cut p)
    (x : Point S) (X : R.C) :
    x (m.c X) = x (n.c X) := by
  obtain ⟨i, -⟩ := BasedUniqueAPI.tensor m n (.refl _) hf (by simp) (by simp)
    (by intro Y p; simp [h])
  exact x.iso (i.c.app X)

variable [ResolutionAPI false] [BasedLiftAPI false] [BasedUniqueAPI]
    {R : Arith} [R.NeutralTensor] {U V W : R.wires.Sub}

omit [BasedLiftAPI false] [BasedUniqueAPI] in
public theorem valid (U : R.wires.Sub) : (U.horiz false).Valid false :=
  U.horiz_valid false (by simp)

theorem yes (h : U ≤ V) : U.Restricts V := by
  have e := Sub.exists_inclusion h le_rfl (valid U) (valid V)
  refine ⟨e, fun {m} k => ?_⟩
  funext x
  rw [Sub.restrictSpec, dite_eq_left e]
  refine Point.ext fun X =>
    agree (valid U).generates e.choose.toBasedTMap m.toBasedTMap ?_ x X
  intro Y p
  obtain ⟨p,rfl⟩ := (valid U).full p
  rw [k.cut, e.choose_spec.cut]

public theorem proved : HaveRestricts where
  restricts := yes
  refl U := by
    obtain ⟨m,h⟩ := (yes (le_refl U)).exists_inclusion
    rw [(yes (le_refl U)).eq_restrict h]
    refine funext fun x => Point.ext fun X =>
      agree (valid U).generates m.toBasedTMap (.id _) ?_ x X
    intro Y p
    obtain ⟨p,rfl⟩ := (valid U).full p
    erw [h.cut, BasedAddMap.id_cut]
    rfl
  trans := by
    intro R _ U V W a b x
    obtain ⟨m,h⟩ := (yes a).exists_inclusion
    obtain ⟨n,k⟩ := (yes b).exists_inclusion
    obtain ⟨p,l⟩ := (yes (a.trans b)).exists_inclusion
    rw [(yes a).eq_restrict h, (yes b).eq_restrict k, (yes (a.trans b)).eq_restrict l]
    refine Point.ext fun X =>
      agree (valid U).generates (m.seq n).toBasedTMap p.toBasedTMap ?_ x X
    intro Y q
    obtain ⟨q,rfl⟩ := (valid U).full q
    erw [BasedAddMap.seq_cut, h.cut, k.cut, l.cut]
    rfl
  realize := by
    intro R _ U V a x
    obtain ⟨m,h⟩ := (yes a).exists_inclusion
    rw [(yes a).eq_restrict h]
    refine Point.ext fun X =>
      agree (valid U).generates (m.seq (V.horiz false).realize).toBasedTMap
        (U.horiz false).realize.toBasedTMap ?_ x X
    intro Y p
    obtain ⟨p,rfl⟩ := (valid U).full p
    erw [BasedAddMap.seq_cut, h.cut, (valid U).realize_cut, (valid V).realize_cut]
    rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.RestrictsProof
