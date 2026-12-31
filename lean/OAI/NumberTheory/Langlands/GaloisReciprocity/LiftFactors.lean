module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.FRep.FRepFactors

import OAI.NumberTheory.Langlands.Param.Factors
import OAI.NumberTheory.Langlands.FRep.GeoFactors

/-!
# Liftable factor formula

When each constituent has a simple match, the match exists and its factors
are the full factor-by-factor image with multiplicities. This does not
depend on geometric splitting.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}

open FRep

variable (K e ι) in
def autFactor (u : Irr (QpBar p) (AbsGal F)) : Param (ZF K e) :=
  aut K e ι u.out

variable [SatakeAPI K] [PeriodRings] {u : Irr (QpBar p) (AbsGal F)}

namespace Liftable

lemma factor (h : Liftable K e ι X) (hu : u ∈ X.factors) :
    (autFactor K e ι u).Simple ∧ Satake ι u.out (autFactor K e ι u) := by
  obtain ⟨P,hp,hq⟩ := h.match_simple u.simple_out ((X.mem_factors u).mp hu)
  rw [autFactor,hq.aut_eq]
  exact ⟨hp,hq⟩

lemma sum_satake (h : Liftable K e ι X) :
    Satake ι X (X.factors.map (autFactor K e ι)).sum := by
  suffices hh : ∀ s : Multiset (Irr (QpBar p) (AbsGal F)), s ⊆ X.factors →
      ∃ Y, Satake ι Y (s.map (autFactor K e ι)).sum ∧
        Y.char = (s.map fun i => i.val.char).sum by
    obtain ⟨Y,hY,hc⟩ := hh _ (fun _ => id)
    exact hY.of_char (X.char_eq_sum_factors.trans hc.symm)
  intro s
  induction s using Multiset.induction with
  | empty => intro; exact ⟨0,Satake.zero K e ι, by simp⟩
  | cons u s ih =>
    intro hs
    obtain ⟨Y,hY,hc⟩ := ih (fun x hx => hs (by simp [hx]))
    simp only [Multiset.map_cons,Multiset.sum_cons]
    refine ⟨_,(h.factor (hs (Multiset.mem_cons_self u s))).2.prod hY,?_⟩
    rw [FRep.char_prod,hc]
    rfl

lemma satake_of_factors (h : Liftable K e ι X) : Satake ι X (aut K e ι X) :=
  satake_aut ⟨_,h.sum_satake⟩

lemma factors (h : Liftable K e ι X) :
    (aut K e ι X).factors = X.factors.map (autFactor K e ι) := by
  refine Param.factors_eq _ ?_ h.sum_satake.aut_eq.symm
  intro Q hQ
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hQ
  exact (h.factor hu).1

lemma simple (h : Liftable K e ι X) :
    (aut K e ι X).Simple ↔ X.Simple := by
  constructor
  · intro hs
    have he : X.factors.card = 1 := by
      simpa using congrArg Multiset.card (h.factors.symm.trans hs.factors)
    obtain ⟨u,hu⟩ := Multiset.card_eq_one.mp he
    exact ((X.factors_singleton_iff u).mp hu).simple.mpr u.simple_out
  · intro hs
    obtain ⟨P,hp,hq⟩ := h.match_simple hs (.refl X)
    rwa [hq.aut_eq]

variable [GeoAPI]

omit [SatakeAPI K] in
lemma factor_geometric (h : Liftable K e ι X) (hu : u ∈ X.factors) :
    u.out.Geometric :=
  h.geometric.of_subquotient ((X.mem_factors u).mp hu)

lemma factor_injective (h : Liftable K e ι X) (g : Liftable K e ι Y)
    {v} (hu : u ∈ X.factors) (hv : v ∈ Y.factors)
    (e' : autFactor K e ι u = autFactor K e ι v) : u = v :=
  (Irr.iso_out _ _).mp ((h.factor hu).2.left_unique
    (e'.symm ▸ (g.factor hv).2)
    (h.factor_geometric hu).isContinuous (g.factor_geometric hv).isContinuous
    u.simple_out.semisimple v.simple_out.semisimple)

open Classical in
lemma mult (h : Liftable K e ι X) (g : Liftable K e ι Y)
    (hu : u ∈ X.factors) :
    (autFactor K e ι u).mult (aut K e ι Y) = Y.factors.count u := by
  rw [Param.mult_eq_count,g.factors,Multiset.count_map]
  have e' := Multiset.count_map id Y.factors u
  rw [Multiset.map_id] at e'
  rw [e']
  exact congrArg _ (Multiset.filter_congr fun v hv =>
    ⟨h.factor_injective g hu hv, by rintro rfl; rfl⟩)

lemma isometry (h : Liftable K e ι X) (g : Liftable K e ι Y)
    (hs : X.Semisimple) (gs : Y.Semisimple) :
    (aut K e ι X).homDim (aut K e ι Y) = X.homDim Y := by
  classical
  have he : (X.factors.map Irr.val).sum = X.cl := by
    rw [← FRep.Class.factors_cl]
    exact ((Class.semisimple_cl X).mpr hs).ofFactors_factors
  rw [Param.homDim_eq_sum,h.factors, ← FRep.Class.homDim_cl, ← he]
  change _ = Y.cl.homDimLeft _
  rw [map_multiset_sum,Multiset.map_map,Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun u hu => ?_)
  change (autFactor K e ι u).mult _ = u.val.homDim Y.cl
  rw [h.mult g hu,gs.count_eq_homDim, ← FRep.Class.homDim_cl,u.cl_out]

end Liftable

variable [GeoAPI]

omit [GeoAPI] in
/-- Selection with multiplicities: any decomposition of the match into simple
parameters agrees with the factor list. -/
lemma selection (h : Liftable K e ι X) (s : Multiset (Param (ZF K e)))
    (hs : ∀ P ∈ s, P.Simple) (he : Satake ι X s.sum) :
    s = X.factors.map (autFactor K e ι) := by
  rw [← h.factors, he.aut_eq,Param.factors_eq _ hs rfl]

lemma Satake.ss_unique (hx : X.Geometric) (hy : Y.Geometric)
    (h : Satake ι X P) (g : Satake ι Y P) : X.ss.Iso Y.ss :=
  (h.of_char X.char_ss).left_unique (g.of_char Y.char_ss)
    hx.ss.isContinuous hy.ss.isContinuous X.semisimple_ss Y.semisimple_ss

lemma lift_select (h : Liftable K e ι X)
    (hle : P ≤ aut K e ι X) : AutImage ι P := by
  induction P using Param.simple_induction with
  | zero => exact ⟨0,FRep.geometric_zero, Satake.zero K e ι⟩
  | simple P hp =>
    have hm := (Param.mem_factors ..).mpr ⟨hp,hle⟩
    rw [h.factors] at hm
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hm
    exact ⟨_,h.factor_geometric hu,(h.factor hu).2⟩
  | add _ _ ih jh =>
    obtain ⟨A,hA,hA'⟩ := ih (le_self_add.trans hle)
    obtain ⟨B,hB,hB'⟩ := jh (le_add_self.trans hle)
    exact ⟨_,hA.prod hB,hA'.prod hB'⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
