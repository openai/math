module

public import OAI.NumberTheory.Langlands.WireSys.Emb.RootFixed
public import OAI.NumberTheory.Langlands.WireSys.RightAct.ActLift
import OAI.NumberTheory.Langlands.Meter.Stability
import OAI.MeasureTheory.Langlands.LocallyCompactPolish
import OAI.NumberTheory.Langlands.WireSys.Order

/-!
# The compact group lifting a base action
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Emb

open MeasureTheory.Langlands

open scoped Ac


universe v

variable {C : Ac.{v}} [Tensor C] {R S T E : WireSys C} {X Y : C}

attribute [local instance 90] polishSpace_of_lc

namespace RootGen

open RightAct Filter Topology

variable [S.Independent] [S.Attained] {f : R.Emb S} (hf : f.RootGen)

/-- All self embeddings over the base are surjective. -/
theorem surjective (hf : f.RootGen) (e : S.Emb S) (he : e.comp f = f) :
    e.Surjective := by
  rw [surjective_iff]
  apply hf e.attainClosed_range
  refine ⟨by simpa [he] using e.range_comp_le f, ?_⟩
  intro G _ _ _ _ _ X p u hp hu
  have hv : S.Splits X (e.label (f.label p)) u := by
    rwa [← comp_label, he]
  exact hasLabel_of_canSplit ⟨u,hu⟩ ((f.mass_eq X) ▸ hp.pos) hv

variable (eff : EffectiveTheorem.{v}) {K : Type*} [Group K] {a : R.RightAct K}
  (ht : ∀ k, f.RootTransfer (f.comp (a.act k)))
include hf ht

include eff in
theorem lift (k : K) : ∃ g : a.Lift f, g.g = k := by
  obtain ⟨e,he⟩ := hf.extend eff (ht k)
  obtain ⟨d,hd⟩ := hf.extend eff (ht k⁻¹)
  have sur := hf.surjective (e.comp d) (by
    rw [comp_assoc, hd, ← comp_assoc, he, comp_assoc, ← act_mul, inv_mul_cancel, act_one,
      comp_id])
  refine ⟨⟨k,e, ?_,he⟩, rfl⟩
  rw [surjective_iff, eq_top_iff, ← surjective_iff.mp sur]
  exact range_comp_le ..

include eff in
theorem fix_actLift [R.Attained] :
    (a.actLift f).fix Set.univ = f.image (a.fix Set.univ) := by
  ext X x
  constructor
  · intro hx
    obtain ⟨y,rfl⟩ := hf.fixed eff x (by
      intro e he
      let k : a.Lift f := ⟨1,e,hf.surjective e he, by simpa using he⟩
      exact hx k trivial)
    refine ⟨y, ?_, rfl⟩
    intro k _
    obtain ⟨g,rfl⟩ := hf.lift eff ht k
    apply f.injective
    rw [← Lift.iso_app]
    exact hx g trivial
  · rintro ⟨y,hy,rfl⟩ g _
    change g.iso (f y) = _
    rw [Lift.iso_app, hy _ trivial]

variable [TopologicalSpace K] [IsTopologicalGroup K]

theorem proper (ha : a.IsContinuous) : IsProperMap (a.projLift f) := by
  apply ha.proper_projLift
  intro U g hg
  let lim := f.comp (a.act g)
  have tend {X} (x : R.pred X) :
      Tendsto (fun k : a.Lift f => k.iso (f x)) U (𝓝 (lim x)) := by
    simp only [Lift.iso_app]
    exact (f.continuous.tendsto _).comp (((ha x).tendsto g).comp hg)
  apply hf (attainClosed_convergenceLocus ..)
  refine ⟨range_le_iff.mpr (fun x => ⟨_, tend x⟩), ?_⟩
  intro G _ _ _ _ _ X p u hp hu
  obtain ⟨v,hv⟩ := ht g hp ⟨u,hu⟩
  change lim.label p = v.edge at hv
  obtain ⟨h,hh⟩ := Meter.tendsto_shift (U := U) (fun k => k.iso.label u) v
    ((f.mass_eq X) ▸ hp.pos) (μ := u.law) (.of_forall fun k => k.iso.law_label u) (by
      intro D
      rw [← hv]
      refine (tend (p.cell D)).congr' (.of_forall ?_)
      intro k
      exact congrArg (·.cell D) (show k.iso.label (f.label p) = _ from hu.emb k.iso))
  intro D
  exact ⟨_, hh D⟩

theorem compactLift [CompactSpace K] (ha : a.IsContinuous) : CompactSpace (a.Lift f) :=
  ⟨(hf.proper ht ha).isCompact_preimage isCompact_univ⟩

end RootGen
end OAI.NumberTheory.Langlands.WireSys.Emb
