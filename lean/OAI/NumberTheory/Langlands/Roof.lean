module

public import OAI.NumberTheory.Langlands.Profile.StrictCover
public import OAI.NumberTheory.Langlands.ToProfile
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Guard
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCylRules.CylAPI

/-!
# Patterns, roofs, shadows

Every pattern is a roof and conversely.
The shadow of the induced profile is always contained in this roof;
for a cutoff, equality holds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands
open FundamentalCurve Profile Set TimeGroup Topology TopologicalSpace

variable {K : Type*} [TopologicalSpace K] {S : Set (TimeGroup K × ℝ)}

theorem FundamentalCurve.Pattern.isRoof_hypo (a : Pattern (TimeGroup K)) : IsRoof a.hypo where
  compact := compact_hypo _
  nonneg h := h.2.1
  shrink h _ hc := ⟨h.1, mul_nonneg hc.1 h.2.1,
    (mul_le_of_le_one_left h.2.1 hc.2).trans h.2.2⟩

variable [T2Space K]

namespace Profile.IsRoof

variable (h : IsRoof S)

def pattern : Pattern (TimeGroup K) where
  carrier := Prod.fst '' S
  height := roof S
  nonneg := h.roof_nonneg
  upper := h.usc_roof
  isCompact := h.compact.image continuous_fst
  support_subset := fun _ hx =>
    ⟨_, h.roof_mem ((h.roof_nonneg _).lt_of_ne hx.symm), rfl⟩

@[simp] theorem hypo_pattern : h.pattern.hypo = S := by
  ext ⟨x, t⟩
  refine ⟨?_, fun ht => ⟨⟨_, ht, rfl⟩, h.nonneg ht, h.le_roof ht⟩⟩
  rintro ⟨⟨⟨w, s⟩, hw, rfl: w = x⟩, h₀, h₁⟩
  rcases lt_or_ge 0 t with ht|ht
  · exact h.down (h.roof_mem (ht.trans_le h₁)) ⟨h₀, h₁⟩
  · exact h.down hw ⟨h₀, ht.trans (h.nonneg hw)⟩

end Profile.IsRoof

variable [MeasurableSpace K] [BorelSpace K]

namespace FundamentalCurve.Pattern

variable {a b c : Pattern (TimeGroup K)}

theorem shadow_subset_hypo (a : Pattern (TimeGroup K)) :
    a.toProfile.shadow ⊆ a.hypo :=
  closure_minimal (fun _ hp => ⟨a.support_subset hp.1.ne', hp.2⟩) a.compact_hypo.isClosed

theorem IsCutoff.shadow (h : a.IsCutoff) : a.toProfile.shadow = a.hypo := by
  refine a.shadow_subset_hypo.antisymm ?_
  rintro ⟨x, t⟩ ⟨hx, h₀, h₁⟩
  rw [← h.tsupport_eq] at hx
  rcases h₀.eq_or_lt with rfl|ht
  · exact closure_minimal (s := Function.support a.height)
      (t := {x | (x, (0 : ℝ)) ∈ a.toProfile.shadow})
      (fun x hx => subset_closure (s := a.toProfile.subgraph)
        ⟨(a.nonneg _).lt_of_ne hx.symm, le_rfl, a.nonneg _⟩)
      (isClosed_closure.preimage (continuous_id.prodMk continuous_const)) hx
  · exact subset_closure (s := a.toProfile.subgraph) ⟨ht.trans_le h₁, h₀, h₁⟩

variable [Group K]

theorem Guard.covers (h : Guard a b c) :
    c.toProfile.Covers (grow a.toProfile.shadow b.toProfile.shadow) := by
  rw [covers_grow]
  intro p hp q hq
  have p' := a.shadow_subset_hypo hp
  have q' := b.shadow_subset_hypo hq
  exact (add_le_add p'.2.2
    (div_le_div_of_nonneg_right q'.2.2 (scale_pos _).le)).trans_lt (h _ p'.1 _ q'.1)

variable [IsTopologicalGroup K]

@[simp] theorem toProfile_flip (a : Pattern (TimeGroup K)) :
    a.flip.toProfile = a.toProfile.adjoint := by
  ext
  simp [Profile.adjoint_apply]

theorem Guard.covers_upper (h : Guard a.flip b c) :
    c.toProfile.Covers (a.toProfile.upper b.toProfile) :=
  by simpa only [Profile.upper, toProfile_flip] using h.covers

end FundamentalCurve.Pattern

namespace Profile

variable [Group K] [Pattern.CylRules K]

theorem IsRoof.exists_cyl (h : IsRoof S) {u} (hu : u ∈ 𝓝ˢ S) :
    ∃ A : Profile K, CylSmooth A ∧ A.Covers S ∧ A.shadow ⊆ u := by
  obtain ⟨b, e, s, _h⟩ := Pattern.canBlend_cyl.exists_envelope_hypo
    (a := h.pattern) (by rwa [h.hypo_pattern])
  refine ⟨b.toProfile, s, ?_, b.shadow_subset_hypo.trans _h⟩
  exact fun p hp => Pattern.margin_iff_hypo.mp e.margin
    (show p ∈ h.pattern.hypo from by simpa)

theorem fillsRoofs_cyl [CompactSpace K] [SecondCountableTopology K] :
    FillsRoofs (fun A : Profile K => CylSmooth A) := by
  apply FillsRoofs.of_exists_cover
  intro S u h o k
  obtain ⟨A, s, q⟩ := h.exists_cyl (o.mem_nhdsSet.mpr k)
  exact ⟨A, (Pattern.CylRules.continuous s).lowerSemicontinuous, s, q⟩

end Profile
end OAI.NumberTheory.Langlands
