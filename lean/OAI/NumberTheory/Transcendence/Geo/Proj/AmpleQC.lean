module

public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension
import OAI.NumberTheory.Transcendence.Geo.QC.Free

/-!
# Ample line bundle and global generation
-/

public section
noncomputable section

open Filter Topology AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X : Scheme.{0}} {L : X.Line} {M : ModSh X.𝒪}

/-- Span, at x, of global sections of the twist. -/
def twSpan (M : ModSh X.𝒪) (L : X.Line) (x : X) : Submodule (X.𝒪 x) (M x) :=
  Submodule.span _ {m | ∃ s, M.TwRegOn L Set.univ s ∧ s x = m}

theorem generated_twist_iff :
    (M.twist L).Generated ↔ ∀ x, twSpan M L x = ⊤ :=
  ⟨fun h x => h x trivial, fun h x _ => h x⟩

theorem mem_twSpan {s} (hs : M.TwRegOn L Set.univ s) (x : X) :
    s x ∈ twSpan M L x :=
  Submodule.subset_span ⟨s, hs, rfl⟩

theorem GloballyGenerated.twSpan_le (h : L.GloballyGenerated) (M : ModSh X.𝒪)
    (L' : X.Line) (x : X) : twSpan M L' x ≤ twSpan M (L * L') x := by
  obtain ⟨s, hs, hu⟩ := h x
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (Submodule.smul_mem_iff_of_isUnit _ hu).mp (mem_twSpan (ht.smul (hs.regOn _)) x)

theorem IsAmple.eventually_generated (h : L.IsAmple) (hq : M.QC) (hf : M.FT) :
    ∀ᶠ n : ℕ in atTop, (M.twist (L ^ n)).Generated := by
  have := h.compactSpace
  have := h.isSeparated
  simp_rw [generated_twist_iff]
  apply compact_eventually
  intro x
  obtain ⟨ι, _, U, hx, hg⟩ := hf x
  obtain ⟨t, ht, hspan⟩ := ModSh.genOn_iff_span.mp hg
  obtain ⟨V, ⟨hxV,ho⟩,hV⟩ := (nhds_basis_opens x).mem_iff.mp hx
  obtain ⟨d, -, s, hs, hx, -, hle⟩ :=
    h.exists_unitOpen_le (U := ⟨V,ho⟩) hxV
  refine ⟨_, (X.unitOpen s).isOpen.mem_nhds hx, ?_⟩
  obtain ⟨k, he⟩ := (eventually_all.mpr fun i =>
    hq.eventually_extend hs ((ht i).mono (fun _ hy => hV (hle hy)))).exists
  apply eventually_of_add (d*k)
  filter_upwards [h.eventually_globallyGenerated] with n hn y hy
  rw [add_comm, pow_add, pow_mul]
  refine top_unique (le_trans ?_ (hn.twSpan_le ..))
  rw [← hspan y (hV (hle hy))]
  refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => ?_)
  obtain ⟨w,hw,e⟩ := he i
  exact (Submodule.smul_mem_iff_of_isUnit _ ((Scheme.isUnit_of_mem_unitOpen hy).pow k)).mp
    (by rw [← e y hy]; exact mem_twSpan hw y)

end OAI.NumberTheory.Transcendence.LineBundle
