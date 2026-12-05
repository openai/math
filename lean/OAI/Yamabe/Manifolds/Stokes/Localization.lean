module

public import OAI.Yamabe.Manifolds.Stokes.Cylinder
public import OAI.Yamabe.Manifolds.Tube.Collar
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.Tube.Basic

namespace OAI

/-! # Localization near tubes -/

public section

set_option maxSynthPendingDepth 8

open Set Filter Topology Function
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Stokes

universe u v a b c d

venues.{u, v} X E
venues.{a, b} Y F

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [CompactSpace Y] [Boundaryless Y]
  {n : ℕ} {o : Orientation X} {s K : Set X} {ω : Form X V n} {t : Tube X Y} {p : Orientation Y}

/-- If supported in the tube, use cylindrical Stokes. -/
private lemma in_tube (h : CompactForm s K ω)
    (hx : Module.finrank ℝ E = n + 1) (hy : Module.finrank ℝ F = n)
    (ho : o.RegularOn s) (hm : MeasurableSet s) (ht : t.RegularOn s)
    (hp : t.Oriented o p) (hsub : K ⊆ t.range) :
    o.integralForm s (exteriorDerivativeWithin ω s) = t.side.boundarySign • p.integralForm univ (pullForm t.centralSlice ω) := by
  obtain ⟨h', eq⟩ := h.transport hx (cyl_finrank hy) hm t.uniqueDiffOnLeaves_domain
    ((measurable_span _ _).prod MeasurableSet.univ)
    hp ht.smoothOn t.injOn (fun _ hz => ht.sub (t.mapsTo hz))
    (ht.continuousOn_inv.mono hsub)
    (fun _ hk => t.mapsTo_inv (hsub hk)) (fun _ hk => t.embedding_inv (hsub hk))
  have e : pullForm t.centralSlice ω = part (pullFormWithin t.embedding t.domain ω) 0 :=
    funext fun y => pullFormWithin_comp (f := Prod.mk 0) (mem_univ y) uniqueDiffOnLeaves_univ
      ((ht.smoothOn _ (t.centralSlice_domain y)).of_le le_top) (smoothWithin_const.prodMk smoothWithin_id)
      (fun y _ => t.centralSlice_domain y) ω
  rw [eq, e]
  exact h'.stokes_cyl hy (hp.regular ht ho) t.width_pos

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ F]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] [CompleteSpace V] [CompactSpace Y] [Boundaryless Y] in
private lemma pullForm_cut (t : Tube X Y) (ω : Form X V n)
    {χ : X → ℝ} (h : ∀ x ∈ t.seam, χ x = 1) :
    pullForm t.centralSlice (fun x => χ x • ω x) = pullForm t.centralSlice ω := by
  funext y
  simp only [pullForm, pullFormWithin_def, h _ (t.centralSlice_mem y), one_smul]

lemma CompactForm.stokes (h : CompactForm s K ω)
    (hx : Module.finrank ℝ E = n + 1) (hy : Module.finrank ℝ F = n)
    (ho : o.RegularOn s) (hs : UniqueDiffOnLeaves s) (hm : MeasurableSet s)
    (ht : t.RegularOn s) (hp : t.Oriented o p)
    (hcov : ∀ x ∈ K, (Inside x ∧ s ∈ 𝓝 x) ∨ x ∈ t.seam) :
    o.integralForm s (exteriorDerivativeWithin ω s) = t.side.boundarySign • p.integralForm univ (pullForm t.centralSlice ω) := by
  -- Split off the piece supported in the tube.
  let u := {x | x ∈ s → x ∈ t.range}
  have hu (x) (hx : x ∈ t.seam) : u ∈ 𝓝 x := by
    obtain ⟨_, hv, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (ht.nhds (t.seam_subset hx))
    exact mem_of_superset hv fun _ hy hs => hsub ⟨hy, hs⟩
  obtain ⟨χ, hχ, hχ', h₀, h₁⟩ := cutoff_split (s := s) ht.compact_seam.isClosed hu
  have he : ∀ x ∈ t.seam, χ x = 1 := by
    intro x hx
    have hz := image_eq_zero_of_notMem_tsupport
      (show x ∉ tsupport (fun y => 1 - χ y) from fun h => h₁ h hx)
    exact (sub_eq_zero.mp hz).symm
  rw [h.integralForm_split hx ho hs hm hχ,
    in_tube (h.cut hχ) hx hy ho hm ht hp (fun _ hk => h₀ hk.2 (h.subset_domain hk.1)),
    (h.cut hχ').stokes_zero hx ho hs hm
      (fun x hk => (hcov x hk.1).resolve_right (h₁ hk.2)),
    add_zero, pullForm_cut t ω he]

venues.{c, d} Z G
variable [CompactSpace Z] [Boundaryless Z] {t' : Tube X Z} {q : Orientation Z}

lemma CompactForm.stokes_two (h : CompactForm s K ω)
    (hx : Module.finrank ℝ E = n + 1)
    (hy : Module.finrank ℝ F = n) (hz : Module.finrank ℝ G = n)
    (ho : o.RegularOn s) (hs : UniqueDiffOnLeaves s) (hm : MeasurableSet s)
    (ht : t.RegularOn s) (ht' : t'.RegularOn s) (hp : t.Oriented o p) (hq : t'.Oriented o q)
    (hdis : Disjoint t.seam t'.seam)
    (hcov : ∀ x ∈ K, (Inside x ∧ s ∈ 𝓝 x) ∨ x ∈ t.seam ∨ x ∈ t'.seam) :
    o.integralForm s (exteriorDerivativeWithin ω s) =
      t.side.boundarySign • p.integralForm univ (pullForm t.centralSlice ω) +
      t'.side.boundarySign • q.integralForm univ (pullForm t'.centralSlice ω) := by
  -- Split the form so each piece has only one seam.
  obtain ⟨χ, hχ, hχ', h₀, h₁⟩ := cutoff_split (s := s) (u := t'.seamᶜ)
    ht.compact_seam.isClosed (fun _ hx => ht'.compact_seam.isClosed.isOpen_compl.mem_nhds
      (Set.disjoint_left.mp hdis hx))
  have he : ∀ x ∈ t.seam, χ x = 1 := by
    intro x hx
    have hz := image_eq_zero_of_notMem_tsupport
      (show x ∉ tsupport (fun y => 1 - χ y) from fun h => h₁ h hx)
    exact (sub_eq_zero.mp hz).symm
  have he' : ∀ x ∈ t'.seam, 1 - χ x = 1 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport
      (show x ∉ tsupport χ from fun h => h₀ h hx), sub_zero]
  rw [h.integralForm_split hx ho hs hm hχ,
    (h.cut hχ).stokes hx hy ho hs hm ht hp
      (fun x hk => (hcov x hk.1).imp_right fun h => h.resolve_right (h₀ hk.2)),
    (h.cut hχ').stokes hx hz ho hs hm ht' hq
      (fun x hk => (hcov x hk.1).imp_right fun h => h.resolve_left (h₁ hk.2)),
    pullForm_cut t ω he, pullForm_cut t' ω (χ := fun x => 1 - χ x) he']

end Yamabe.Manifolds.Stokes

end

end OAI
