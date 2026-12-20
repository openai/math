module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Pulse
public import OAI.NumberTheory.RankCircuits.LT.Geo.Shuffle
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {L H : Type} [CommGroup L] [TopologicalSpace L]
    [Group H] [TopologicalSpace H]

variable {P : Type} [TopologicalSpace P] [MeasurableSpace H]

structure Ribbon (μ : Measure H) (χ : H → P) (orbit : H → H) (i : L →* H)
    (r : L → P) (c : ℝ) : Prop where
  cast_cont : Continuous χ
  orb_cont : Continuous orbit
  inc_cont : Continuous i
  rad_cont : Continuous r
  cast : ∀ y, χ y = r 1 ↔ ∃ g, orbit g = y
  stabilizer : ∀ x y, orbit x = orbit y ↔ ∃ t, i t * x = y
  charts : ∀ g, ∃ (e : Eye i) (F : H → H), g ∈ e.dom ∧ e.q g = 1 ∧
    (∀ x ∈ e.dom, χ (F x) = r (e.q x)) ∧
    (∀ x ∈ e.dom, e.q x = 1 → F x = orbit x ∧ Pulse μ μ F x c)

namespace Ribbon

variable {μ : Measure H} {χ : H → P} {orbit : H → H} {i : L →* H}
    {r : L → P} {c : ℝ} (a : Ribbon μ χ orbit i r c)
include a

theorem on_orbit (x) : χ (orbit x) = r 1 := (a.cast _).mpr ⟨x,rfl⟩

theorem act (t x) : orbit (i t * x) = orbit x := ((a.stabilizer ..).mpr ⟨t,rfl⟩).symm

theorem injective : Function.Injective i := by
  obtain ⟨e,_,d,one,_⟩ := a.charts 1
  intro x y h
  simpa only [e.q_mul _ _ d, one, mul_one (M := L)] using
    congrArg e.q (show i x * 1 = i y * 1 by rw [h])

theorem compact_preimage [T2Space H] {K} (h : IsCompact K) : IsCompact (i ⁻¹' K) := by
  obtain ⟨e,_,d,one,_⟩ := a.charts 1
  let S := {x | orbit 1 = orbit x}
  have cs : IsClosed S := isClosed_eq continuous_const a.orb_cont
  have sub : K ∩ S ⊆ e.dom := by
    rintro x ⟨_,hx⟩
    obtain ⟨_,rfl⟩ := (a.stabilizer ..).mp hx
    exact e.stable _ _ d
  have eq : i ⁻¹' K = e.q '' (K ∩ S) := by
    ext t
    constructor
    · intro ht
      exact ⟨i t * 1, ⟨by simpa using ht, (a.act ..).symm⟩, by rw [e.q_mul _ _ d,one,mul_one]⟩
    · rintro ⟨x, ⟨hx,he⟩,rfl⟩
      obtain ⟨_,rfl⟩ := (a.stabilizer ..).mp he
      rw [e.q_mul _ _ d,one,mul_one]
      simpa using hx
  exact eq.symm ▸ (h.inter_right cs).image_of_continuousOn (e.cont.mono sub)

variable [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space P]

private theorem baire :
    ∃ (g : H) (K : Set H), IsCompact K ∧
      ∀ᶠ y in 𝓝 (orbit g), χ y = r 1 → y ∈ orbit '' K := by
  let S := {y | χ y = r 1}
  have : Nonempty S := ⟨⟨orbit 1,a.on_orbit _⟩⟩
  have : LocallyCompactSpace S :=
    (isClosed_eq a.cast_cont continuous_const).locallyCompactSpace
  have cover : ⋃ n, (Subtype.val : S → H) ⁻¹' (orbit '' compactCovering H n) = univ := by
    rw [← preimage_iUnion, ← image_iUnion, iUnion_compactCovering, image_univ]
    exact eq_univ_of_forall fun y => (a.cast _).mp y.2
  obtain ⟨n,⟨y,hy⟩,h⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => ((isCompact_compactCovering H n).image a.orb_cont).isClosed.preimage
      continuous_subtype_val) cover
  obtain ⟨g,rfl⟩ := (a.cast _).mp hy
  obtain ⟨_,mem,sub⟩ := (mem_nhds_subtype ..).mp (mem_interior_iff_mem_nhds.mp h)
  refine ⟨g,_,isCompact_compactCovering H n,?_⟩
  filter_upwards [mem] with y hy he using @sub ⟨y,he⟩ hy

theorem isolates [IsTopologicalGroup H] [IsTopologicalGroup L] :
    ∀ᶠ z in 𝓝 (1 : L), r z = r 1 → z = 1 := by
  obtain ⟨g,K,k,covers⟩ := a.baire
  obtain ⟨e,F,d,one,cast,jac⟩ := a.charts g
  obtain ⟨fg,p⟩ := jac _ d one
  obtain ⟨u,_,_,ug,_,eq⟩ := p
  let N x := i (e.q x)⁻¹ * x
  let U := e.dom ∩ (N ⁻¹' u.source)
  have cont : ContinuousOn N e.dom :=
    (a.inc_cont.comp_continuousOn e.cont.inv).mul continuousOn_id
  have closed : IsClosed (orbit '' (K \ U)) :=
    ((k.diff (cont.isOpen_inter_preimage e.op u.open_source)).image a.orb_cont).isClosed
  have notin : orbit g ∉ orbit '' (K \ U) := by
    rintro ⟨x,⟨_,hx⟩,he⟩
    obtain ⟨t,rfl⟩ := (a.stabilizer ..).mp he.symm
    have n : N (i t * g) = g := by
      unfold N; rw [e.q_mul _ _ d,one,mul_one,map_inv,inv_mul_cancel_left]
    exact hx ⟨e.stable _ _ d, show N _ ∈ u.source by rwa [n]⟩
  have mul : Tendsto (fun z => i z * g) (𝓝 1) (𝓝 g) := by
    simpa using! (a.inc_cont.mul (continuous_const (y := g))).tendsto 1
  have tends : Tendsto (fun z => F (i z * g)) (𝓝 1) (𝓝 (orbit g)) := by
    rw [← fg]
    exact (jac _ d one).2.continuousAt.tendsto.comp mul
  filter_upwards [tends.eventually covers, tends.eventually (closed.isOpen_compl.eventually_mem notin),
    mul.eventually (u.open_source.eventually_mem ug)] with z cov not src hz
  have q : e.q (i z * g) = z := by rw [e.q_mul _ _ d,one,mul_one]
  obtain ⟨x,hx,h⟩ := cov ((cast _ (e.stable _ _ d)).trans ((congrArg _ q).trans hz))
  have xu : x ∈ U := not_not.mp fun hn => not ⟨x,⟨hx,hn⟩,h⟩
  have n : e.q (N x) = 1 := (e.q_mul _ _ xu.1).trans (inv_mul_cancel _)
  have h' : F (N x) = F (i z * g) :=
    (jac _ (e.stable _ _ xu.1) n).1.trans ((a.act ..).trans h)
  have xz : N x = i z * g :=
    u.injOn xu.2 src ((eq xu.2).symm.trans (h'.trans (eq src)))
  rwa [← q, ← xz]

end Ribbon

end OAI.NumberTheory.RankCircuits.LT.Geo
