module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HyperbolicMarks
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArchChart
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearRoutesProof

/-!
# Archimedean uniform short itineraries with controlled pitches

Geometry for *Arithmetic estimates* Prop H.10. No arithmetic needed here. We will
run calibrating loops based at a suitable smooth point, far away
by 1 or more from all intended evaluation points in the fiber
(assuming bounded coordinates); then compare to them scalar-wise.

Uses chord path and perturbation machinery from MaskedCompletion and ShearRoutes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArchChart

open Matrix Filter _root_.Topology Metric
open scoped UpperHalfPlane

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {I : Type} [DecidableEq I] [Fintype I]
    {b : MarkedBlock P I} {E : ArchChart b} {N : ℕ} {t : T}

/-- Excursion from a stand to a Hodge vector/covector, with
a uniform bound on various costs related to calibration. -/
def Excursion (E : ArchChart b) (D : ℕ) (s : HyperbolicMarking P t) (hot : Bool) (v : I → ℤ) : Prop :=
  ∃ (g : (b.bell hot).Name) (n : ℕ) (z : Fin (n+1) → ℍ),
    let y := s.loft.mark (z (Fin.last n))
    n ≤ D ∧ z 0 = s.start ∧ y ∈ P.landing ∧
    (b.bell hot).note g y = v ∧ E.gauge hot g y ≤ D ∧
    (∀ j, ‖(s.p (z j)).val‖ ≤ D) ∧
    ∀ j : Fin n,
      SmallStep (fun w => (t, (s.p w).val)) (z j.castSucc) (z j.succ) ∧
      Real.exp (-D) ≤ dist (s.p (z j.castSucc)).val (s.p (z j.succ)).val

/-- A point chosen sufficiently far away depending on d, marked
to allow a full-rank set of excursions in both directions. -/
def ShortRoutes (E : ArchChart b) (d : ℝ) (D : ℕ) (t : T) : Prop :=
  ∃ x : P.Y, P.base x = t ∧ d ≤ ‖P.z x‖ ∧ ‖P.z x‖ ≤ D ∧
    ball (P.z x) (Real.exp (-D)) ⊆ (P.U t : Set ℂ) ∧
    ∀ s : HyperbolicMarking P t, s.atMark = x → ∀ hot,
      ∃ M : Matrix I I ℤ, M.det ≠ 0 ∧ (∀ i j, (M i j).natAbs ≤ D) ∧
        ∀ i, E.Excursion D s hot (M.col i)

section filter
variable {A : Type*} {l : Filter A} {D : A → ℕ} (hD : Tendsto D l atTop)

include hD

private lemma fit {f : A → ℝ} {c : ℝ} (hf : Tendsto f l (𝓝 c)) :
    ∀ᶠ a in l, f a ≤ D a := by
  obtain ⟨d,hd⟩ := exists_gt c
  filter_upwards [hf.eventually (ge_mem_nhds hd),
    (tendsto_natCast_atTop_atTop.comp hD).eventually (eventually_ge_atTop d)] with a h1 h2
  exact le_trans h1 h2

private lemma pay {f : A → ℝ} {c : ℝ} (hf : Tendsto f l (𝓝 c)) (hc : 0 < c) :
    ∀ᶠ a in l, Real.exp (-D a) ≤ f a :=
  ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.comp hD)).eventually_lt hf hc).mono fun _ h => h.le

private lemma excursions (h : E.Plays N) (hp : P.Punctured)
    {x : P.Y} {y : A → P.Y} (hy : Tendsto y l (𝓝 x)) (hot : Bool) :
    ∀ᶠ a in l, ∀ (t : T) (s : HyperbolicMarking P t), s.atMark = y a →
      ∃ M : Matrix I I ℤ, M.det ≠ 0 ∧ (∀ i j, (M i j).natAbs ≤ D a) ∧
        ∀ i, E.Excursion (D a) s hot (M.col i) := by
  have hs : (b.bell hot).Spans := by
    cases hot
    · exact b.spans
    · exact b.spans_dual
  obtain ⟨c,hc⟩ := ShearRoutes.exists_sings denseRange_id (hs.every hp x)
  have hmat : ∀ᶠ a in l, ∀ i j, (c.mat i j).natAbs ≤ D a :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hD.eventually (eventually_ge_atTop _)
  suffices h' : ∀ᶠ a in l, ∀ i, ∀ (t : T) (s : HyperbolicMarking P t), s.atMark = y a →
      E.Excursion (D a) s hot (c.mat.col i) by
    filter_upwards [hmat,h'] with _ hm hh t s he
    exact ⟨c.mat,c.det,hm,fun i => hh i _ _ he⟩
  refine eventually_all.mpr fun i => ?_
  obtain ⟨r,hr,-⟩ := hc i
  obtain ⟨v,hv⟩ := h.gauge_locally hot (c.name i) (P.base x)
  let loc (x : P.Y) j :=
    Stop.read id (P.z x) (P.aux (P.base x)) ((c.line i).stop j)
  have hl (j) : Tendsto (fun a => loc (y a) j) l (𝓝 (P.z (r.node j))) := by
    rw [r.coord]
    unfold loc
    cases (c.line i).stop j
    · exact (P.continuous_z.tendsto _).comp hy
    · exact ((P.aux_cont.comp P.continuous_base).tendsto _).comp hy
    · exact tendsto_const_nhds
  have hz : ∀ᶠ a in l, ∀ j, ‖loc (y a) j‖ ≤ D a :=
    eventually_all.mpr fun j => fit hD (hl j).norm
  have hd : ∀ᶠ a in l, ∀ j : Fin (c.line i).n,
      Real.exp (-D a) ≤ dist (loc (y a) j.castSucc) (loc (y a) j.succ) :=
    eventually_all.mpr fun j => pay hD ((hl _).dist (hl _))
      (dist_pos.mpr ((hr j).step ((r.over _).trans (r.over _).symm)).1)
  filter_upwards [hy.eventually hc.persist,
    ((P.continuous_base.tendsto _).comp hy).eventually hv, hz, hd,
    fit hD (tendsto_const_nhds (x := v)), hD.eventually (eventually_ge_atTop (c.line i).n)]
    with a ha hv hz hd hdv hn t s he
  obtain ⟨q,hq,hend⟩ := ha i
  obtain ⟨z,h0,hmark,hstep⟩ := s.loft.lift_run s.fleet.cover he q hq
  have eq (j) : (s.p (z j)).val = loc (y a) j := by
    rw [← s.loft.coord, hmark, q.coord]
  refine ⟨c.name i,_,z,?_⟩
  dsimp only
  rw [hmark]
  refine ⟨hn,h0,q.lands,hend,?_,fun j => by rw [eq]; exact hz j,
    fun j => ⟨hstep j, by rw [eq,eq]; exact hd j⟩⟩
  refine (hv q.target (Prod.ext (q.over _) ?_)).trans_le hdv
  exact q.lands.trans (congrArg _ (q.over _))

end filter

private lemma far (hp : P.Punctured) (d : ℝ) (t : T) :
    ∃ z ∈ P.U t, d ≤ ‖z‖ := by
  obtain ⟨_, _, _, p, -, -, h⟩ := hp
  obtain ⟨a,ha⟩ := (Set.finite_range (fun i => ‖p i t‖)).bddAbove
  obtain ⟨z,hz⟩ := NormedSpace.exists_lt_norm ℝ ℂ (max a d)
  rw [max_lt_iff] at hz
  refine ⟨z, (h _ _).mpr (fun i e => ?_), hz.2.le⟩
  subst z
  exact hz.1.not_ge (ha ⟨i, rfl⟩)

private lemma shortRoutes_local (h : E.Plays N) (hp : P.Punctured) (d : ℝ) (t : T) :
    ∀ᶠ q in atTop ×ˢ 𝓝 t, E.ShortRoutes d q.1 q.2 := by
  obtain ⟨z,hz,hd⟩ := far hp d t
  obtain ⟨U,hU,V,hV,hdom⟩ := mem_nhds_prod_iff.mp
    (P.dom.isOpen.mem_nhds (show (t,z) ∈ P.dom from hz))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨x,hx⟩ := P.exists_over hz
  obtain ⟨f,hfx,e⟩ := P.local_co x
  have hgt : Tendsto (fun q : ℕ × T => (q.2,z)) (atTop ×ˢ 𝓝 t) (𝓝 (f x)) := by
    rw [← e,hx]
    exact tendsto_snd.prodMk_nhds tendsto_const_nhds
  have hfy := (f.symm.continuousAt (f.map_source hfx)).tendsto.comp hgt
  rw [f.left_inv hfx] at hfy
  filter_upwards [tendsto_snd.eventually hU, hgt.eventually
    (f.open_target.mem_nhds (f.map_source hfx)),
    fit tendsto_fst (tendsto_const_nhds (x := ‖z‖)),
    pay tendsto_fst tendsto_const_nhds hr,
    eventually_all.mpr (excursions tendsto_fst h hp hfy)]
    with q hq hqf hqz hqr he
  let y := f.symm (q.2,z)
  have hy : P.co y = (q.2,z) := by rw [e]; exact f.right_inv hqf
  have hz : P.z y = z := congrArg Prod.snd hy
  refine ⟨y, congrArg Prod.fst hy, by rw [hz]; exact hd,
    by rw [hz]; exact hqz, ?_, fun s hs hot => he hot _ s hs⟩
  rw [hz]
  exact fun w hw => hdom (show (q.2,w) ∈ U ×ˢ V from
    ⟨hq,hb (ball_subset_ball hqr hw)⟩)

/-- Uniform D works in an entire neighborhood of the compact set. -/
theorem Plays.shortRoutes (h : E.Plays N) (hp : P.Punctured) (d : ℝ) {K : Set T} (hk : IsCompact K) :
    ∀ᶠ q in atTop ×ˢ 𝓝ˢ K, E.ShortRoutes d q.1 q.2 :=
  hk.mem_prod_nhdsSet_of_forall (fun t _ => shortRoutes_local h hp d t)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArchChart
