module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Stalls
import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Divide

/-!
# Calling stalls through a kiosk; closing Master

Given a kiosk's offers we can guard the jar by stalls within the mask
paid through that kiosk. Hence even intersection of the gift with the
kiosk saturates on tiny masks. By splitting, kiosk contains gift.

We assemble Master: this kiosk result with splitting and saturation,
under Provision as for Vera. (Both also use some global API instances.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Topology.Langlands

open Filter _root_.Topology Anchor MGL Set Tags.String
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}

section
variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape} [HaveLocale]

lemma footprint (b : Banner l a)
    (d : AutoSpace S.n F) (Ω : Plaque S) {g : Offset S.n F}
    (hg : g ∈ interior (Ω : Set (Offset S.n F))) (u v : Set (Offset S.n F))
    (hu : 1 ∈ interior u) (hv : g ∈ interior v) :
    ∃ p, b.Reads p ∧ p.Inside Ω ∧ p.d = d ∧
      1 ∈ interior (p.U : Set (Offset S.n F)) ∧ g ∈ interior (p.V : Set (Offset S.n F)) ∧
      closure (p.U : Set (Offset S.n F)) ⊆ u ∧ closure (p.V : Set (Offset S.n F)) ⊆ v := by
  obtain ⟨U, nu, V, nv, sub⟩ := rectangle (fun x => x.1⁻¹*x.2)
    (continuous_fst.inv.mul continuous_snd) 1 g (interior (Ω : Set (Offset S.n F)))
    (isOpen_interior.mem_nhds (by simpa using hg))
  rw [mem_interior_iff_mem_nhds] at hu hv
  have c : IsCompact ({d} : Set _) := isCompact_singleton
  obtain ⟨P, P', p, su, pU, rP⟩ := b.local_mask c (inter_mem nu hu)
  obtain ⟨Q, Q', q, sv, qV, rQ⟩ := b.local_mask c (inter_mem nv hv)
  have r : b.Reads ⟨d, P', Q'⟩ := ⟨rP d rfl, rQ d rfl⟩
  refine ⟨⟨d, P, Q⟩, r.sub ?_, ?_, rfl,
    mem_interior_iff_mem_nhds.mpr p, mem_interior_iff_mem_nhds.mpr q,
    fun _ hx => (pU hx).2, fun _ hx => (qV hx).2⟩
  · exact ⟨rfl, fun _ hx => interior_subset (su (subset_closure hx)),
      fun _ hx => interior_subset (sv (subset_closure hx))⟩
  · intro x hx y hy
    exact sub (show (x, y) ∈ _ from ⟨(pU hx).1, (qV hy).1⟩)

private def Region (l : S.Scope p) (K : Subgroup l.J) (port : Portico S) :
    Set (AutoSpace S.n F × Offset S.n F) :=
  {x | ∃ u ∈ port.U, u*x.2 ∈ port.V ∧ ∃ j ∈ K, ∃ h, x.1 = l.view port.d (u, j, h)}

private lemma regional {K : Subgroup l.J} (hK : IsCO K) (port : Portico S) {g : Offset S.n F}
    (u : 1 ∈ interior (port.U : Set (Offset S.n F)))
    (v : g ∈ interior (port.V : Set (Offset S.n F))) :
    (port.d, g) ∈ interior (Region l K port) := by
  rw [mem_interior_iff_mem_nhds] at *
  obtain ⟨W, w, T, ht, sub⟩ := rectangle (fun x => x.1*x.2)
    (continuous_fst.mul continuous_snd) 1 g (port.V : Set _) (by simpa)
  obtain ⟨N, hn, r⟩ := angle hK port.d (inter_mem w u)
  filter_upwards [prod_mem_nhds hn ht] with x hx
  obtain ⟨u, hu, h⟩ := r _ (mem_of_mem_nhds hn) x.1 hx.1
  exact ⟨u, hu.2, sub (show (u, x.2) ∈ _ from ⟨hu.1, hx.2⟩), h⟩

private lemma call {b : Banner l a} {n : Bower l a} {m : Mode n} (r : Sketch m)
    {I : Type} {U : UFrame I} {v : I → Venue l (fun _ => a)}
    {C : Set (AutoSpace S.n F)} {W : Set (Offset S.n F)}
    (hc : IsCompact C) (hw : IsCompact W) (time : b.Timed m r.H U v)
    (P : b.Stall v → Prop)
    (h : ∀ t ∈ r.list, ∀ d g, g ∈ W →
      ∃ c : b.Stall v, P c ∧ c.Reaches U r.H t ∧ c.port.d = d ∧
        1 ∈ interior (c.port.U : Set (Offset S.n F)) ∧
        g ∈ interior (c.port.V : Set (Offset S.n F))) :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → b.Stall v),
      (∀ i, P (s i)) ∧ r.Guard U C W s := by
  obtain ⟨K, hK, quiet⟩ := r.exists_quiet
  let A (t : r.list) := {c : b.Stall v // P c ∧ c.Reaches U r.H t.1}
  have aux (t : r.list) := (hc.prod hw).elim_finite_subcover
    (fun c : A t => interior (Region l K c.1.port)) (fun _ => isOpen_interior) (by
      rintro ⟨d, g⟩ ⟨_, hg⟩
      obtain ⟨c, ok, reach, rfl, u, v⟩ := h t t.2 d g hg
      exact mem_iUnion.mpr ⟨⟨c, ok, reach⟩, regional hK c.port u v⟩)
  choose D cover using aux
  let ι := Σ t, ↥(D t)
  let s (j : ι) := j.2.1.1
  refine ⟨ι, inferInstance, s, fun j => j.2.1.2.1, ?_⟩
  have reach : ∀ᶠ i in U.f, ∀ j : ι,
      ∃ y ∈ (s j).c i, Synch r.H (j.1.1 ((v i).tag b.x)) y :=
    eventually_all.mpr fun j => j.2.1.2.2
  filter_upwards [time, reach] with i hi loc
  intro t ht e he g hg
  obtain ⟨c, hc, mem⟩ := mem_iUnion₂.mp (cover ⟨t, ht⟩ (show (e, g) ∈ _ from ⟨he, hg⟩))
  obtain ⟨u, hu, hg, j, hj, v, eq⟩ := interior_subset mem
  obtain ⟨y, ym, through⟩ := loc ⟨_, c, hc⟩
  exact ⟨⟨_, c, hc⟩, y, ym, u, hu, hg, j, v, eq, quiet j hj t ht _ hi y through⟩

end

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {n : Cradle l a} {μ ρ ε : ℝ} {Ω : Plaque S}
    {m : Manifest b n μ}


section
variable {p : Provision o l} {mode : Mode (bed n)}
    (J : Jar p m mode Ω ρ) {ι : Type}


variable {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
variable {P : Placard o b T s} {U : UFrame I}
    {c : ι → b.Stall (venues T)}


variable [HaveLocale] [BT.AptAPI.{0}] [U.CI]
  {k : (actualTariff o T s U).Space} {Ω₀ : Plaque S}

lemma Jar.ring (eq : P.Equipped U m) (inv : P.Invests U μ)
    (time : b.Timed mode J.rope.sketch.H U (venues T))
    (light : mode.light ≠ none)
    (ring : P.Rings U n Ω₀ k) (sub : Ω ≤ Ω₀) :
    ρ ≤ rk (P.gift U Ω ⊓ k) := by
  let r := J.rope.sketch
  let ok (c : b.Stall (venues T)) :=
    c.Valid U ∧ c.port.Inside Ω ∧ ∀ q : Fare, q.Fits b.j → P.coupon U (c.plaint q) ≤ k
  obtain ⟨ι, ft, c, h, hc⟩ := call r (S.levels.isCompact (J.rope.tier J.k))
    J.Λ.isJordan.compact time ok (by
      intro t ht d g hg
      have good := r.good t ht
      obtain ⟨B, rfl, -⟩ := J.cm light good
      have near : b.Nears U (n.center b (venues T) B) :=
        good.nears r.pos r.margin m.bower.root time
          (s := ⟨⟨d, Ω, Ω⟩, _⟩) (n.reaches_center ..)
      obtain ⟨x, reach, port, reads, inc, rfl, u, v, q⟩ :=
        ring Ω sub B near _ r.pos d g (J.inside hg)
      exact ⟨⟨port, x⟩, ⟨⟨reads, reach.nears r.pos near⟩, inc, q⟩, reach, rfl, u, v⟩)
  have ho : J.Open U c := ⟨time, fun i => (h i).1, hc.mono (Subset.refl _) subset_closure⟩
  obtain ⟨good, bound, -⟩ := J.collected eq inv ho (fun i => (h i).2.1)
  exact bound.trans (rk_mono (Finset.sup_le fun i _ =>
    le_inf (inv.upper (good i)) ((h i.1).2.2 _ (good i).fits)))

variable (p)
include p

lemma bell (eq : P.Equipped U m) (inv : P.Invests U μ)
    (bright : n.Bright b U (venues T)) (ring : P.Rings U n Ω₀ k) (hε : 0 < ε) :
    ∀ᶠ Ω in Mask.tiny, Ω ≤ Ω₀ → budget (μ-ε) Ω ≤ rk (P.gift U Ω ⊓ k) := by
  obtain ⟨z, shine, reaches⟩ := bright
  let mode : Mode (bed n) := ⟨_, m.pos, some z, by rintro _ hz; cases hz; exact shine⟩
  filter_upwards [jars p m mode hε] with Ω h sub
  rcases (show 0 ≤ area Ω from MeasureTheory.measureReal_nonneg).eq_or_lt with he|hp
  · rw [budget, ← he, mul_zero]
    exact tariff_nonneg _
  obtain ⟨J⟩ := h hp
  refine J.ring eq inv ?_ (by simp [mode]) ring sub
  filter_upwards [Placard.Equipped.synch eq, reaches J.rope.sketch.H] with i hi hg
  exact ⟨hi, fun z hz => by cases hz; exact hg⟩

end

section

omit [GenericKit] [VelocityKit] [Serre.Available]

variable {X : Type*} [Lattice X] [Ranked X] {x : Plaque S → X}

lemma affordable
    (floor : ∀ e > 0, ∀ᶠ Λ in Mask.tiny, Λ ≤ Ω → budget (μ-e) Λ ≤ rk (x Λ))
    (hε : 0 < ε) :
    ∀ᶠ q : Finpartition Ω in atBot, Mask.deficit x (budget μ) q < ε := by
  have low : ∀ᶠ e : ℝ in 𝓝[>] 0, e * area Ω < ε :=
    mem_nhdsWithin_of_mem_nhds ((continuousAt_id.mul_const _).eventually
      (gt_mem_nhds (show id 0 * area Ω < ε by simpa)))
  obtain ⟨e, pos, small⟩ := (low.and (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin)).exists
    |>.imp fun _ h => And.intro h.right h.left
  have g := (Mask.eventually_bits Ω).mp (Mask.eventually_tiny.mp (floor e pos) Ω)
  filter_upwards [g] with q h
  calc
    _ ≤ ∑ Λ ∈ q.parts, e * area Λ := Finset.sum_le_sum fun Λ hΛ => by
      rw [budget, sub_le_comm, ← sub_mul]
      exact h _ hΛ (q.le hΛ)
    _ = e * area Ω := by rw [← Finset.mul_sum, areaAdd.sum_parts]
    _ < ε := small

variable [OrderBot X]

lemma complete_of_floor (h : Mask.Split x (budget μ))
    (floor : ∀ e > 0, ∀ᶠ Λ in Mask.tiny, budget (μ-e) Λ ≤ rk (x Λ)) :
    CompletePay x (budget μ) :=
  ⟨h, fun _ _ pos => affordable (fun e pe => (floor e pe).mono fun _ g _ => g) pos⟩

lemma le_of_floor (h : Mask.Split x (budget μ)) {k : X}
    (floor : ∀ e > 0, ∀ᶠ Λ in Mask.tiny, Λ ≤ Ω → budget (μ-e) Λ ≤ rk (x Λ ⊓ k)) :
    x Ω ≤ k := by
  classical
  apply le_trans _ (inf_le_right (a := x Ω))
  apply gap_nonpos.mp
  by_contra! g
  obtain ⟨q, hq⟩ := (affordable (x := fun Λ => x Λ ⊓ k) floor g).exists
  exact hq.not_ge (h.gap_le_deficit (h.mono.inf monotone_const) (fun _ => inf_le_left) q)

end

variable [HaveLocale] [BT.AptAPI.{0}]

theorem Provision.pinned (p : Provision o l) : Pinned o l := by
  intro a b I T s P U _ n μ cred inv K hK Ω k pay
  obtain ⟨m, eq⟩ := (P.credentials_iff U).mp cred
  apply le_of_floor (Placard.split p.shine cred.across inv)
  intro ε hε
  filter_upwards [p.pins m ε hε] with Λ h sub
  obtain ⟨ι, _, x, clear, h⟩ := h K hK
  obtain ⟨good,bound,_⟩ := h eq inv
  exact bound.trans (rk_mono (Finset.sup_le fun i _ =>
    le_inf (inv.upper (good i)) (pay _ ((good i).mono sub) (x i).fixed (clear i))))

theorem Provision.pinnedW (p : Provision o l) : PinnedW o l := by
  intro a b I T s P U _ n μ cred inv K hK W hw Ω k pay
  obtain ⟨m, eq⟩ := (P.credentials_iff U).mp cred
  apply le_of_floor (Placard.splitW p.shine cred.across inv
    ⟨1,one_pos,hw.eventually (eventually_ge_atTop _)⟩)
  have dep := inv.deploys (hw.eventually (eventually_gt_atTop 0))
  intro ε hε
  filter_upwards [p.pins m ε hε] with Λ h sub
  obtain ⟨ι, _, x, clear, h⟩ := h K hK
  obtain ⟨good,_,bound⟩ := h eq inv
  exact (bound W hw).trans (rk_mono (Finset.sup_le fun i _ =>
    le_inf (dep.upper (good i)) (pay _ ((good i).mono sub) (x i).fixed (clear i))))

theorem Provision.master (p : Provision o l) : Master o l where
  shine := p.shine
  crown {a b I T s P U} _ {n μ} cred inv := by
    obtain ⟨m, eq⟩ := (P.credentials_iff U).mp cred
    have split := Placard.split p.shine cred.across inv
    refine ⟨m.opening.native, footprint b, ?_, ⟨inv, ?_, ?_⟩,
      fun W hw => Placard.splitW p.shine cred.across inv hw, ?_⟩
    · obtain ⟨_, _, _, w, h⟩ := cred.across
      exact w.mpr (h.mono (by rintro _ ⟨_, _, g⟩; exact g.sound))
    · exact complete_of_floor split (fun _ he =>
        (floor p eq inv he).mono fun _ h => h.1)
    · intro W hw
      exact complete_of_floor (Placard.splitW p.shine cred.across inv
        ⟨1, one_pos, hw.eventually (eventually_ge_atTop _)⟩)
        (fun _ he => (floor p eq inv he).mono fun _ h => h.2 W hw)
    · exact fun bright _ _ ring => le_of_floor split (fun _ => bell p eq inv bright ring)

end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
