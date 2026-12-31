module

public import OAI.NumberTheory.Langlands.Plaque.Geo.Track
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Meter for labels with coupled offsets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Plaque.Geo.OK

open _root_.MeasureTheory Set MulOpposite Filter

variable {J D H : Type} [Group J] [Group H] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]
  [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [Nonempty D] [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]
  {G : Geo J D H} (ok : G.OK) {Ω : Set H}

set_option linter.unusedSectionVars false

include ok

lemma leg_trans (j : J) (z : G.Track Ω) (b) :
    Track.leg b (op j • z) = op j • Track.leg b z := by
  cases b
  · rfl
  · exact ok.shift_smul ..

private lemma leg_pre (j : J) (b) (s : Set D) :
    (op j • ·) ⁻¹' (Track.leg b ⁻¹' s) =
      (Track.leg b ⁻¹' ((op j • ·) ⁻¹' s) : Set (G.Track Ω)) := by
  ext
  simp [ok.leg_trans]

lemma goodTracks (h : Ω.Nonempty) : G.GoodTracks (G.tracks h) := by
  apply tracks_of_exists
  let := ok.prob
  let L : Set (Set (G.Track Ω)) := {s | G.Ticket s}
  have alg : IsSetAlgebra L :=
    ⟨Ticket.leg false G.plaques.alg.empty_mem,fun _ => Ticket.compl,fun _ _ => Ticket.union⟩
  have tr {s : Set (G.Track Ω)} (hs : G.Ticket s) (j : J) :
      G.Ticket ((op j • ·) ⁻¹' s) := by
    induction hs with
    | leg b ha =>
      rw [ok.leg_pre]
      exact .leg b (G.plaques.trans ha j)
    | compl _ ih => exact ih.compl
    | union _ _ ih ih' => exact ih.union ih'
  obtain ⟨g,hg⟩ := h
  let cut (d : D) : G.Track Ω := ⟨d,g,hg⟩
  have me {s} (hs : G.Ticket s) : MeasurableSet (cut ⁻¹' s) := by
    induction hs with
    | leg b ha =>
      refine ((ok.matches.large _).mp ha).measurableSet.preimage (f := Track.leg b ∘ cut) ?_
      cases b
      · exact measurable_id
      · exact ok.continuous_shift.measurable.comp (measurable_id.prodMk measurable_const)
    | compl _ ih => exact ih.compl
    | union _ _ ih ih' => exact ih.union ih'
  refine ⟨{
    large := L
    small := {s | G.Ticket s ∧ ∃ t ∈ G.plaques.small,
      s ⊆ Track.left ⁻¹' t ∪ Track.right ⁻¹' t}
    alg := alg
    ring := ?_
    sub := fun _ hs => hs.1
    mono := ?_
    trans := @tr
    trans_small := ?_
    smooth := ?_

    μ := fun s => G.μ.real (cut ⁻¹' s)
    nonneg := fun _ => measureReal_nonneg
    total := by simp
    add := fun _ ht d => measureReal_union (d.preimage cut) (me ht)
    invariant := ?_
  }, fun _ => .rfl, fun _ => .rfl⟩
  · constructor
    · exact ⟨alg.empty_mem,∅,G.plaques.ring.empty_mem,empty_subset _⟩
    · rintro s t ⟨hs,u,hu,su⟩ ⟨ht,v,hv,tv⟩
      refine ⟨hs.union ht,u∪v,G.plaques.ring.union_mem hu hv,(union_subset_union su tv).trans ?_⟩
      rw [preimage_union,preimage_union]
      exact (union_union_union_comm _ _ _ _).subset

    · rintro s t ⟨hs,u,hu,su⟩ ⟨ht,_⟩
      exact ⟨alg.isSetRing.sdiff_mem hs ht,u,hu,sdiff_subset.trans su⟩
  · rintro _ _ hs ⟨_,u,hu,tu⟩ st
    exact ⟨hs,u,hu,st.trans tu⟩
  · rintro s ⟨hs,t,ht,st⟩ j
    refine ⟨tr hs j,_,G.plaques.trans_small ht j,?_⟩
    change _ ⊆ Track.leg false ⁻¹' _ ∪ Track.leg true ⁻¹' _
    rw [← ok.leg_pre,← ok.leg_pre]
    exact preimage_mono st
  · intro s hs
    change G.Ticket s at hs
    induction hs with
    | leg b hs =>
      filter_upwards [G.plaques.smooth hs] with j hj
      rw [ok.leg_pre,hj]
    | compl _ ih => filter_upwards [ih] with j hj; rw [preimage_compl,hj]

    | union _ _ ih ih' => filter_upwards [ih,ih'] with j ha hb; rw [preimage_union,ha,hb]
  · intro s hs j
    change G.μ.real ((op j • ·) ⁻¹' (cut ⁻¹' s)) = _
    have hp : MeasurePreserving (op j • ·) G.μ G.μ := by simpa [ok.as_smul] using ok.invariant (1,j,1)
    exact hp.measureReal_preimage (me hs).nullMeasurableSet


lemma track_leg_large (h : Ω.Nonempty) (b) {s} (hs : s ∈ G.plaques.large) :
    Track.leg b ⁻¹' s ∈ (G.tracks h).large :=
  ((ok.goodTracks h).large _).mpr (.leg b hs)

lemma track_leg_small (h : Ω.Nonempty) (b) {s} (hs : s ∈ G.plaques.small) :
    Track.leg b ⁻¹' s ∈ (G.tracks h).small := by
  refine ((ok.goodTracks h).small _).mpr ⟨.leg b (G.plaques.sub hs),s,hs,?_⟩
  cases b
  · exact subset_union_left
  · exact subset_union_right

lemma ticket_bits {s : Set (G.Track Ω)} (hs : G.Ticket s) :
    ∃ t : Finset (Set D), (∀ u ∈ t, u ∈ G.plaques.large) ∧
      ∀ z z' : G.Track Ω, (∀ u ∈ t, ∀ b, Track.leg b z ∈ u ↔ Track.leg b z' ∈ u) →
        (z ∈ s ↔ z' ∈ s) := by
  classical
  induction hs with
  | @leg b u hu =>
    refine ⟨{u}, by simpa, fun z z' e => e u (by simp) b⟩
  | compl _ ih =>
    obtain ⟨t,h,H⟩ := ih
    exact ⟨t,h,fun z z' e => not_congr (H z z' e)⟩
  | union _ _ ih ih' =>
    obtain ⟨t,h,H⟩ := ih
    obtain ⟨u,h',H'⟩ := ih'

    exact ⟨t∪u,fun _ e => (Finset.mem_union.mp e).elim (h _) (h' _), fun z z' e =>
      or_congr (H _ _ (fun x hx => e x (Finset.mem_union_left _ hx)))
        (H' _ _ (fun x hx => e x (Finset.mem_union_right _ hx)))⟩

variable {s t : Set (G.Track Ω)} {k : Jordan G.ν}

lemma charge_mem (hk : (k : Set H) ⊆ Ω) (d : D) {g : H} (hg : g ∈ k) :
    (d,g) ∈ G.chargeSet k s ↔ (⟨d,g,hk hg⟩ : G.Track Ω) ∈ s := by
  exact ⟨fun h => h.2.choose_spec,fun h => ⟨hg,_,h⟩⟩

lemma charge_sub : G.chargeSet k s ⊆ univ ×ˢ (k : Set H) :=
  fun _ h => ⟨trivial,h.1⟩

lemma charge_univ (hk : (k : Set H) ⊆ Ω) :
    G.chargeSet k (univ : Set (G.Track Ω)) = univ ×ˢ (k : Set H) :=
  Subset.antisymm ok.charge_sub (by rintro ⟨d,g⟩ hg; exact (ok.charge_mem hk d hg.2).mpr trivial)

lemma charge_fin : (G.μ.prod G.ν) (G.chargeSet k s) ≠ ⊤ := by
  let := ok.prob; let := ok.isHaarMeasure
  apply (lt_of_le_of_lt (measure_mono ok.charge_sub) ?_).ne
  rw [Measure.prod_prod]
  simpa using k.isJordan.measure_lt_top

lemma charge_union :
    G.chargeSet k (s ∪ t) = G.chargeSet k s ∪ G.chargeSet k t := by
  ext
  simp [chargeSet, exists_or, and_or_left]

lemma charge_leg (hk : (k : Set H) ⊆ Ω) (u : Set D) (b) :
    G.chargeSet k ((Track.leg b : G.Track Ω → D) ⁻¹' u) =
      (univ ×ˢ (k : Set H)) ∩
        ((if b then Function.uncurry G.shift else Prod.fst) ⁻¹' u) := by
  ext ⟨d,g⟩
  by_cases h : g ∈ k
  · rw [ok.charge_mem hk _ h]
    cases b <;> simp [Track.leg,h,Track.right,Function.uncurry]
  · exact iff_of_false (fun e => h e.1) (fun e => h e.1.2)

lemma charge_meas (hk : (k : Set H) ⊆ Ω) (hs : G.Ticket s) :
    MeasurableSet (G.chargeSet k s) := by
  induction hs with
  | leg b hu =>
    rw [ok.charge_leg hk]
    refine (.inter (.prod .univ k.measurableSet)
      (((ok.matches.large _).mp hu).measurableSet.preimage ?_))
    split
    · exact ok.continuous_shift.measurable
    · exact measurable_fst
  | union _ _ ih ih' =>
    rw [ok.charge_union]; exact ih.union ih'
  | compl _ ih =>
    convert (MeasurableSet.univ.prod k.measurableSet).diff ih using 1
    ext ⟨d,g⟩
    by_cases h : g ∈ k
    · rw [ok.charge_mem hk _ h,Set.mem_sdiff,ok.charge_mem hk _ h]
      simp [h]
    · exact iff_of_false (fun e => h e.1) (fun e => h e.1.2)


lemma fare_nonneg : 0 ≤ G.fare k s := measureReal_nonneg

lemma fare_union (hk : (k : Set H) ⊆ Ω) (ht : G.Ticket t) (d : Disjoint s t) :
    G.fare k (s ∪ t) = G.fare k s + G.fare k t := by
  let := ok.isHaarMeasure
  simp only [fare_eq]
  rw [ok.charge_union]
  refine measureReal_union ?_ (ok.charge_meas hk ht) ok.charge_fin ok.charge_fin
  apply disjoint_left.mpr
  rintro _ ⟨_,_,hs⟩ ⟨_,_,ht⟩
  exact disjoint_left.mp d hs ht

lemma fare_leg (hk : (k : Set H) ⊆ Ω) (b : Bool) {u : Set D} (hu : u ∈ G.plaques.large) :
    G.fare k ((Track.leg b : G.Track Ω → D) ⁻¹' u) =
      G.plaques.μ u * G.ν.real k := by
  let := ok.prob; let := ok.isHaarMeasure
  rw [fare_eq,Measure.real,Measure.prod_apply_symm (ok.charge_meas hk (Ticket.leg b hu)),
    ok.matches.μ]
  suffices he : ∀ g, G.μ ((fun d => (d,g)) ⁻¹' G.chargeSet k
      ((Track.leg b : G.Track Ω → D) ⁻¹' u)) = (k:Set H).indicator (fun _ => G.μ u) g by
    simp_rw [he]
    rw [lintegral_indicator k.measurableSet, setLIntegral_const, ENNReal.toReal_mul]
    rfl
  intro g
  by_cases h : g ∈ k
  · rw [indicator_of_mem h]
    have eq := ok.invariant ((if b then g else 1),1,1)
    convert eq.measure_preimage ((ok.matches.large _).mp hu).measurableSet.nullMeasurableSet using 2

    ext d
    rw [mem_preimage,ok.charge_mem hk _ h]
    cases b <;> simp [Track.leg,Track.right,ok.as_shift,ok.shift_one]
  · rw [indicator_of_notMem h]
    convert measure_empty (μ := G.μ) using 2
    exact eq_empty_iff_forall_notMem.mpr fun _ e => h e.1

lemma fare_total (hk : (k : Set H) ⊆ Ω) :
    G.fare k (univ : Set (G.Track Ω)) = G.ν.real k := by
  simpa [G.plaques.total] using ok.fare_leg hk false G.plaques.alg.univ_mem

lemma fare_trans (hk : (k : Set H) ⊆ Ω) (hs : G.Ticket s) (j : J) :
    G.fare k ((op j • ·) ⁻¹' s) = G.fare k s := by
  let := ok.prob; let := ok.isHaarMeasure
  have hp : MeasurePreserving (op j • ·) G.μ G.μ := by simpa [ok.as_smul] using ok.invariant (1,j,1)
  have hp' := hp.prod (MeasurePreserving.id G.ν)
  rw [fare_eq, fare_eq]
  exact hp'.measureReal_preimage (ok.charge_meas hk hs).nullMeasurableSet

lemma fare_ext (he : ∀ z : G.Track Ω, z.g ∈ k → (z ∈ s ↔ z ∈ t)) :
    G.fare k s = G.fare k t := by
  let := ok.isHaarMeasure
  simp only [fare_eq]
  congr 1
  ext
  exact ⟨fun ⟨hg,h,hs⟩ => ⟨hg,h,(he _ hg).mp hs⟩,
    fun ⟨hg,h,ht⟩ => ⟨hg,h,(he _ hg).mpr ht⟩⟩


lemma fare_bot : G.fare ⊥ s = 0 := by
  let := ok.isHaarMeasure
  simp only [fare_eq]
  convert measureReal_empty using 2
  exact eq_empty_iff_forall_notMem.mpr fun _ e => e.1

lemma fare_add (hs : G.Ticket s) {k' : Jordan G.ν} (hk' : (k' : Set H) ⊆ Ω)
    (d : Disjoint k k') :
    G.fare (k ⊔ k') s = G.fare k s + G.fare k' s := by
  have h : G.chargeSet (k ⊔ k' : Jordan _) s = G.chargeSet k s ∪ G.chargeSet k' s := by
    ext; simp [chargeSet,or_and_right]
  let := ok.isHaarMeasure
  simp only [fare_eq]
  rw [h]
  refine measureReal_union ?_ (ok.charge_meas hk' hs) ok.charge_fin ok.charge_fin
  exact disjoint_left.mpr fun _ hx hy => (Jordan.disjoint.mp d).notMem_of_mem_left hx.1 hy.1

end OAI.NumberTheory.Langlands.Plaque.Geo.OK
