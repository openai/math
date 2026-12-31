module
public import OAI.NumberTheory.Langlands.Plaques.Overcast
public import OAI.NumberTheory.Langlands.Plaque.Geo.Sandwich
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Opening up the sky

For geometric (Jordan) plaques, we can become windy (closed under
open-subgroup saturation) by replacing Jordan with null-measurable.
Compact cores and tiny tubes provide the fixed-level approximation.
Thus the overcast hypothesis in our sale-transfer theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Plaque.Geo
open _root_.MeasureTheory Set Filter _root_.Topology MulOpposite

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J]

private structure Fog (G : Geo J D H) (s : Set D) : Prop where
  meas : NullMeasurableSet s G.μ
  inv (d v) : G.blur d v ∈ s ↔ d ∈ s
  smooth : ∀ᶠ j : J in 𝓝 1, (op j • ·) ⁻¹' s = s

namespace Fog

open Topology.Langlands

variable {G : Geo J D H} {s t : Set D}

private lemma empty : Fog G ∅ :=
  ⟨.empty, fun _ _ => .rfl, .of_forall fun _ => rfl⟩

private lemma compl (hs : Fog G s) : Fog G sᶜ :=
  ⟨hs.meas.compl, fun d v => not_congr (hs.inv d v),
   hs.smooth.mono (fun _ h => by rw [preimage_compl,h])⟩

private lemma union (hs : Fog G s) (ht : Fog G t) : Fog G (s ∪ t) :=
  ⟨hs.meas.union ht.meas, fun d v => or_congr (hs.inv d v) (ht.inv d v),
   (hs.smooth.and ht.smooth).mono (fun _ h => by rw [preimage_union,h.1,h.2])⟩

private lemma alg : IsSetAlgebra {s | Fog G s} :=
  ⟨empty,fun _ => compl,fun _ _ => union⟩

variable [TopologicalSpace D] {P : Plaques J D}

private lemma of_large [BorelSpace D] (sw : G.Sandwich P) (hs : s ∈ P.large) : Fog G s :=
  ⟨nullMeasurableSet_of_null_frontier (sw.null hs),
    fun d v => Set.ext_iff.mp (sw.invariant hs v) d,
    P.smooth hs⟩

variable [Group H] [TopologicalSpace H]

private lemma trans [IsTopologicalGroup J] (ok : G.OK) (hs : Fog G s) (j : J) :
    Fog G ((op j • ·) ⁻¹' s) := by
  refine ⟨hs.meas.preimage (ok.smul_measure j).quasiMeasurePreserving, ?_, ?_⟩
  · intro d v
    rw [mem_preimage, ← ok.blur_smul]
    exact hs.inv ..
  have t : Tendsto (fun k => j⁻¹ * k * j) (𝓝 1) (𝓝 1) := by
    simpa using (show Continuous (fun k => j⁻¹ * k * j) by fun_prop).tendsto (1:J)
  filter_upwards [t.eventually hs.smooth] with k hk
  ext d
  have e := Set.ext_iff.mp hk (op j • d)
  simpa [← mul_smul, ← op_mul,mul_assoc] using e

private lemma wind [IsTopologicalGroup J] [SecondCountableTopology J] (ok : G.OK)
    (W : Subgroup J) (ho : IsOpen (W : Set J)) (hs : Fog G s) :
    Fog G (Plaques.windy W s) := by
  refine ⟨?_, ?_, ?_⟩
  · have : SecondCountableTopology W :=
      inferInstanceAs (SecondCountableTopology ↥(W : Set J))
    let f := TopologicalSpace.denseSeq W
    have he : Plaques.windy W s = ⋃ n, (op (f n : J) • ·) ⁻¹' s := by
      ext x
      rw [mem_iUnion]
      refine ⟨?_, fun ⟨n,h⟩ => ⟨_,(f n).2,h⟩⟩
      rintro ⟨j,hj,h⟩
      have t : Tendsto (fun k : W => j⁻¹ * k) (𝓝 ⟨j,hj⟩) (𝓝 (1:J)) := by
        simpa using (show Continuous (fun k : W => j⁻¹ * k) by fun_prop).tendsto ⟨j,hj⟩
      obtain ⟨n,hn⟩ := TopologicalSpace.denseRange_denseSeq W |>.mem_nhds (t.eventually hs.smooth)
      have e := (Set.ext_iff.mp hn _).mpr h
      exact ⟨n,by simpa [← mul_smul, ← op_mul] using e⟩
    rw [he]
    exact .iUnion fun n => hs.meas.preimage (ok.smul_measure _).quasiMeasurePreserving
  · intro d v
    unfold Plaques.windy
    simp only [mem_ofPred, ← ok.blur_smul, hs.inv]
  filter_upwards [ho.mem_nhds W.one_mem] with j hj
  ext x
  constructor
  · rintro ⟨k,hk,h⟩
    exact ⟨_,W.mul_mem hj hk,by simpa [mul_smul] using h⟩
  · rintro ⟨k,hk,h⟩
    exact ⟨_,W.mul_mem (W.inv_mem hj) hk,by simpa [← mul_smul, ← op_mul] using h⟩

variable [IsTopologicalGroup J]

private noncomputable def sky (ok : G.OK) (P : Plaques J D) : Plaques J D := by
  letI := ok.prob
  exact {
    large := {s | Fog G s}
    small := {s | Fog G s ∧ ∃ t ∈ P.small, s ⊆ t}
    alg := alg
    ring := {
      empty_mem := ⟨empty,∅,P.ring.empty_mem,Subset.rfl⟩
      union_mem := by
        rintro _ _ ⟨hs,u,hu,su⟩ ⟨ht,v,hv,tv⟩
        exact ⟨union hs ht,_,P.ring.union_mem hu hv,union_subset_union su tv⟩
      sdiff_mem := by
        rintro _ _ ⟨hs,u,hu,su⟩ ⟨ht,_⟩
        exact ⟨alg.sdiff_mem hs ht,u,hu,sdiff_subset.trans su⟩
    }
    sub := fun _ => And.left
    mono := fun hs ⟨_,u,hu,tu⟩ st => ⟨hs,u,hu,st.trans tu⟩
    trans := fun hs => trans ok hs
    trans_small := fun ⟨hs,u,hu,su⟩ j =>
      ⟨trans ok hs j,_,P.trans_small hu j,preimage_mono su⟩
    smooth := fun hs => Fog.smooth hs
    μ := G.μ.real
    nonneg := fun _ => measureReal_nonneg
    total := by simp
    add := fun _ ht hd => measureReal_union₀ (Fog.meas ht) hd.aedisjoint
    invariant := fun hs j => (ok.smul_measure j).measureReal_preimage (Fog.meas hs)
  }

variable [T2Space J] [LocallyCompactSpace J] [SecondCountableTopology J] [BorelSpace J]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]
  [Nonempty D]

private lemma footprint (ok : G.OK) {K : Subgroup J} (hK : IsCO K) (hs : Fog G s)
    (fix : Plaques.Fixed K s) {o : Set D} (ho : IsOpen o) (sub : s ⊆ o) (x) (hx : x ∈ s) :
    ∃ u ∈ G.plaques.large, Plaques.Fixed K u ∧ IsOpen u ∧ u ⊆ o ∧ x ∈ u := by
  let := ok.compact
  have a : ({1} : Set H) ×ˢ ((K : Set J) ×ˢ univ) ⊆ G.view x ⁻¹' o := by
    rintro ⟨_,j,v⟩ ⟨rfl,hj,_⟩
    apply sub
    simp only [Geo.view,ok.shift_one,hs.inv]
    exact (Set.ext_iff.mp (fix j hj) x).mpr hx
  obtain ⟨u,v,ou,-,h1,incl,land⟩ := generalized_tube_lemma isCompact_singleton
    (hK.isCompact.prod isCompact_univ) (ho.preimage (ok.continuous_view x)) a
  obtain ⟨m,om,h1m,mup,-⟩ := ok.open_tiny hK x (ou.mem_nhds (h1 rfl))
  let b : G.Foot := ⟨x,m⟩
  refine ⟨b.tube K,(ok.matches.large _).mpr (ok.small_tube hK b).1,
    ok.fixed_tube b K,ok.tube_open hK.isOpen om,?_,?_⟩
  · intro y hy
    obtain ⟨h,hh,j,hj,k,rfl⟩ := b.mem_tube.mp hy
    exact land (a := (h,j,k)) ⟨mup (subset_closure hh),incl ⟨hj,trivial⟩⟩
  · exact b.mem_tube.mpr ⟨1,h1m,1,K.one_mem,1,ok.view_one x⟩

private lemma cover (ok : G.OK) {K : Subgroup J} (hK : IsCO K) (hs : Fog G s)
    (fix : Plaques.Fixed K s) {c o : Set D}
    (hc : IsCompact c) (ho : IsOpen o) (cs : c ⊆ s) (so : s ⊆ o) :
    ∃ u ∈ G.plaques.large, Plaques.Fixed K u ∧ c ⊆ u ∧ u ⊆ o := by
  choose f m fx op incl mem using fun x : c =>
    footprint ok hK hs fix ho so x (cs x.2)
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover f op
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩)
  refine ⟨_,G.plaques.alg.biUnion_mem t (fun i _ => m i),?_,ht,
    iUnion₂_subset fun i _ => incl i⟩
  intro j hj
  simp only [preimage_iUnion,fun i => fx i j hj]

private theorem cloud (ok : G.OK) (sw : G.Sandwich P) : P.Overcast (sky ok P) where
  large _ h := of_large sw h
  small _ h := ⟨of_large sw (P.sub h),_,h,Subset.rfl⟩
  mass s := (sw.mass s).symm
  dense r ε he := by
    let := ok.prob
    have hs : Fog G r.S := r.large
    have pos := half_pos he
    have ep := (ENNReal.ofReal_pos.mpr pos).ne'
    obtain ⟨a, ar, ma, eq⟩ := hs.meas.exists_measurable_subset_ae_eq
    obtain ⟨c, ca, hc, ec⟩ := ma.exists_isCompact_lt_add (measure_ne_top G.μ _) ep
    have cs := ca.trans ar
    rw [measure_congr eq] at ec
    obtain ⟨o, so, ho, eo⟩ := r.S.exists_isOpen_lt_of_lt _ ec
    have co := cs.trans so
    have err : G.μ (o \ c) < ENNReal.ofReal (ε/2) := by
      apply (ENNReal.add_lt_add_iff_left (measure_ne_top G.μ c)).mp
      rwa [measure_sdiff co hc.measurableSet.nullMeasurableSet (measure_ne_top G.μ _),
        add_tsub_cancel_of_le (measure_mono co)]
    obtain ⟨u,hu,fix,cu,uo⟩ := cover ok ⟨r.compactK,r.openK⟩ hs r.fixed hc ho cs so
    have uc : G.μ (r.S \ u) < ENNReal.ofReal (ε/2) :=
      (measure_mono (sdiff_subset_sdiff so cu)).trans_lt err
    have ou : G.μ (u \ r.S) < ENNReal.ofReal (ε/2) :=
      (measure_mono (sdiff_subset_sdiff uo cs)).trans_lt err
    refine ⟨u, sw.large ((ok.matches.large _).mp hu), fix, ?_⟩
    change (G.μ _).toReal + (G.μ _).toReal < ε
    rw [← add_halves ε]
    exact add_lt_add (ENNReal.toReal_lt_of_lt_ofReal uc)
      (ENNReal.toReal_lt_of_lt_ofReal ou)

end Fog

variable [TopologicalSpace D] [Group H] [TopologicalSpace H] [IsTopologicalGroup J]
  {G : Geo J D H}
variable [T2Space J] [LocallyCompactSpace J] [SecondCountableTopology J] [BorelSpace J]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]
  [Nonempty D]

theorem Sandwich.overcast_strong {P : Plaques J D} (ok : G.OK) (sw : G.Sandwich P) :
    ∃ Q, P.Overcast Q ∧ Q.Windy ∧
      ∀ s ∈ Q.small, ∃ t ∈ P.small, s ⊆ t :=
  ⟨_, Fog.cloud ok sw, fun W h _ => Fog.wind ok W h, fun _ hs => hs.2⟩

theorem OK.overcast_strong (ok : G.OK) :
    ∃ Q, G.plaques.Overcast Q ∧ Q.Windy ∧
      ∀ s ∈ Q.small, ∃ t ∈ G.plaques.small, s ⊆ t :=
  Sandwich.overcast_strong ok ok.matches.sandwich

/-- The geometric plaque algebra admits an overcast, windy refinement. -/
theorem OK.overcast (ok : G.OK) :
    ∃ Q, G.plaques.Overcast Q ∧ Q.Windy :=
  let ⟨Q,h,w,_⟩ := ok.overcast_strong
  ⟨Q,h,w⟩

end OAI.NumberTheory.Langlands.Plaque.Geo
