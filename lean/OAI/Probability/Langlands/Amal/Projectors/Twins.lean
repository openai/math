module

public import OAI.Probability.Langlands.Amal.Projectors.Globe
public import OAI.Probability.Langlands.Amal.Bridge
public import OAI.NumberTheory.Langlands.Port.TensorLaws
import OAI.NumberTheory.Langlands.Port.EndRank
import OAI.NumberTheory.Langlands.Meter.Cell

/-!
# Paired labels

For a matching auxiliary coefficient on each side of a bridge we
relate labels via the `rel` on endomorphisms, applied to projectors.
Closedness lets us check this on generators. Equality and commutation
transport along this relation.
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal.Projectors

open NumberTheory.Langlands

open _root_.MeasureTheory Filter Set MeasurableSpace Meter Port
open scoped Ac _root_.Topology

variable {A B : Ac.{0}}
  [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
  {j : TFun A B} {prob : List (ℕ × ℕ) → ℝ}
  (b : Bridge j prob)
  {G H : Type} [MeasurableSpace G] [MeasurableSpace H]

section

private theorem prism_tendsto {X : A} (m : Stamp X G)
    (u : ℕ → Set G) (hu : ∀ i, MeasurableSet (u i)) (h : Monotone u) :
    Tendsto (fun i => prism m (u i)) atTop (𝓝 (prism m (⋃ i, u i))) := by
  let U := ⋃ i, u i
  have hU : MeasurableSet U := .iUnion hu
  have h₁ : Tendsto (fun i => m.measure.real (u i)) atTop (𝓝 (m.measure.real U)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop h)
  have h₂ := (tendsto_const_nhds (x := m.measure.real U)).sub h₁
  rw [sub_self] at h₂
  rw [tendsto_iff_dist_tendsto_zero]
  refine h₂.congr (fun i => ?_)
  have hi : u i ⊆ U := subset_iUnion _ _
  have eq : m.proj (U \ u i) = m.proj U - m.proj (u i) := by
    rw [sdiff_eq, proj_inter _ hU (hu i).compl, proj_compl _ (hu i), Mor.seq_sub,
      Mor.seq_aid, ← proj_inter _ hU (hu i), inter_eq_right.mpr hi]
  rw [← measureReal_sdiff hi (hu i), m.measureReal_apply (hU.diff (hu i)),
    (WireSys.ofCategory A).rk_bot, sub_zero, ← proj_range, eq, dist_comm]
  rfl

end

variable {X : A} {Y : B}

abbrev placeIso (d : IsoA Y (j X)) : Port (b.pin ⊗ₒ Y) (b.pin ⊗ₒ j X) :=
  (Port.refl b.pin).tensor (ofIso d)


def Link (d : IsoA Y (j X)) (s : Mor (b.row ⊗ₒ X) (b.row ⊗ₒ X))
    (t : Mor (b.pin ⊗ₒ Y) (b.pin ⊗ₒ Y)) : Prop :=
  b.rel X s ((placeIso b d).insert t)

section ops

omit [TensorMeasured A] [TensorMeasured B]

theorem Link.one (d : IsoA Y (j X)) : Link b d (aid _) (aid _) := by
  rw [Link,insert_aid]
  have h := b.rel_ext (aid X)
  rw [tMap_aid, AF.map_aid, tMap_aid] at h
  exact h

variable {b} {d : IsoA Y (j X)}
  {s s' : Mor (b.row ⊗ₒ X) (b.row ⊗ₒ X)} {t t' : Mor (b.pin ⊗ₒ Y) (b.pin ⊗ₒ Y)}

theorem Link.sub (h : Link b d s t) (k : Link b d s' t') :
    Link b d (s-s') (t-t') := by
  rw [Link,map_sub]
  exact b.rel_sub h k

theorem Link.seq (h : Link b d s t) (k : Link b d s' t') :
    Link b d (s ≫ₐ s') (t ≫ₐ t') := by
  rw [Link,insert_seq]
  exact b.rel_seq h k

theorem Link.zero : Link b d 0 0 := by
  simpa only [sub_self] using (Link.one b d).sub (Link.one b d)

end ops

section metric

omit [TensorMeasured A]

variable (d : IsoA Y (j X))

private theorem place_dist (t t' : Mor (b.pin ⊗ₒ Y) (b.pin ⊗ₒ Y)) :
    dist ((placeIso b d).insert t) ((placeIso b d).insert t') = dist t t' := by
  rw [Mor.dist_eq, Mor.dist_eq, ← map_sub]
  exact rk_insert_eq _ ((len B).iso ((IsoA.refl _).tensor d)) _

theorem link_closed : IsClosed { z | Link b d (Prod.fst z) (Prod.snd z) } := by
  have h : Isometry (placeIso b d).insert := isometry_iff_dist_eq.mpr (place_dist b d)
  exact (b.rel_closed X).preimage
    (continuous_fst.prodMk (h.continuous.comp continuous_snd))

variable {b d}
  {s s' : Mor (b.row ⊗ₒ X) (b.row ⊗ₒ X)} {t t' : Mor (b.pin ⊗ₒ Y) (b.pin ⊗ₒ Y)}

theorem Link.matching (h : Link b d s t) (k : Link b d s' t') : s = s' ↔ t = t' := by
  have he := b.rel_rk (h.sub k)
  rw [map_sub] at he
  rw [← dist_eq_zero, ← dist_eq_zero (x := t), ← place_dist b d, Mor.dist_eq, Mor.dist_eq, he]

end metric

def Twins (d : IsoA Y (j X)) (m : Stamp (b.row ⊗ₒ X) G) (n : Stamp (b.pin ⊗ₒ Y) G) :
    Prop :=
  ∀ D, Link b d (prism m D) (prism n D)

variable {b} {d : IsoA Y (j X)}
  {m : Stamp (b.row ⊗ₒ X) G} {n : Stamp (b.pin ⊗ₒ Y) G}

theorem Twins.check (h : ∀ D, MeasurableSet D → Link b d (prism m D) (prism n D)) :
    Twins b d m n := by
  intro D
  by_cases hd : MeasurableSet D
  · exact h D hd
  unfold prism
  rw [proj_not_meas _ hd, proj_not_meas _ hd]
  exact Link.zero

theorem Twins.generate {C : Set (Set G)} (hc : generateFrom C = ‹MeasurableSpace G›)
    (h : ∀ D ∈ C, Link b d (prism m D) (prism n D)) :
    Twins b d m n := by
  unfold prism at h
  apply check
  unfold prism
  refine event_induction hc _ h ?_ ?_ ?_ ?_
  · rw [proj_empty,proj_empty]
    exact Link.zero
  · intro s hs h₁
    rw [proj_compl _ hs, proj_compl _ hs]
    exact (Link.one b d).sub h₁
  · intro s t hs ht h₁ h₂
    rw [proj_union _ hs ht, proj_union _ hs ht, proj_inter _ hs ht, proj_inter _ hs ht]
    exact Link.sub (by simpa using h₁.sub (Link.zero.sub h₂)) (h₁.seq h₂)
  · intro u hu hmono hh
    exact (link_closed b d).mem_of_tendsto
      ((prism_tendsto m u hu hmono).prodMk_nhds (prism_tendsto n u hu hmono))
      (Eventually.of_forall hh)

theorem Twins.map (h : Twins b d m n) (f : G → H) (hf : Measurable f) :
    Twins b d (m.map f hf) (n.map f hf) := by
  refine check (fun D hd => ?_)
  unfold prism
  rw [proj_map _ _ hd,proj_map _ _ hd]
  exact h _

theorem Twins.matching {m' n'} (h : Twins b d m n) (h' : Twins b d m' n') :
    m = m' ↔ n = n' :=
  ⟨fun e => prism_ext (fun D _ => ((h D).matching (h' D)).mp (by rw [e])),
    fun e => prism_ext (fun D _ => ((h D).matching (h' D)).mpr (by rw [e]))⟩

variable {m' : Stamp (b.row ⊗ₒ X) H} {n' : Stamp (b.pin ⊗ₒ Y) H}

theorem Twins.comm (h : Twins b d m n) (h' : Twins b d m' n') (hc : m.Commute m') :
    n.Commute n' :=
  commute_of_prism fun D E =>
    (((h D).seq (h' E)).matching ((h' E).seq (h D))).mp (hc.proj D E)

private theorem first {X : A} {m : Stamp X G} {m' : Stamp X H}
    (h : m.Joint m') (D) (hd : MeasurableSet D) :
    prism (m.prod m') (Prod.fst ⁻¹' D) = prism m D := by
  rw [prism, ← proj_map _ measurable_fst hd]
  exact congrArg (Meter.proj · D) h.fst_prod

private theorem second {X : A} {m : Stamp X G} {m' : Stamp X H}
    (h : m.Joint m') (D) (hd : MeasurableSet D) :
    prism (m.prod m') (Prod.snd ⁻¹' D) = prism m' D := by
  rw [prism, ← proj_map _ measurable_snd hd]
  exact congrArg (Meter.proj · D) h.snd_prod

theorem Twins.prod (h : Twins b d m n) (h' : Twins b d m' n')
    (hx : m.Joint m') (hy : n.Joint n') :
    Twins b d (m.prod m') (n.prod n') := by
  apply generate generateFrom_prod_cylinders
  rintro _ (⟨D,hd,rfl⟩|⟨D,hd,rfl⟩)
  · rw [first hx _ hd, first hy _ hd]
    exact h _
  · rw [second hx _ hd, second hy _ hd]
    exact h' _

end OAI.Probability.Langlands.Amal.Projectors
