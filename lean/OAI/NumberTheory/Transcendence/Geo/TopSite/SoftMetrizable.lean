module

public import OAI.NumberTheory.Transcendence.Geo.TopSite.Compute
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Soft resolution computes sections on opens

In metrizable spaces. We use the `Patchable` local solving lemma on
an increasing sequence of closed sets exhausting the open set.
-/

public section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Topology Set

variable {X : Type} [TopologicalSpace X]

/-- The locus where a sheaf has at least one element. -/
@[expose] def Sh.nonemptyOpen (U : Sh (TopSite X)) : Opens X where
  carrier := {x | Nonempty (U x)}
  is_open' := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨a⟩
    obtain ⟨V,h,s,_⟩ := U.sheets.exists_good a
    exact ⟨V,fun y hy => ⟨s y ⟨hy⟩⟩,V.isOpen,h.down⟩

namespace CxSh

variable {A : CxSh (TopSite X)} {U : Sh (TopSite X)} {i : ℤ}

lemma section_regOn (hu : ∀ x, Subsingleton (U x)) (s : (A.sectionCx U).E i) :
    ∃ g, (A.sheets i).RegOn U.nonemptyOpen g ∧
      ∀ x u, g x = (A.sectionEval U x u).f i s := by
  have (x : X) : ∃ v, ∀ u, v = (A.sectionEval U x u).f i s := by
    by_cases hx : Nonempty (U x)
    · exact ⟨(A.sectionEval U x hx.some).f i s, fun u => by rw [(hu x).elim u hx.some]⟩
    · exact ⟨0,fun u => (hx ⟨u⟩).elim⟩
  choose g hg using this
  refine ⟨g,?_,hg⟩
  rintro x ⟨u⟩
  obtain ⟨V,h,t,ht,_⟩ := U.sheets.exists_good u
  exact ⟨V,h.down,(s.map ht).congr fun y w => (hg y (t y w)).symm⟩

@[expose] def ofRegOn (A : CxSh (TopSite X)) (U : Sh (TopSite X))
    (g) (hg : (A.sheets i).RegOn U.nonemptyOpen g) :
    (A.sectionCx U).E i :=
  A.mkSection (fun x _ => g x) (fun _ s _ =>
    (hg.mono (fun x h => ⟨s x ⟨h⟩⟩)).good)

variable [MetrizableSpace X]

open Metric in
private lemma exhaustion (W : Opens X) :
    ∃ K : ℕ → Set X, Monotone K ∧ (∀ n, IsClosed (K n)) ∧
      (∀ n, K n ⊆ W) ∧ (∀ x ∈ W, ∃ n, K n ∈ 𝓝 x) := by
  let := metrizableSpaceMetric X
  let δ (x : X) := infEDist x (W : Set X)ᶜ
  have pos (x) : 0 < δ x ↔ x ∈ W := by
    simp [δ, pos_iff_ne_zero, ← mem_closure_iff_infEDist_zero,
      W.isOpen.isClosed_compl.closure_eq]
  obtain ⟨r,hm,hp,hr⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ENNReal)
  refine ⟨fun n => {x | r n ≤ δ x},
    fun _ _ h _ hx => (hm.antitone h).trans hx,
    fun _ => isClosed_le continuous_const continuous_infEDist,
    fun n x hx => (pos x).mp ((hp n).1.trans_le hx),fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := (hr.eventually (gt_mem_nhds ((pos x).mpr hx))).exists
  exact ⟨n,continuous_infEDist.continuousAt (le_mem_nhds hn)⟩

lemma Soft.primitive_open (ha : A.Soft) (hb : A.BoundedBelow)
    (hl : ∀ (x : X) k, k < i → Subsingleton ((A.stalk x).H k))
    {W : Opens X} {s} (hs : (A.sheets i).RegOn W s)
    (hd : ∀ x ∈ W, (A.stalk x).Bdry (s x))
    {j} (e : j + 1 = i) :
    ∃ t, (A.sheets j).RegOn W t ∧ ∀ x ∈ W, (A.stalk x).d e (t x) = s x := by
  let : ParacompactSpace X := by let := metrizableSpaceMetric X; infer_instance
  obtain ⟨K,hm,hc,hsu,hex⟩ := exhaustion W
  let G (n) := {t // (A.sheets j).Global t ∧ ∀ x ∈ K n, (A.stalk x).d e (t x) = s x}
  have ok (n) : Nonempty (G n) := by
    obtain ⟨t,ht⟩ := ha.patchable.primitive .closed hb hl e (hc n)
      (hs.mono (hsu n)).on (fun x h => hd x (hsu n h))
    exact ⟨t,ht⟩
  have step (n : ℕ) (t : G n) : ∃ u : G (n+1), ∀ x ∈ K n, u.val x = t.val x := by
    obtain ⟨v,hv1,hv2⟩ := Classical.choice (ok (n+1))
    obtain ⟨c,hg,hz,he⟩ := ha.patchable.kerExtends .closed hb hl e (by omega) (hc n)
      ((t.property.1.on _).sub (hv1.on _)) (by
        intro x hx
        rw [Pi.sub_apply,map_sub,t.property.2 x hx,
          hv2 x (hm (Nat.le_succ n) hx),sub_self])
    refine ⟨⟨c+v,fun W => (hg W).add (hv1 W),fun x hx => ?_⟩,fun x hx => ?_⟩
    · rw [Pi.add_apply,map_add,hz,zero_add,hv2 x hx]
    · exact (congrArg (· + v x) (he x hx)).trans (sub_add_cancel ..)
  choose up hup using step
  let seq : ∀ n, G n := Nat.rec (Classical.choice (ok 0)) up
  have stable (x) (n m : ℕ) (hx : x ∈ K n) (h : n ≤ m) :
      (seq m).val x = (seq n).val x := by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (hup _ _ x (hm h hx)).trans ih
  have ev (x) : ∃ v, ∀ n, x ∈ K n → (seq n).val x = v := by
    by_cases hx : ∃ n, x ∈ K n
    · obtain ⟨n,hn⟩ := hx
      refine ⟨(seq n).val x, fun m hm => ?_⟩
      rcases le_total n m with h | h
      · exact stable x n m hn h
      · exact (stable x m n hm h).symm
    exact ⟨0,fun n hn => (hx ⟨n,hn⟩).elim⟩
  choose t ht using ev
  refine ⟨t,fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨n,hn⟩ := hex x hx
    exact ((seq n).property.1.regAt x).congr
      (Filter.mem_of_superset hn (fun y hy => ht y n hy))
  · obtain ⟨n,hn⟩ := hex x hx
    have h := mem_of_mem_nhds hn
    rw [← ht x n h,(seq n).property.2 x h]

lemma Soft.section_acyclic (ha : A.Soft) (hb : A.BoundedBelow)
    (hu : ∀ x, Subsingleton (U x))
    (h : ∀ x, (A.stalk x).Acyclic) : (A.sectionCx U).Acyclic := by
  intro i
  refine Cx.exact_iff.mpr fun s hs => ?_
  obtain ⟨g,hg,e⟩ := section_regOn hu s
  obtain ⟨t,ht,ht'⟩ := ha.primitive_open hb (fun x j _ => h x j) hg (by
    rintro x ⟨a⟩
    rw [e x a]
    exact Cx.exact_iff.mp (h x _) _ (hs.map _)) (sub_add_cancel i 1)
  exact ⟨ofRegOn A U t ht,section_ext fun x a => (ht' x ⟨a⟩).trans (e x a)⟩

lemma Soft.section_qiso {B : CxSh (TopSite X)}
    (ha : A.Soft) (hb : B.Soft)
    (ha' : A.BoundedBelow) (hb' : B.BoundedBelow) (hu : ∀ x, Subsingleton (U x))
    {u : A.Hom B} (he : u.Qiso) :
    (u.onSection U).Qiso :=
  fiber.acyclic_section_iff.mp (section_acyclic (ha.patchable.fiber hb.patchable u)
    (ha'.fiber hb') hu fun x => Cx.fiber.acyclic_iff.mpr (he x))

lemma Soft.qiso_intoCochains (ha : A.Soft) (hb : A.BoundedBelow)
    (U : Sh (TopSite X)) (hu : ∀ x, Subsingleton (U x)) : (A.intoCochains U).Qiso := by
  let : ParacompactSpace X := by let := metrizableSpaceMetric X; infer_instance
  exact ha.section_qiso A.flabby_god.soft hb hb.god hu (A.augment_qiso hb)

lemma Soft.qiso_pushToR {Y : Type} [TopologicalSpace Y]
    (ha : A.Soft) (hb : A.BoundedBelow) (f : Geom (TopSite X) (TopSite Y)) :
    (f.pushToR A).Qiso :=
  A.augment.qiso_push f fun _ => ha.qiso_intoCochains hb _ fun _ => inferInstance

end CxSh

end OAI.NumberTheory.Transcendence
