module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.RegisterOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PairScalar
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Leaf

/-!
# Comparing scalar values

Introduce feasible conditions on a chord: those that can be ensured just
by asking preparedness against a countable set of requests. Can combine
countably many. Use this for simultaneous booking against multiple meshes;
later we'll also use it for plotting multiple interpolation targets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Filter
open scoped Ac Topology

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]

section

variable {b : Base S} {s : Format} {bank : Bank S} {x : Station b s}
  {χ : b.cat → ℝ} {K : ℝ} {hx : Quotes bank x χ K}
  {P Q : Chord x → Prop}

/-- Feasible with a countable reservation list. -/
def Can (_ : Quotes bank x χ K) (P : Chord x → Prop) : Prop :=
  ∃ t : Set (Ask bank x.box), t.Countable ∧
    ∀ p, p.plus.run.Ready bank t → p.minus.run.Ready bank t →
    (∀ z, χ z = K * (p.plus.charge z - p.minus.charge z)) → P p

theorem Can.choose (h : Can hx P) : ∃ p, P p := by
  obtain ⟨t, ht, hp⟩ := h
  obtain ⟨p, a, c, e⟩ := hx.chord _ ht
  exact ⟨p, hp p a c e⟩

theorem Can.imp (h : Can hx P) (k : ∀ p, P p → Q p) : Can hx Q :=
  let ⟨t, ht, hp⟩ := h
  ⟨t, ht, fun p a c e => k p (hp p a c e)⟩

theorem Can.and (h : Can hx P) (k : Can hx Q) : Can hx (fun p => P p ∧ Q p) :=
  let ⟨t, ht, hp⟩ := h
  let ⟨u, hu, hq⟩ := k
  ⟨t ∪ u, ht.union hu, fun p a c e =>
    ⟨hp p (fun _ i => a _ (Or.inl i)) (fun _ i => c _ (Or.inl i)) e,
      hq p (fun _ i => a _ (Or.inr i)) (fun _ i => c _ (Or.inr i)) e⟩⟩

theorem Can.all {I : Type*} [Countable I] {R : I → Chord x → Prop}
    (h : ∀ i, Can hx (R i)) : Can hx (fun p => ∀ i, R i p) := by
  choose t ht hr using h
  exact ⟨_, Set.countable_iUnion ht, fun p a c e i => hr i p
    (fun _ j => a _ (Set.mem_iUnion.mpr ⟨i, j⟩))
    (fun _ j => c _ (Set.mem_iUnion.mpr ⟨i, j⟩)) e⟩

variable {c : Base S} {t : Format} {y : Station c t} {g : Session x y}

theorem Session.Good.can (h : g.Good) (hx : Quotes g.bank x χ K) :
    Can hx (fun p => p.Valid g χ K) :=
  let ⟨t, ht, hr⟩ := h.reserve
  ⟨t, ht, fun _ a c e => ⟨hr _ a, hr _ c, hx.1, e⟩⟩

/-- Compare two sessions by levelwise copying. -/
theorem Session.Good.compare [TensorMeasured S] [QuantAPI]
    {g' : Session x y} (h : g.Good) (h' : g'.Good)
    (copy : ∀ n, (g.pad n).Copies (g'.pad n) (g.err n + g'.err n))
    {ψ : c.cat → ℝ} {L} {p : Chord x} {q : Chord y}
    (hp : p.Valid g χ K) (hp' : p.Valid g' χ K)
    (hq : q.Valid g.swap ψ L) (hq' : q.Valid g'.swap ψ L) :
    g.pair χ ψ = g'.pair χ ψ := by
  obtain ⟨m, w⟩ := QuantAPI.bound s t
  have cost (u : Voice x) (v : Voice y)
      (hu : ∀ i, (g.pad i).Tracks u.run (g.err i))
      (hv : ∀ i, (g.pad i).swap.Tracks v.run (g.err i))
      (hu' : ∀ i, (g'.pad i).Tracks u.run (g'.err i))
      (hv' : ∀ i, (g'.pad i).swap.Tracks v.run (g'.err i)) :
      Tendsto (fun n => (g.pad n).read u.run v.run - (g'.pad n).read u.run v.run)
        atTop (𝓝 0) := by
    have z := ((h.zero.add h'.zero).const_mul m)
    rw [add_zero, mul_zero] at z
    refine squeeze_zero_norm (fun n => ?_) z
    rw [Real.norm_eq_abs]
    exact (w.2 h.left h.right).copies _ _ _ _ u.sound v.sound
      (h.ok n).toDuplex (hu n) (hv n)
      (h'.ok n).toDuplex (hu' n) (hv' n) (copy n)
  have pp := cost _ _ hp.plus hq.plus hp'.plus hq'.plus
  have mp := cost _ _ hp.minus hq.plus hp'.minus hq'.plus
  have pm := cost _ _ hp.plus hq.minus hp'.plus hq'.minus
  have mm := cost _ _ hp.minus hq.minus hp'.minus hq'.minus
  have z := (((pp.sub mp).const_mul K).sub ((pm.sub mm).const_mul K)).const_mul L
  simp only [sub_self, mul_zero] at z
  refine sub_eq_zero.mp (tendsto_nhds_unique
    ((h.bracket_pair hp hq).sub (h'.bracket_pair hp' hq')) (z.congr fun n => ?_))
  unfold Pad.bracket
  ring

end

namespace Deal

variable {x : Hall S} {y : Hall S} {M : Type} [GeneralizedBooleanAlgebra M]
  {Ω : M} {d : Deal x y M} {g : Booth x} {b : Booth y} {bank : Bank S}
  {χ : x.cat → ℝ} {ψ : y.cat → ℝ}

theorem pair_def (bank : Bank S) :
    d.pair g b χ ψ Ω = (d.session g b bank (d.mesh g b Ω)).pair χ ψ := by
  let e := d.session g b (fun _ _ => False) (d.mesh g b Ω)
  let f := d.session g b bank (d.mesh g b Ω)
  have eq : e.Result χ ψ = f.Result χ ψ := by
    funext z
    apply propext
    constructor <;>
      rintro ⟨K, L, p, q, ⟨a, a', c, c'⟩, ⟨r, r', s, s'⟩, h⟩ <;>
      exact ⟨K, L, p, q, ⟨a, a', c, c'⟩, ⟨r, r', s, s'⟩, h⟩
  change e.pair χ ψ = f.pair χ ψ
  classical
  exact congrArg (fun p : ℝ → Prop => if h : ∃ z, p z then h.choose else 0) eq

namespace Good

variable [TensorMeasured S] [QuantAPI]
  (hd : d.Good bank) (hg : g.Good) (hb : b.Good)
  {π σ : ℕ → Finpartition Ω}

include hd hg hb

theorem value_refine (hp : d.Fine g b π) (hs : d.Fine g b σ) (le : ∀ n, σ n ≤ π n)
    (hx : Quoted bank g χ) (hy : Quoted bank b ψ) :
    (d.session g b bank π).pair χ ψ = (d.session g b bank σ).pair χ ψ := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  have h := hd.session_good hg hb hp
  have h' := hd.session_good hg hb hs
  obtain ⟨_, a, a'⟩ := ((h.can hx).and (h'.can hx)).choose
  obtain ⟨_, c, c'⟩ := ((h.swap.can hy).and (h'.swap.can hy)).choose
  exact h.compare h' (fun n =>
    hd.pad_copies hg hb (le n) (le_add_of_nonneg_right (h'.nonneg n))) a a' c c'

theorem value (hp : d.Fine g b π) (hx : Quoted bank g χ) (hy : Quoted bank b ψ) :
    (d.session g b bank π).pair χ ψ = d.pair g b χ ψ Ω := by
  obtain ⟨_, hs, h⟩ := hd.fine_both hg hb π (d.mesh g b Ω)
  rw [pair_def bank]
  exact (hd.value_refine hg hb hp hs (fun n => (h n).1) hx hy).trans
    (hd.value_refine hg hb (hd.mesh_fine hg hb) hs (fun n => (h n).2) hx hy).symm

theorem pair_swap (hx : Quoted bank g χ) (hy : Quoted bank b ψ) :
    d.swap.pair b g ψ χ Ω = d.pair g b χ ψ Ω := by
  have hp := hd.mesh_fine (Ω := Ω) hg hb
  rw [← hd.swap.value hb hg (hp.swap hg hb) hy hx, pair_def bank, session_swap d hg hb]
  exact ((hd.session_good hg hb hp).pair_swap χ ψ).symm

theorem bound {K L} (hx : Quotes bank g.station χ K) (hy : Quotes bank b.station ψ L) :
    |d.pair g b χ ψ Ω| ≤ 4 * K * L * d.mass g.box b.box Ω := by
  rw [pair_def bank]
  exact (hd.session_good hg hb (hd.mesh_fine hg hb)).bound hx hy
    (Eventually.of_forall fun _ => hd.pad_size _)

theorem left_add {χ'} (hx : Quoted bank g χ) (hx' : Quoted bank g χ')
    (ha : Quoted bank g (χ+χ')) (hy : Quoted bank b ψ) :
    d.pair g b (χ+χ') ψ Ω = d.pair g b χ ψ Ω + d.pair g b χ' ψ Ω := by
  rw [pair_def bank, pair_def bank, pair_def bank]
  exact (hd.session_good hg hb (hd.mesh_fine hg hb)).add_left
    hx.choose_spec hx'.choose_spec ha.choose_spec hy.choose_spec

theorem left_smul (r : ℝ) (hx : Quoted bank g χ)
    (ha : Quoted bank g (r • χ)) (hy : Quoted bank b ψ) :
    d.pair g b (r • χ) ψ Ω = r * d.pair g b χ ψ Ω := by
  rw [pair_def bank, pair_def bank]
  exact (hd.session_good hg hb (hd.mesh_fine hg hb)).smul_left r
    hx.choose_spec ha.choose_spec hy.choose_spec

end Good

section Additivity

variable {A B : M} (k : Disjoint A B)

open Classical
private def stitch (k : Disjoint A B) (r : Finpartition A) (s : Finpartition B) :
    Finpartition (A ⊔ B) where
  parts := r.parts ∪ s.parts
  supIndep := by
    refine Finset.supIndep_iff_pairwiseDisjoint.mpr ?_
    simp only [Finset.coe_union]
    rintro _ (i|i) _ (j|j) ne
    · exact r.disjoint i j ne
    · exact k.mono (r.le i) (s.le j)
    · exact k.symm.mono (s.le i) (r.le j)
    · exact s.disjoint i j ne
  sup_parts := by rw [Finset.sup_union, r.sup_parts, s.sup_parts]
  bot_notMem := by rw [Finset.mem_union]; exact not_or.mpr ⟨r.bot_notMem, s.bot_notMem⟩

private theorem stitch_le {r r' : Finpartition A} {s s' : Finpartition B}
    (hr : r ≤ r') (hs : s ≤ s') : stitch k r s ≤ stitch k r' s' := by
  intro i hi
  rcases Finset.mem_union.mp hi with e | e
  · obtain ⟨j, hj, le⟩ := hr e
    exact ⟨j, Finset.mem_union.mpr (Or.inl hj), le⟩
  · obtain ⟨j, hj, le⟩ := hs e
    exact ⟨j, Finset.mem_union.mpr (Or.inr hj), le⟩

private theorem stitch_sum (r : Finpartition A) (s : Finpartition B) (f : M → ℝ) :
    ∑ i ∈ (stitch k r s).parts, f i =
      ∑ i ∈ r.parts, f i + ∑ i ∈ s.parts, f i :=
  Finset.sum_union (Finset.disjoint_left.mpr fun _ i j =>
    r.ne_bot i (le_bot_iff.mp (k (r.le i) (s.le j))))

variable (hd : d.Good bank) (hg : g.Good) (hb : b.Good)
include hd

theorem Good.mass_add (i j) : Mask.Add (d.mass i j) := by
  obtain ⟨_, hu⟩ := hd.lifts j ⊥
  exact (hu.assembly i).mass

include hg hb

private theorem stitch_fine {r : ℕ → Finpartition A} {s : ℕ → Finpartition B}
    (hr : d.Fine g b r) (hs : d.Fine g b s) :
    d.Fine g b (fun n => stitch k (r n) (s n)) := by
  refine ⟨fun _ _ le => stitch_le k (hr.1 le) (hs.1 le), ?_⟩
  have ht := hr.2.add hs.2
  rw [add_zero] at ht
  refine ht.congr fun n => ?_
  have := hg.projects.ok.finite
  have := hb.projects.ok.finite
  let := Fintype.ofFinite g.Label
  let := Fintype.ofFinite b.Label
  simp only [error, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [deficit, stitch_sum, (hd.mass_add _ _).add k]
  ring

variable [TensorMeasured S] [QuantAPI]

theorem Good.additive (hx : Quoted bank g χ) (hy : Quoted bank b ψ) :
    Mask.Add (d.pair g b χ ψ) := by
  constructor
  · have h := hd.bound (Ω := ⊥) hg hb hx.choose_spec hy.choose_spec
    rw [(hd.mass_add _ _).bot, mul_zero, abs_nonpos_iff] at h
    exact h
  · intro A B k
    have hr := hd.mesh_fine (Ω := A) hg hb
    have hs := hd.mesh_fine (Ω := B) hg hb
    have ht := stitch_fine k hd hg hb hr hs
    rw [← hd.value hg hb ht hx hy, ← hd.value hg hb hr hx hy, ← hd.value hg hb hs hx hy]
    have u := hd.session_good hg hb hr
    have v := hd.session_good hg hb hs
    have w := hd.session_good hg hb ht
    obtain ⟨K, hx⟩ := hx
    obtain ⟨L, hy⟩ := hy
    obtain ⟨p, a, c, e⟩ := ((u.can hx).and ((v.can hx).and (w.can hx))).choose
    obtain ⟨q, a', c', e'⟩ :=
      ((u.swap.can hy).and ((v.swap.can hy).and (w.swap.can hy))).choose
    refine tendsto_nhds_unique ((w.bracket_pair e e').congr ?_)
      ((u.bracket_pair a a').add (v.bracket_pair c c'))
    intro n
    simp only [session, bracket_leaf, stitch_sum]

end Additivity

theorem valueAPI [QuantAPI] : ValueAPI where
  law hd hg hb := {
    refine := fun _ => hd.fine_from hg hb
    session := hd.session_good hg hb
    value := fun hx hy h => hd.value hg hb h hx hy
    swap := fun _ => hd.pair_swap hg hb
    bound := fun _ => hd.bound hg hb
    left_add := fun _ => hd.left_add hg hb
    left_smul := fun r _ => hd.left_smul hg hb r
    additive := hd.additive hg hb
  }

end Deal

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
