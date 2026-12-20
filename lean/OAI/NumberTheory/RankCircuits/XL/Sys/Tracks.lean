module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Voyage
public import OAI.NumberTheory.RankCircuits.XL.Sys.Typhoon

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch

variable {p : Primes} {a : Anchor p}

lemma tone_ink {V : Packet a} (h : V.Solid) (q : Primes) :
    IsInk (inertiaTone V q) :=
  h.tr _

lemma selector_here [Inertia] {q} (qp : q ≠ p)
    (V : Packet a) (solid : V.Solid) :
    ∃ f : Script p, ∀ W : Packet a,
      page W f ≠ 0 ↔ W.profile q = V.profile q := by
  obtain ⟨g,hg⟩ := (Inertia.laws a.three_le qp _).selector (V.here q) (solid.here q)
  let u : FreeAlgebra ℤ_[p] (GLoc q) →ₐ[ℤ_[p]] Script p :=
    FreeAlgebra.lift _ (fun x => FreeAlgebra.ι _ (loc q x))
  refine ⟨u g, fun W => ?_⟩
  have e : (page W).comp u = FreeAlgebra.lift _ (W.here q).tr := by
    ext x
    simp [u, page, Lifting.here_tr]
  rw [← AlgHom.comp_apply, e]
  exact hg _

lemma trace_conjInf (V : Packet a) : V.tr conjInf = 0 := by
  simp [Lifting.tr, V.sigma]

namespace Voyage

variable {b : Bay p} {goal N} (v : Voyage b goal N) {q : Primes}

def Tracks (W V : b.packets) : Prop :=
  ∀ q ∈ v.locked, W.profile q = V.profile q

variable [Inertia]

lemma selector :
    ∃ f : Script p, ∀ W, page W f ≠ 0 ↔ v.Tracks W v.Z := by
  unfold Tracks
  suffices ∀ t : Finset Primes, t ⊆ v.locked →
      ∃ f : Script p, ∀ W : b.packets, page W f ≠ 0 ↔
        ∀ q ∈ t, W.profile q = v.Z.profile q from this _ (fun _ => id)
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨1,by simp⟩
  | @insert q t _ ih =>
    intro h
    obtain ⟨f,hf⟩ := selector_here (v.away (h (Finset.mem_insert_self ..))) v.Z v.source.solid
    obtain ⟨g,hg⟩ := ih (fun _ he => h (Finset.mem_insert_of_mem he))
    refine ⟨f*g, fun W => ?_⟩
    rw [map_mul, mul_ne_zero_iff, hf, hg, Finset.forall_mem_insert]

lemma five (hp : p.val = 5) : v.Tracks v.Z v.Y := by
  intro q hq
  have qp := v.away hq
  exact (laws qp).match_five hp (v.mild _ qp) (v.nonscalar hq)
    _ _ (v.source.solid.here q) (v.target.solid.here q)

lemma mismatch (hp : p.val = 3) (hq : q ∈ v.locked) (hne : v.Z.profile q ≠ v.Y.profile q) :
    b.anchor.bar.Tame q ∧ inertiaTone v.Z q = -1 ∧ inertiaTone v.Y q = 2 :=
  (laws (v.away hq)).mismatch hp (v.mild _ (v.away hq)) (v.nonscalar hq)
    _ _ (v.source.solid.here q) (v.target.solid.here q) (v.source_finite hp (v.away hq)) hne

lemma tone_match (hq : q ∈ v.slots) (V W : b.packets) :
    V.profile q = W.profile q ↔ inertiaTone V q = inertiaTone W q :=
  (laws (v.away (v.mem_slots.mp hq).1)).tame_match _ _ (v.mem_slots.mp hq).2.2

lemma test (hp : p.val = 3) :
    ∃ k : GQ, ∀ W : b.packets,
      (W.tr k = 0 ∨ W.tr k ^ 2 = 3) ∧
      (W.tr k = 0 ↔ ∀ q ∈ v.locked, ¬ b.anchor.bar.Tame q → W.profile q = v.Y.profile q) := by
  by_cases all : ∀ q ∈ v.locked, b.anchor.bar.Tame q
  · exact ⟨conjInf, fun W => ⟨.inl (trace_conjInf W), iff_of_true (trace_conjInf W)
      (fun q hq nt => (nt (all q hq)).elim)⟩⟩
  push Not at all
  have aux (q) (hq : q ∈ v.locked) (nt : ¬ b.anchor.bar.Tame q) :=
    (laws (v.away hq)).ambiguity hp (v.mild q (v.away hq)) nt (v.Y.here q) (v.target.solid.here q)
  obtain ⟨q,hq,nt⟩ := all
  obtain ⟨two,i,-,hi⟩ := aux q hq nt
  refine ⟨loc q i, fun W => ⟨or_iff_not_imp_left.mpr (hi (W.here q)).2, ?_⟩⟩
  refine (hi (W.here q)).1.trans ⟨fun e t ht wild => ?_, fun h => h q hq nt⟩
  have : t = q := Subtype.ext ((aux t ht wild).1.trans two.symm)
  subst t; exact e

lemma three (hp : p.val = 3) {n : ℕ} (hn : 2 ≤ n) {V} (hv : v.Tracks V v.Z) :
    ∃ k : GQ,
      Typhoon v.slots (plug p n (rim v.sourceU v.L)) (inertiaTone v.Y) k V ∧
      ∀ W, After v.slots (inertiaTone v.Y) k W → v.Tracks W v.Y := by
  rw [v.source_empty hp, rim_empty]
  obtain ⟨k,hk⟩ := v.test hp
  have sub : v.slots ⊆ v.locked := fun _ h => (v.mem_slots.mp h).1
  have tone (q) (h : q ∈ v.slots) := (v.tone_match h _ _).mp (hv q (sub h))
  refine ⟨k, ⟨hp,fun _ h => v.away (sub h), v.stock.calm _ hn,
    fun _ h => (plug_ne _ _ (v.away (sub h))).trans (v.slot_pool h),
    fun _ h => v.nonscalar (sub h), fun q h => by rw [tone q h]; exact tone_ink v.source.solid q,
    fun q h => ?_, fun W => (hk W).1, (hk V).2.mpr (fun q h nt => ?_)⟩, fun W w q h => ?_⟩
  · rw [tone q h]
    exact or_iff_not_imp_left.mpr (fun ne =>
      (v.mismatch hp (sub h) (mt (v.tone_match h _ _).mp ne)).2)
  · rw [hv q h]
    exact by_contra fun ne => nt (v.mismatch hp h ne).1
  · by_cases tame : b.anchor.bar.Tame q
    · have qslot := v.mem_slots.mpr ⟨h,hp,tame⟩
      exact (v.tone_match qslot _ _).mpr (w.1 q qslot)
    exact (hk W).2.mp w.2 q h tame
