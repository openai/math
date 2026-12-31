module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Spray
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-! A draft under fresh spray. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Cuisine Tide

variable {D : Type} [AddCommGroup D] {s : PIT.Station I}
    {p : Sheet M.N D} {r : Roles I} {w : Qty} {Y : I → Tokens}
    {E : Battery M}

theorem batten (pad : 0 ≤ s.pad) (ne : s.F.Nonempty)
    (h : PIT.Parcel M s r p) (wx : s.F.White p.tag.width)
    (k : Spray s w Y) (fresh : ∀ᶠ i in s.U.f, Disjoint (p.box.use i) (Y i))
    (e : RankOne M s.U E) :
    Draftable s (p.tag.width + w) (p.box.mul (.word Y E)) ∧
    ∀ a : Stamp M, a.Lies s → a.Fits s p.box → a.Fits s (p.box.mul (.word Y E)) := by
  let q : Sheet M.N D := ⟨.word Y E, ⟨w, fun _ => w, 0⟩⟩
  have uq : q.box.use = Y := Batch.use_word ..
  have cq : Clear s q := by
    refine ⟨⟨k.supports, .of_forall fun _ => k.supports, .of_forall fun _ => le_rfl,
      tendsto_const_nhds⟩, uq.symm ▸ k.allowed, ?_⟩
    filter_upwards [k.width] with i w j
    simp only [q, Batch.word_term]
    exact ⟨rfl,w⟩
  have sub := h.toClear.clean.use_mul cq.clean
  rw [uq] at sub
  have fr : Fresh s.U p.box q.box := by
    unfold Fresh
    rw [uq]
    exact fresh
  have c := h.toClear.mul cq fr
  have op : s.Open (p*q).box.use := by
    have x : s.Open p.box.use := ⟨h.usage.spare.roleSpare,h.usage.regular⟩
    have y : s.Open Y := ⟨k.spare,k.steps.mono fun _ g => g.regular⟩
    exact (x.union y).mono sub

  refine ⟨⟨c.shoal pad op, ⟨c.approaches.supports,
    fun i => add_nonneg (wx.nonneg i) (k.nonneg i), ?_⟩, op.regular, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨j,f⟩ := wx.positive r hr
    exact ⟨j, add_pos_of_pos_of_nonneg f (k.nonneg _)⟩
  · obtain ⟨b,g⟩ := h.bound
    refine ⟨b, ?_⟩
    filter_upwards [g,e] with i g e
    rwa [weight_mul,weight_word,e,mul_one]
  · intro a u fit
    have v : s.Before Y a.text := by
      filter_upwards [k.early, u.allowed.valid, u.mark] with i k v z
      exact k _ v (z.2 ne)
    exact (PIT.Station.Before.union fit v).mono sub

