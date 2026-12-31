module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Dispatch

/-! At a unary live pose, transfer its yaw to the physical color. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse

open scoped Ac
open PIT LongBridge Ministry Clerk Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω} {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}

open Peak Rees _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall

variable {R : Roster} {B : Wall.Shape R} {x y : Pod B M}

variable {v : Arena B M} {Q : Ministry.Floor v.wheel h e}
  {f : Feather s v.F} {θ : e.O.Prices v.m.Q}
  {i : Sail e x} {k : Sail e y} {a : v.Ramp x} {q : Duo x y v}

private lemma oneSlot (slot : ℕ) (G : Face)
    (ne : Nonempty (G.onSlots {slot})) : (G.onSlots {slot}).HasOneSlot := by
  refine ⟨slot, ?_⟩
  have hs {x} (h : x ∈ G.onSlots {slot}) : x.1 = slot :=
    Finset.mem_singleton.mp (Finset.mem_filter.mp h).2
  ext j
  rw [Finset.mem_singleton, Face.slots, Finset.mem_image]
  constructor
  · rintro ⟨_, h, rfl⟩; exact hs h
  · rintro rfl
    obtain ⟨x⟩ := ne
    exact ⟨_, x.2, hs x.2⟩

lemma Flies.white (g : Flies Q θ i a) {w b} (z : x.edict.head.live w b) :
    x.F.White w := by
  obtain ⟨_, r⟩ := g.reins
  have t := g.ventures.ramp.source
  have o : x.F.HasOneSlot := by
    have n : Nonempty ↥x.F := t.nonempty
    rw [r.face] at n ⊢
    exact oneSlot _ _ n
  have l := t.valid_ledger o
  exact ⟨l.live_supports z, l.live_nonneg z, l.live_positive z⟩

lemma Flies.yaw (g : Flies Q θ i a) (basic : Q.Basic)
    {w b} (z : x.edict.head.live w b) : Yaw Q i.d w (i.fee b) := by
  obtain ⟨_, r⟩ := g.reins
  have ww := g.white z
  rw [r.face] at ww
  refine ⟨ww, ?_⟩
  let t := qr (x.P.ledger.label w b)
  have ht : x.P.Live t := ((x.P.live_iff).mp z).2
  have hw : i.π.width t = Q.color i.d ((wing v.wheel s i.d).here w) := r.ink w
  have hf : i.π.fee t = i.fee b := congrArg i.π.read (x.P.fee_label w b)
  rw [← hw, ← hf]
  apply r.prices.live
  exact ⟨(show e.P.O.wide (i.π.width t) from
    hw.symm ▸ (basic.good i.d).extensive ww le_rfl), fun _ => ht.1.2.1, ht.1.2.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse
