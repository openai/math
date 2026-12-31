module

public import OAI.NumberTheory.Langlands.LatticeModifications.Privilege
public import OAI.NumberTheory.Langlands.LatticeModifications.Moon
import OAI.NumberTheory.Langlands.LatticeModifications.CrownTwilight

/-! Anyone above the moon may host an approved Banquet. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

namespace Sunset

open FieldSetup.Scope.Quake

variable {l : S.Scope p}

abbrev call (s : Sunset l) (q : l.Quake) (h) (x : q.Pair) :=
  (s.diadem q h).call (fun _ => q.tag) (fun _ => x)

theorem call_left (s : Sunset l) (q : l.Quake) (h : q.SoundWave)
    (x : (q.bank false).Pair) (y : q.Pair)
    (hl : x.label = y.label) (hs : Ident (x.string false) (y.string false)) :
    s.call _ (h.bank false) x = s.call q h y := by
  let g := q.rise h
  let C := g.scene g.base (fun _ => q.tag)
  let D := l.setting Unit
  let := D.action
  let player (t : q.String false) (d) : (s.ord q h).Call :=
    ⟨l.field, s.t, (C.costume fun _ => t).pilot, D.plaques.diagram (fun _ => d)⟩
  have he : x.string false = y.string false :=
    Tags.String.ext (funext fun _ => hs.lat _ _ rfl) (funext hs.aux)
  have hp := congrArg₂ player he hl
  exact hp

variable {c : Census} {s : Sunset l}

/-- Enamel assembly lemma for mixing and matching tables. -/
theorem Tables.enamel [Bunker.EstateAPI l.ground] (b : s.Tables)
    (ht : ∀ (q : l.Quake) (h), s.Fits q → q.Divided →
      ∃ k : Crown (s.diadem q h), c.accept k ∧ b.table q h = k.table (fun _ => q.tag))
    (hc : ∀ q h x, (b.table q h).call x = s.call q h x) :
    b.Enamel c where
  ready := {
    worthy q h hf hd := by
      obtain ⟨k,a,e⟩ := ht q h hf hd
      rw [e]
      exact k.worthy a hf.stamp
    left q h x y hl hs := by
      rw [hc, hc]
      exact s.call_left q h x y hl hs
  }
  from_crown := ht
  call := hc

theorem table (hc : c.Basic) (hm : l.moon c.min ≤ s.floor) (q : l.Quake) (h) :
    ∃ t : q.Table h (s.ord q h), (s.Fits q → q.Divided →
      ∃ k : Crown (s.diadem q h), c.accept k ∧ t = k.table (fun _ => q.tag)) ∧
      ∀ x, t.call x = s.call q h x := by
  by_cases ho : (s.diadem q h).Opens
  · obtain ⟨k,a⟩ := hc.issue _ ho (high hm q h)
    exact ⟨k.table (fun _ => q.tag), fun _ _ => ⟨k,a,rfl⟩, fun _ => rfl⟩
  · have ho' : (s.diadem _ (h.bank false)).Opens :=
      fun _ => .inl (q.bank_ordinary _)
    obtain ⟨k,_⟩ := hc.issue _ ho' (high hm _ _)
    exact ⟨⟨k.province,k.bill,s.call q h,k.book⟩,
      fun hf hd => (ho (hf.opens hd h)).elim, fun _ => rfl⟩

theorem tables [Bunker.EstateAPI l.ground]
    (hc : c.Basic) (hm : l.moon c.min ≤ s.floor) :
    ∃ b : s.Tables, b.Enamel c := by
  choose t ht ht' using table hc hm
  exact ⟨⟨t⟩, Tables.enamel _ ht ht'⟩

end Sunset

end OAI.NumberTheory.Langlands.LatticeModifications
