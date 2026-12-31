module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Playback

/-!
# Duet rosters and optimization vocabulary
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Filter
open scoped Topology
variable {L : ℝ} {f : Fixture L} {v w : Venue f}
variable {t : Terrain} {σ τ : Roster} {s : League f t}

namespace Roster

def sum (σ τ : Roster) : Roster where
  V a := σ.V a ⊕ τ.V a
  S a := σ.S a ⊕ τ.S a
  H a := σ.H a ⊕ τ.H a
  sv := Sum.map σ.sv τ.sv
  hs := Sum.map σ.hs τ.hs

def inl : σ.Map (σ.sum τ) := ⟨.inl,.inl,.inl,fun _ => rfl,fun _ => rfl⟩

def inr : τ.Map (σ.sum τ) := ⟨.inr,.inr,.inr,fun _ => rfl,fun _ => rfl⟩

def flat (X : Type) : Roster where
  V := SoloVar X
  S := SoloVar X
  H := SoloVar X
  sv := id
  hs := id

abbrev duet (σ : Roster) (X : Type) := σ.sum (flat X)

def extra {X : Type} (x : X) : (σ.duet X).H Mat.one := .inr (.one x)

end Roster

lemma Film.pull_record_sub {x : Film v σ t} {y : Film w σ t}
    (h : x.Record ⊆ y.Record) (m : τ.Map σ) :
    (x.pull m).Record ⊆ (y.pull m).Record := by
  rw [record_pull,record_pull]; exact Set.preimage_mono h

namespace Paint

variable {R : Arith} {P : PrimePlaces R} {T : ETape P L}

def sum (g : Paint σ t T) (h : Paint τ t T) : Paint (σ.sum τ) t T where
  glyph := Sum.elim g.glyph h.glyph
  ink p := Sum.elim (g.ink p) (h.ink p)

lemma Warm.sum {g : Paint σ t T} {h : Paint τ t T} {z}
    (a : g.Warm z) (b : h.Warm z) : (g.sum h).Warm z where
  pure | .inl x => a.pure x | .inr x => b.pure x
  cheap | .inl x => a.cheap x | .inr x => b.cheap x
  for_ink p | .inl x => a.for_ink p x | .inr x => b.for_ink p x
  flat p | .inl x => a.flat p x | .inr x => b.flat p x
  backed | .inl x => a.backed x | .inr x => b.backed x

end Paint

namespace Spell

variable {D : Desk t}

def sum (d : Spell σ D) (e : Spell τ D) : Spell (σ.sum τ) D where
  v := Sum.elim d.v e.v
  s := Sum.elim d.s e.s
  h := Sum.elim d.h e.h
  sv | .inl x => d.sv x | .inr x => e.sv x
  hs | .inl x => d.hs x | .inr x => e.hs x

variable {X : Type}

def flat (z : X → D.H.Single) : Spell (.flat X) D where
  v | .one x => D.hf (z x)
  s | .one x => D.hs (z x)
  h | .one x => z x
  sv := by rintro _ ⟨⟩; rfl
  hs := by rintro _ ⟨⟩; rfl

def duet (d : Spell σ D) (z : X → D.H.Single) : Spell (σ.duet X) D := d.sum (flat z)

lemma hv (d : Spell σ D) {k} (x : σ.H k) : d.v (σ.hv x) = D.hf (d.h x) := by
  rw [Roster.hv,d.sv,d.hs]; rfl

end Spell

def Desk.bid (D : Desk t) {I : Type} [Fintype I] (x : I → D.F.Single)
    (c : I → ℝ) (r : ℝ) (y : D.H.Single) : ℝ :=
  ∑ i, c i * rk (x i ⊓ D.hf y) - r * rk y

namespace League

structure Stop (s : League f t) where
  K : s.campus.Kiosk
  v : Venue f
  b : Broadcast v K.toDesk
  member : s.Member v
  firm : b.firm
  native : K.Apx = b.apx

@[instance_reducible]
def _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Cast.stop (c : Cast s v σ) : Stop s :=
  ⟨_, _, c.b, c.member, c.firm, c.native⟩

abbrev Stop.D (p : Stop s) := p.K.toDesk

namespace Stop

def next (p q : Stop s) (d : Spell p.D.roster q.D) : Prop :=
  p.b.full.Record ⊆ (q.b.film d).Record

lemma self (p : Stop s) : p.next p (.self _) := Set.Subset.rfl

lemma next.pull {p q : Stop s} {d} (h : p.next q d) (e : Spell σ p.D) :
    (p.b.film e).Record ⊆ (q.b.film (d.pull e.map)).Record :=
  Film.pull_record_sub h e.map

lemma next.decode {p q : Stop s} {d} (h : p.next q d) (hL : t.L ≤ L) :
    ∃ j : p.D.Push q.D, j.Decodes d :=
  Broadcast.decode hL (spokes p.K) q.firm h

def Wins (p : Stop s) {I : Type} [Fintype I] (x : I → p.D.F.Single)
    (c : I → ℝ) (r : ℝ) (y : p.D.H.Single) : Prop :=
  ∀ (q : Stop s) d, p.next q d → ∀ z, q.D.bid (fun i => d.v (x i)) c r z ≤ p.D.bid x c r y

def Greedy (p : Stop s) : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → p.D.F.Single) (c : I → ℝ)
    (_ : ∀ i, 0 ≤ c i) (r : ℝ), ∃ y, p.Wins x c r y

end Stop

def HasGreedy (s : League f t) : Prop :=
  ∀ K : s.campus.Kiosk, ∃ (p : Stop s) (j : K.Push p.D),
    Campus.Saves K p.K j ∧ p.Greedy

end League

end OAI.NumberTheory.Langlands.GaloisReciprocity
