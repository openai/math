module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Snap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Bridge.BridgeScore
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Bell

/-!
# Chamber transfer
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Bridge

variable {R : Type} [CommRing R] {k : ℕ}

variable {I : Type} {L : I → Type} {M : Type}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  [CompleteLattice M] [Ranked M] [CutOK M]

variable (T : Bridge L M)

/-- Carries levels exactly. -/
structure Keys (P : ∀ i, Biscore (L i)) (p : Biscore M) : Prop where
  pos (t) : T.Has (fun i => (P i).pos.ge t) (p.pos.ge t)
  neg (t) : T.Has (fun i => (P i).neg.ge t) (p.neg.ge t)

structure Rooms (C : ∀ i, Chamber R k (L i)) (c : Chamber R k M) : Prop where
  H : T.Keys (fun i => (C i).H) c.H
  X (A) : T.Keys (fun i => (C i).X A) (c.X A)
  D (a u h) : T.Keys (fun i => (C i).D a u h) (c.D a u h)
  F : T.Keys (fun i => (C i).F) c.F

variable {T}
lemma Keys.both {P p} (h : T.Keys P p) : T.Both P p :=
  ⟨.of_ge h.pos, .of_ge h.neg⟩

section
variable (top : ∀ i, rk (⊤ : M) = rk (⊤ : L i))
include top

lemma Carries.bell {q F f} (h : T.Carries F f) (b : ∀ i, Bell (F i) q) : Bell f q :=
  ⟨(b T.inhabited.some).1, h.law (fun i => by rw [top i, (b i).2])⟩

lemma keys (P : ∀ i, Biscore (L i)) {v} (b : ∀ i, Bell (P i).pos v)
    (pos : ∀ z, ∃ x, T.Has (fun i => (P i).pos.ge z) x)
    (neg : ∀ z, ∃ x, T.Has (fun i => (P i).neg.ge z) x) :
    ∃ p, T.Keys P p := by
  choose g hg using pos
  choose h hh using neg
  obtain ⟨p,a,rfl⟩ := exists_score g hg
    (fun i j => by rw [(b i).2, (b j).2, ← top i, ← top j]) top
  obtain ⟨q,c,rfl⟩ := exists_score h hh
    (fun i j => by rw [(b i).neg.2, (b j).neg.2, ← top i, ← top j]) top
  exact ⟨⟨p,q,(a.add c).eq (.zero _) (fun i => (P i).opp)⟩, hg, hh⟩

end

namespace Rooms

variable {C : ∀ i, Chamber R k (L i)} {c : Chamber R k M} (g : T.Rooms C c)
include g

lemma peak : T.Carries (fun i => (C i).peak) c.peak :=
  g.H.both.pos.add (g.X _).both.pos

lemma snap {C' c' v} (g' : T.Rooms C' c') (s : ∀ i, (C i).Snap (C' i) v) : c.Snap c' v where
  row a u h := (g'.D _ _ _).both.pos.eq (g.D _ _ _).both.pos fun i => (s i).row a u h
  static t _ ha hu hv := by
    apply Biscore.ext
    · exact (g'.X _).both.pos.eq (g.X _).both.pos fun i =>
        congrArg Biscore.pos ((s i).static t ha hu hv)
    · exact (g'.X _).both.neg.eq (g.X _).both.neg fun i =>
        congrArg Biscore.neg ((s i).static t ha hu hv)

variable (top : ∀ i, rk (⊤ : M) = rk (⊤ : L i)) {r q : ℝ}
include top

lemma sound (s : ∀ i, (C i).Sound r q) : c.Sound r q where
  H_comm A := g.H.both.comm (g.X A).both fun i => (s i).H_comm A
  X_comm t ha hb := (g.X _).both.comm (g.X _).both fun i => (s i).X_comm t ha hb
  block_comm ha := (g.X _).both.comm (g.X _).both fun i => (s i).block_comm ha
  H_bell := g.H.both.pos.bell top fun i => (s i).H_bell
  X_bell A := (g.X _).both.pos.bell top fun i => (s i).X_bell A
  modular A B := ((g.X _).both.pos.add (g.X _).both.pos).eq
    ((g.X _).both.pos.add (g.X _).both.pos) fun i => (s i).modular A B
  D_pole a u h := (g.D a u h).both.neg.eq (g.X _).both.neg fun i => (s i).D_pole ..
  F_pole := g.F.both.neg.eq (g.X _).both.pos fun i => (s i).F_pole
  D_comm t hx hd := (g.D _ _ _).both.comm (g.X _).both fun i => (s i).D_comm t hx hd
  F_comm ha := g.F.both.comm (g.X _).both fun i => (s i).F_comm ha
  erase a h := (g.H.both.pos.add (g.D _ _ _).both.pos).eq
    (g.H.both.pos.add (g.X _).both.pos) fun i => (s i).erase a h
  erase_u a u h := ((g.X _).both.pos.add (g.D _ _ _).both.pos).eq
    ((g.X _).both.pos.add (g.D _ _ _).both.pos) fun i => (s i).erase_u a u h
  erase_w t a h e := ((g.X _).both.pos.add (g.D _ _ _).both.pos).eq
    ((g.X _).both.pos.add (g.D _ _ _).both.pos) fun i => (s i).erase_w t a h e
  contrast a b := (((g.D _ _ _).both.pos.add (g.D _ _ _).both.pos).add
    (g.X _).both.neg).eq (g.X _).both.pos fun i => (s i).contrast a b

lemma seed (s : ∀ i, (C i).Seed r q) : c.Seed r q where
  respects h := (g.D _ _ h).both.respects g.peak fun i => (s i).respects h
  bell := g.peak.bell top fun i => (s i).bell
  hot ha _ ht := (g.peak.add ((g.X _).both.pos.scale _)).bell top fun i => (s i).hot ha ht
  cold ha _ ht := (g.peak.add ((g.X _).both.neg.scale _)).bell top fun i => (s i).cold ha ht

end Rooms
end Bridge

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
