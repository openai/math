module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Shard
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Label
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Span
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Rate

/-!
# Limit songs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Filter _root_.Topology

variable {t : Terrain} {R : Type} [CommRing R] {Q : Quest t R} {W : Campus t}

/-- A finite symmetric table. -/
structure Song (Q : Quest t R) where
  A : Type
  [finite : Finite A]
  k : A → A → R
  symm (x y) : k x y = k y x
  small : size R (Set.range k) ≤ Nat.card R ^ Q.r

attribute [instance] Song.finite

structure Tour (W : Campus t) where
  d : ℕ → W.Kiosk

abbrev Rolls (t : Terrain) := ℕ → t.good

namespace Tour

variable (a : Tour W)

abbrev play : Series t := ⟨ordinary,fun i => (a.d i).toDesk⟩
abbrev S := a.play.S
abbrev H := a.play.H
abbrev hs := a.play.hs

abbrev read := a.play.read

lemma read_inj (p j) : Function.Injective (a.read p j) :=
  ordinary.beam_inj _

lemma read_hs (p j x) : a.read p j (a.hs x) = a.read p 0 (a.hs x) :=
  a.play.read_hs ..

abbrev ear (p j) {A : Type} (x : Label a.S A) := x.push (a.read p j)

/-- The song plays perfectly on the tour. -/
structure Track (s : Song Q) (x : Label a.S s.A) : Prop where
  comm (p j) : (a.ear p 0 x).Comm (a.ear p j x)
  play (p j b c) : a.read p 0 (x.atom b) ⊓ a.read p j (x.atom c) ≠ ⊥ →
    ∀ᶠ i in late, Q.c (p i) j = s.k b c

end Tour

namespace Song

variable (s : Song Q)

/-- A tour playing the song in a fixed world. -/
def Plays (W : Campus t) : Prop :=
  ∃ a : Tour W, ∃ x, a.Track s x

/-- Smallest viable alphabet. -/
structure Sharp (W : Campus t) : Prop where
  world : W.World
  plays : s.Plays W
  min (u : Song Q) (h : u.Plays W) : Nat.card s.A ≤ Nat.card u.A

lemma sharp_exists (world : W.World) (h : s.Plays W) :
    ∃ u : Song Q, u.Sharp W := by
  classical
  have p : ∃ n, ∃ u : Song Q, Nat.card u.A = n ∧ u.Plays W := ⟨_,s,rfl,h⟩
  obtain ⟨u,e,g⟩ := Nat.find_spec p
  exact ⟨u,world,g,fun v h => e.le.trans (Nat.find_min' p ⟨v,rfl,h⟩)⟩

end Song

lemma Label.has_atom {L A : Type} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    [Nontrivial L] [Finite A] (x : Label L A) : ∃ a, x.atom a ≠ ⊥ := by
  obtain ⟨a,h⟩ := x.splits_top.hit top_ne_bot
  rw [top_inf_eq] at h
  exact ⟨a,h⟩

lemma Song.Sharp.nonempty {s : Song Q} (h : s.Sharp W) : Nonempty s.A := by
  obtain ⟨a,x,_⟩ := h.plays
  obtain ⟨b,_⟩ := x.has_atom
  exact ⟨b⟩

section

variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

lemma span_price {S : Set M} [Finite (Submodule.span R S)]
    {T : Set N} (f : M →ₗ[R] N) (h : T ⊆ f '' S) :
    Finite (Submodule.span R T) ∧ size R T ≤ size R S := by
  have l : Submodule.span R T ≤ (Submodule.span R S).map f := by
    refine Submodule.span_le.mpr fun x hx => ?_
    obtain ⟨y,hy,rfl⟩ := h hx
    exact ⟨y,Submodule.subset_span hy,rfl⟩
  have lift (x : Submodule.span R T) : ∃ y : Submodule.span R S, f y = x := by
    obtain ⟨y,hy,e⟩ := l x.2
    exact ⟨⟨y,hy⟩,e⟩
  choose g hg using lift
  have i : Function.Injective g :=
    fun x y e => Subtype.ext (by rw [← hg, ← hg,e])
  exact ⟨Finite.of_injective g i,Nat.card_le_card_of_injective g i⟩

def pre (R : Type) [CommRing R] {A B : Type} (f : B → A) :
    (A → R) →ₗ[R] (B → R) where
  toFun r b := r (f b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Song.select [Finite R] (s : Song Q) {B : Type} [Finite B] (f : B → s.A) :
    Song Q where
  A := B
  k a b := s.k (f a) (f b)
  symm _ _ := s.symm _ _
  small := (span_price (pre R f) (by rintro _ ⟨a,rfl⟩; exact ⟨_,⟨_,rfl⟩,rfl⟩)).2.trans s.small

end

namespace Label

variable {L A B : Type} [Lattice L] [BoundedOrder L] [IsModularLattice L]
  {x y : Label L A}

lemma Comm.pair_hit [Finite A] (h : x.Comm y) {s t}
    (n : x.cell s ⊓ y.cell t ≠ ⊥) :
    ∃ a ∈ s, ∃ b ∈ t, x.atom a ⊓ y.atom b ≠ ⊥ := by
  by_contra! z
  refine n (le_bot_iff.mp ((h.symm s).cell_test (fun b hb => ?_)))
  rw [inf_comm]
  exact (h.atom b).cell_test fun a ha => (inf_comm ..).trans_le (z a ha b hb).le

end Label

namespace Tour

variable [Finite R] {s : Song Q} {a : Tour W} {x : Label a.S s.A}

lemma Track.select (h : a.Track s x) {B : Type} [Finite B] (f : B → s.A) (g : s.A → B)
    (ok : ∀ d, x.atom d ≠ ⊥ → s.k d = s.k (f (g d))) :
    a.Track (s.select f) (x.map g) where
  comm p j _ _ := h.comm p j _ _
  play p j b c n := by
    obtain ⟨d,ed,r,er,m⟩ := (h.comm p j).pair_hit
      (s:=g ⁻¹' {b}) (t:=g ⁻¹' {c}) n
    change g d = b at ed
    change g r = c at er
    subst b c
    change a.read p 0 (x.atom d) ⊓ a.read p j (x.atom r) ≠ ⊥ at m
    have e : s.k d r = s.k (f (g d)) (f (g r)) := by
      rw [ok d,s.symm _ r,ok r,s.symm]
      all_goals intro z; apply m; simp [z]
    exact (h.play p j d r m).mono fun _ l => l.trans e

end Tour

namespace Song.Sharp

variable [Finite R] {s : Song Q} {a : Tour W} {x : Label a.S s.A}
  (h : s.Sharp W)

include h

private lemma unique (e : a.Track s x) {b c} (ok : x.atom b ≠ ⊥ → s.k b = s.k c) :
    b = c := by
  classical
  by_contra ne
  let B := {d : s.A // d ≠ b}
  let g (d : s.A) : B := if h : d = b then ⟨c,Ne.symm ne⟩ else ⟨d,h⟩
  have good (d) (hd : x.atom d ≠ ⊥) : s.k d = s.k (g d) := by
    unfold g; split
    · subst d; exact ok hd
    · rfl
  have le : Nat.card s.A ≤ Nat.card B :=
    h.min _ ⟨a,_,e.select Subtype.val g good⟩
  obtain ⟨d,ed⟩ := (Subtype.val_injective.bijective_of_nat_card_le le).2 b
  exact d.2 ed

lemma inj : Function.Injective s.k := by
  obtain ⟨a,x,e⟩ := h.plays
  exact fun _ _ l => h.unique e (fun _ => l)

lemma atom (e : a.Track s x) (b) : x.atom b ≠ ⊥ := by
  obtain ⟨c,m⟩ := x.has_atom
  intro z
  have : b = c := h.unique e (fun n => False.elim (n z))
  subst c
  exact m z

end Song.Sharp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
