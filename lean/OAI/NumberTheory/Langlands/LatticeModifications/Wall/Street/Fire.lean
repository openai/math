module

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Mic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Sealed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Key
public import OAI.NumberTheory.Langlands.AG.Equiv
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Truncate
import OAI.NumberTheory.Langlands.LatticeModifications.Affine

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Mosaic Polygon Profile
variable {A B : R.Alg} {d : Dock R.p A} {i : R.I} {k : ℕ}
    {a : Mosaic (S.profile i).word}

variable {X : Space R.k}

def ClearX (a : Mosaic (S.profile i).word) {l : ℕ∞} (p : X ⟶ S.atlas l) : Prop :=
  ∀ {A : R.Alg} [PerfectRing A R.p] (x : X A) (y : S.atlas ⊤ A),
    (S.forget le_top).app y = p.app x → ClearStd a y

def Fire (a : Mosaic (S.profile i).word) {l : ℕ∞} (p : X ⟶ S.atlas l)
    (g : X ⟶ Door R k) : Prop :=
  ∀ {A : R.Alg} [PerfectRing A R.p] (x : X A) (y : S.atlas ⊤ A),
    (S.forget le_top).app y = p.app x → ∀ h : ClearStd a y,
    flashes R k A (g.app x) * h.draft k = g.app x


lemma make_fire [ChartedAPI R.k] (hx : Charted X)
    (hk : 0 < k) {l : ℕ∞} (hl : ((k+k : ℕ) : ℕ∞) ≤ l)
    {p : X ⟶ S.atlas l} (c : ClearX a p) (g : X ⟶ Door R k)
    (ok : ∀ x : X R.home, ∃ y : S.atlas ⊤ R.home, ∃ w,
      (S.forget le_top).app y = p.app x ∧ S.Mark y i (Gauge.laurent w) ∧
      Gauge.trunc k w = g.app x) :
    Fire a p g := by
  have pos : 0 < l := lt_of_lt_of_le (by exact_mod_cast Nat.add_pos_left hk _) hl
  let s := p ≫ S.pad pos ⊤
  have hs {A} (x : X A) : (S.forget le_top).app (s.app x) = p.app x :=
    forget_pad ..
  have cl {A : R.Alg} [PerfectRing A R.p] (x : X A) := c x _ (hs x)
  let rhs {A : R.Alg} [PerfectRing A R.p] (x : X A) : Door R k A :=
    flashes R k A (g.app x) * (cl x).draft k
  obtain ⟨m, hm⟩ := mic R.p hx rhs (by
    intro A B _ _ f x
    unfold rhs
    rw [Gr.base_mul, ← flashes_map, g.naturality, (cl x).move_draft (cl _) _ _ (s.naturality f x).symm])
  have e {A : R.Alg} [PerfectRing A R.p] (x : X A) (y : S.atlas ⊤ A)
      (hy : (S.forget le_top).app y = p.app x) :
      m.app x = flashes R k A (g.app x) * (c x _ hy).draft k := by
    rw [hm]; unfold rhs
    rw [(cl x).same_draft (c x _ hy) hk hl ((hs x).trans hy.symm)]
  have E : m = g := ext_home hx (door_sep ..) fun x => by
    obtain ⟨y,w,hy,mark,eq⟩ := ok x
    rw [e x y hy, ← eq]
    exact mark_draft _ _ _ mark _
  intro A _ x y hy _
  rw [← e x y hy, E]

lemma Echo.fire [ChartedAPI R.k]
    {D : Setting R} {O : Layer S} {r : Reading D O} {aim : D.Stone → R.JAll}
    {p : X ⟶ O.sp} {g : X ⟶ Door R k} (hg : Echo i r aim p g)
    (hx : Charted X) (hk : 0 < k) (hl : k+k ≤ O.level)
    (c : ClearX a (p ≫ O.spBase)) (lit : Lit r p) :
    Fire a (p ≫ O.spBase) g := by
  refine make_fire hx hk (by exact_mod_cast hl) c g ?_
  intro x
  obtain ⟨b,d,bw,e⟩ := lit x
  obtain ⟨w,ew,hw⟩ := hg x b d bw e
  refine ⟨(aim d • b).data,w,?_,?_,hw⟩
  · exact (r.base b.inspector d).symm.trans (congrArg _ e)
  · rw [ew]; exact (aim d • b).mark i

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
