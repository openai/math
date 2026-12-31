module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Flex
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Carry
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Relay
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Pulling sweeps along gap displays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

variable {G : Grid} {X X' Y Y' : RatSlot} {n : ℕ}

/-- A relation of slots only at the gap prices and evaluation slot. -/
structure Rung (G : Grid) (X X' : RatSlot) where
  active : X.Act ⥤ X'.Act
  coef : X.Coef ⥤ X'.Coef
  disp (n : ℕ) : (X.P (G.gap n)).Display (X'.P (G.gap n)) active
  showCoef : X.Q.Display X'.Q coef
  eval (y) : Nonempty (X.Γ y ⋙ coef ≅ active ⋙ X'.Γ y)

namespace Rung

variable (x : Rung G X X')

abbrev port (x : Rung G X X') (p : Port X') : Port X :=
  p.pull x.active

lemma base : (X.P I).Display (X'.P I) x.active := x.disp 0

lemma track {p : Port X'} {k : ℤ} {e h : ℝ} {v : X.Act} :
    OnTrack G (x.port p) n k e h v ↔ OnTrack G p n k e h (x.active.obj v) := by
  constructor
  · intro t
    exact ⟨t.e_nonneg,t.h_nonneg,t.covers,
      (x.base.mass _).le.trans t.mass_le,
      (display_tail x.base ..).le.trans t.tail,
      (display_tail (x.disp _) ..).le.trans t.gap_tail⟩
  · intro t
    exact ⟨t.e_nonneg,t.h_nonneg,t.covers,
      (x.base.mass _).ge.trans t.mass_le,
      (display_tail x.base ..).ge.trans t.tail,
      (display_tail (x.disp _) ..).ge.trans t.gap_tail⟩


lemma missed {a b : X.Act} {c d : X'.Act}
    {f : a ⟶ b} {f' : c ⟶ d}
    (h : ∃ (i : x.active.obj a ≅ c) (j : x.active.obj b ≅ d),
      x.active.map f ≫ j.hom = i.hom ≫ f')
    (p : ℝ) (y : ℚ) :
    miss X'.Q p ((X'.Γ y).map f') = miss X.Q p ((X.Γ y).map f) := by
  obtain ⟨i,j,h⟩ := h
  have sq := congrArg (X'.Γ y).map h
  rw [(X'.Γ y).map_comp,(X'.Γ y).map_comp] at sq
  rw [miss_square _ _ sq, ← miss_display x.showCoef]
  have w := miss_square X'.Q p ((x.eval y).some.hom.naturality f)
  exact w

variable (z : Rung G Y Y')
  {p : Port X'} {q : Port Y'} {C D η : ℝ}
  {S : X.Act ⥤ Y.Act} {S' : X'.Act ⥤ Y'.Act}

lemma launch {err err'}
    (l : Launch G n q C D S' err')
    (s : ∀ v, Nonempty (z.active.obj (S.obj v) ≅ S'.obj (x.active.obj v)))
    (e : ∀ f v, err' f (x.active.obj v) = err f v) :
    Launch G n (z.port q) C D S err := by
  intro v a ha h f lo hi
  have t := l _ ha ⟨x.base.ge_iff.mpr h.1, x.base.low h.2⟩ lo hi
  rw [e, x.base.mass] at t
  exact z.track.mpr (t.iso (s v).some.symm)


variable {L : X.Coef ⥤ Y.Act} {L' : X'.Coef ⥤ Y'.Act}
  {β : (X.Γ (G.label n) ⋙ L) ⟶ S} {β' : (X'.Γ (G.label n) ⋙ L') ⟶ S'}

lemma flex {y}
    (fl : Flex G n p q C D η β' y)
    (seed : ∀ M, Nonempty (z.active.obj (L.obj M) ≅ L'.obj (x.coef.obj M)))
    (sq : ∀ v, ∃ (i : z.active.obj ((X.Γ (G.label n) ⋙ L).obj v) ≅
          (X'.Γ (G.label n) ⋙ L').obj (x.active.obj v))
        (j : z.active.obj (S.obj v) ≅ S'.obj (x.active.obj v)),
      z.active.map (β.app v) ≫ j.hom = i.hom ≫ β'.app (x.active.obj v)) :
    Flex G n (x.port p) (z.port q) C D η β y := by
  intro k e h v t M pure B a b tri m
  rw [← x.showCoef.mass M, z.track]
  obtain ⟨_, j, _⟩ := sq v
  let i := (seed M).some
  have rel : z.active.map a ≫ j.hom =
      i.hom ≫ (i.inv ≫ z.active.map a ≫ j.hom) := by simp
  have target := (z.base.exact tri).of_iso i j (Iso.refl _) rel
    (show z.active.map b ≫ (Iso.refl _).hom =
      j.hom ≫ (j.inv ≫ z.active.map b) by simp)
  refine fl (x.track.mp t)
    ⟨x.showCoef.ge_iff.mpr pure.1,x.showCoef.low pure.2⟩ target ?_
  rw [z.missed ⟨i,j,rel⟩, z.missed (sq v)]
  exact m

end Rung


lemma FlexFare.flex {b : Book} {K C u D η : ℝ}
    {p : Tests X} {q : Tests Y}
    {S : X.Act ⥤ Y.Act} {L : X.Coef ⥤ Y.Act}
    {β : (X.Γ (G.label n) ⋙ L) ⟶ S} {y : ℚ}
    (fare : FlexFare G b n K C)
    (hx : b.Seat G X) (hy : b.Seat G Y) (trust : p.Trusted u)
    (glide : Glides G n S K) (kd : K ≤ D) (hn : 0 ≤ η)
    (ty : G.label n ≤ y) (yt : y ≤ G.label n + 1)
    (seed : Seeded L y) (pass : Carries p q β y K D η) :
    Flex G n p.port q.port C D η β y := by
  obtain ⟨bare,g,pg,ps,h⟩ := pass
  exact (fare hx hy glide kd (ps.transmits n)).2 β ty yt seed bare hn pg
    ⟨(trust hn pg).toTestLaw, fun _ _ => le_rfl, h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
