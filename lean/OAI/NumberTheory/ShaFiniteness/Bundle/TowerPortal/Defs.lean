module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Peek
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Defs

/-! Tower portals, extending stage portals. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

/-- Family of towers. -/
abbrev TowerFam (M : ∀ i, (C i).Motion) := ∀ i, Tower (M i)

namespace TowerFam

abbrev Subs (X : TowerFam M) := ∀ i, (X i).Sub
abbrev Lats (X : TowerFam M) := ∀ i, (X i).Lat
abbrev Arrow (X Y : TowerFam M) := ∀ i, X i ⟶ₜ Y i

variable {X Y : TowerFam M}

namespace Lats

abbrev down (L : X.Lats) (t : ℝ) : X.Lats := fun i => (L i).down t
abbrev window (L K : X.Lats) : ObFam C := fun i => (L i).window (K i)

/-- Families at uniformly bounded distance. -/
def Near (s : ScoreScale I) (L K : X.Lats) : Prop :=
  (∃ a, ∀ᶠ i in s.filter, L i ≤ (K i).down a) ∧
    (∃ b, ∀ᶠ i in s.filter, (K i).down b ≤ L i)

abbrev peek (L K A B : X.Lats) : (L.window K).Arrow (A.window B) :=
  fun _ => Lat.peek _ _ _ _

end Lats

namespace Arrow

abbrev peek (f : X.Arrow Y) (L K : X.Lats) (A B : Y.Lats) : (L.window K).Arrow (A.window B) :=
  fun i => (f i).peek _ _ _ _

end Arrow
end TowerFam

abbrev ScoreScale.FitsTower (s : ScoreScale I) (X : TowerFam M) :=
  s.Bound fun i => (M i).unit * (X i).rank

namespace StagePortal.Swing

/-- Compatibility of two window links with a shift by t. -/
def Resonant (S : P.Swing M N) {X : TowerFam M} {x : Tower N}
    {L K A B : X.Lats} {L' K' A' B' : x.Lat}
    (l : P.Link (L.window K) (L'.window K'))
    (m : P.Link (A.window B) (A'.window B')) (t : ℝ) : Prop :=
  ∀ z, S.mapSemi l m t (fun _ => Lat.peekShift t _ _ _ _) (fun _ => Lat.semi_peekShift ..) z
    = Lat.peekShift t _ _ _ _ z

/-- Passing to the limit in towers, through finite windows. The reference
lattice family `root` determines boundedness; `Join` relates a bounded
family of lattices to its image. Each pair of joins gives a stage link
for the window; window maps transfer. Each family of full subobjects
also transfers, characterized on windows.

All boundedness notions ignore filter-exceptional indices. -/
structure TLink (S : P.Swing M N) (X : TowerFam M) (x : Tower N) where
  root : X.Lats
  Join : X.Lats → x.Lat → Prop
  domain (L) : (∃ L', Join L L') ↔ L.Near s root
  mono {L L' A A'} : Join L L' → Join A A' →
    (∀ᶠ i in s.filter, L i ≤ A i) → L' ≤ A'
  slide {L L'} : Join L L' → ∀ t, Join (L.down t) (L'.down t)
  sub : X.Subs → x.Sub
  window {L L' K K'} : Join L L' → Join K K' →
    P.Link (L.window K) (L'.window K')

  window_cut_lat {L L' K K' A A'} (h : Join L L') (k : Join K K') (ha : Join A A') :
    (window h k).cut (fun i => (A i).cut _ _) = A'.cut _ _
  window_cut_sub {L L' K K'} (h : Join L L') (k : Join K K') (U : X.Subs) :
    (window h k).cut (fun i => (U i).cut _ _) = (sub U).cut _ _
  resonant {L L' K K' A A' B B'} (h : Join L L') (k : Join K K')
    (ha : Join A A') (hb : Join B B') (t : ℝ)
    (p : ∀ᶠ i in s.filter, (L i).down t ≤ A i)
    (q : ∀ᶠ i in s.filter, (K i).down t ≤ B i) :
    S.Resonant (window h k) (window ha hb) t

namespace TLink

variable {X Y Z : TowerFam M} {x y z : Tower N}

/-- Bounded lattice family, relative to this tower link's reference. -/
def Bound (l : S.TLink X x) (L : X.Lats) : Prop := L.Near s l.root

open Classical in
/-- Transfer a bounded family of lattices. -/
def lat (l : S.TLink X x) (L : X.Lats) : x.Lat :=
  if h : l.Bound L then ((l.domain L).mpr h).choose else 0

/-- Family of tower maps with bounded lag. -/
def Bounded (l : S.TLink X x) (m : S.TLink Y y) (f : X.Arrow Y) : Prop :=
  ∃ t, ∀ᶠ i in s.filter, (f i).Sends (l.root i) ((m.root i).down t)

/-- `f'` is the target map corresponding to family `f`. -/
structure Maps (l : S.TLink X x) (m : S.TLink Y y)
    (f : X.Arrow Y) (f' : x ⟶ₜ y) : Prop where
  bounded : l.Bounded m f
  sends {L L' A A'} (h : l.Join L L') (ha : m.Join A A')
    (p : ∀ᶠ i in s.filter, (f i).Sends (L i) (A i)) :
    f'.Sends L' A'
  peek {L L' K K' A A' B B'} (h : l.Join L L') (k : l.Join K K')
    (ha : m.Join A A') (hb : m.Join B B')
    (p : ∀ᶠ i in s.filter, (f i).Sends (L i) (A i))
    (q : ∀ᶠ i in s.filter, (f i).Sends (K i) (B i)) :
    (l.window h k).map (m.window ha hb) (f.peek L K A B) = f'.peek L' K' A' B'

/-- Transfer a bounded family of tower maps. -/
def map (l : S.TLink X x) (m : S.TLink Y y) (f : X.Arrow Y) : x ⟶ₜ y :=
  Classical.epsilon (l.Maps m f)

end StagePortal.Swing.TLink
end OAI.NumberTheory.ShaFiniteness
