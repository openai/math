module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Blade
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Gusset
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw

/-! # Blade and Gussets in the bare service -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open Supply Travel _root_.CategoryTheory DG PIT

set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
    {I J J' : Type}

namespace Projector.Gusset
variable {D : Type} [AddCommGroup D] {e : D → Prop}
    {ι : Type} {L : Lab ι} {m : Seal.Mode}
    {x : Lot K I} {y : Lot K J}
    {A : Screen x e L} {B : Screen y e L}
    {F : (A.sec m).C ⟶ (B.sec m).C}
    {b : x.U.Branch y.U} {P : Projector x y b}
    (p : P.Gusset m A B F)

/-- Blade conclusion. -/
def Sharp : Prop :=
  ∀ (k : P.Twins) (a : D) (c c' : x.core.V) (f g),
  Shines k c.val c'.val f g →
  ∀ {W} (t : (A.key m).obj (c',a) ⟶ W) {w} (_ : w ∈ L.tube) (cut : ℝ),
    let q := (B.sec m).P.price w
    q.readIm q.Z cut ((B.key m).map (aimed p.admits a c c' f) ≫ p.shoot t) =
    q.readIm q.Z cut ((B.key m).map (aimed p.admits a c c' g) ≫ p.shoot t)

end Projector.Gusset

variable {S : Theme I} {T : Theme J} {T' : Theme J'}
    {U : UFrame I} {V : UFrame J} {W : UFrame J'}
    {x : Years K S} {y : Years K T} {z : Years K T'}
    {b : U.Branch V} {b' : V.Branch W}

namespace Shift

variable (f : Shift x b y) (g : Shift y b' z) (h : Shift x (b.trans b') z)

abbrev Bastion (c : Seal.Mode) (F : Face) (m : S.Records) (n : T.Records) :=
  (f.projector F m n).Gusset c (x.screen U F m) (y.screen V F n)
    ((bareDepot K c).emit f F m n)

variable {f g h}

def Air.gusset [BareLaw] {p q s F m n r} (a : f.Air p q s F m n r) (c : Seal.Mode) :
    f.Bastion c F m n :=
  ((BareLaw.valid K c).emits a).gusset

end Shift

structure BladeService (K : Ac.{0}) [Tensor K] : Prop where
  sharp (c)
    {I J : Type} {S : Theme I} {T : Theme J}
    {U : UFrame I} {V : UFrame J}
    {x : Years K S} {y : Years K T} {b : U.Branch V}
    {f : Shift x b y} {p q s F m n r} :
    f.Air p q s F m n r →
    Flash.Clear U (x.lot U F m).H →
    ∀ a : f.Bastion c F m n, a.Sharp
  triangle (c)
    {I J J' : Type} {S : Theme I} {T : Theme J} {T' : Theme J'}
    {U : UFrame I} {V : UFrame J} {W : UFrame J'}
    {x : Years K S} {y : Years K T} {z : Years K T'}
    {b : U.Branch V} {b' : V.Branch W}
    {f : Shift x b y} {g : Shift y b' z} {h : Shift x (b.trans b') z}
    {p q v s F m n o r r' r''} :
    f.Chains g h →
    f.Air p q s F m n r →
    g.Air q v s F n o r' →
    h.Air p v s F m o r'' →
    ∀ (a : f.Bastion c F m n) (a' : g.Bastion c F n o) (a'' : h.Bastion c F m o),
      ∃ l, a.Triangle a' a'' l

/-- Blade through bare age. -/
class BladeLaw : Prop where
  service [Serre.Available.{0}] (K : Ac.{0}) [Tensor K] : BladeService K

namespace Shift
variable [BladeLaw]
    {f : Shift x b y} {g : Shift y b' z} {h : Shift x (b.trans b') z}
    {p : x.Buttons} {q : y.Buttons} {v : z.Buttons}
    {s : ℕ → ℕ} {F : Face} {m : S.Records} {n : T.Records} {o : T'.Records}
    {r r' r'' : ℝ}

theorem Air.sharp (af : f.Air p q s F m n r) {c}
    (clear : Flash.Clear U (x.lot U F m).H) (a : f.Bastion c F m n) : a.Sharp :=
  (BladeLaw.service K).sharp c af clear a

theorem Chains.triangle_gusset
    (chain : f.Chains g h)
    (af : f.Air p q s F m n r)
    (ag : g.Air q v s F n o r')
    (ah : h.Air p v s F m o r'') {c}
    (a : f.Bastion c F m n) (a' : g.Bastion c F n o) (a'' : h.Bastion c F m o) :
    ∃ l, a.Triangle a' a'' l :=
  (BladeLaw.service K).triangle c chain af ag ah a a' a''

end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
