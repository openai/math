module

public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.TensorOp
public import OAI.NumberTheory.Langlands.GenericCylinder
public import OAI.NumberTheory.Langlands.Low.Dock.Burst
public import OAI.NumberTheory.Langlands.LatticeModifications.Harrier
public import OAI.NumberTheory.Langlands.StorageFinite
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.Voice
public import OAI.NumberTheory.Langlands.Spigot
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.CategoryTheory.Langlands.WindowTensor

/-!
# Actual sky samples with landing facilities

At *any* evaluation at an arithmetic finite prime. Actor facilities support a
prescribed label pack; in fact the sample need not depend on that pack.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open ArithmeticIntersections Arith

section

variable [GenericKit.{0}] [HaveSys]
variable (B : Base) [Full B.R] [SlopeTensor B.R]
variable (p : Nat.Primes) [(B.prime p).Central]

/-- Landing quality conditions. -/
structure Landed [Wires.ExtensionKit.{0,0}]
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    [StarTensor C] [WindowTensor C]
    (s : SkySample (B.prime p) C)
    {S : Store.{0}} {D : ChartBook S}
    {N : Ac.{0}} [Tensor N] {P : PackOn D N} {J : TFun N B.R.N}
    (L : Low.Landing C P J) : Prop where
  cast : L.enter.seq L.F = s.projection
  harrier : Harrier B.R (B.prime p) P J s L
  spools : Spools B.R (B.prime p) L.enter s L.F
  exhibits : L.label.Exhibits
  rote {d} (hd : 0 < d) : (L.B.R.port hd).active.Rote L.enter
  rank (X) : L.B.W.rank (L.enter X) = len B.R.N X
  complete : LengthComplete L.B.C
  pulls : L.B.S.Pulls
  routes (r : S.Routes) : ∃ t, L.label.ρ.Serves r t
  supply : Spigot.Supply (fun X : B.R.N.op => len B.R.N X.unop) →
    Spigot.Supply (fun X : L.B.N.op => L.B.W.rank X.unop)

/-- Actual scalar sample and facilities. -/
structure Airport (e : (B.prime p).Eval) where
  C : Ac.{0}
  [abel : Abel C]
  [depth : TauDepth C]
  [measured : Measured C]
  [core : LocalCore C]
  [sem : SemTensor C]
  [tail : TailTensor C]
  [star : StarTensor C]
  [window : WindowTensor C]
  [complete : LengthComplete C]
  [scalar : Subsingleton (Eval C)]
  s : SkySample (B.prime p) C
  site : s.e = e
  actual : s.Actual
  attained : (s.projection.seq (genT C)).wireSys.Attained
  land [Wires.ExtensionKit.{0,0}] {S : Store.{0}} [S.Pulls] {D : ChartBook S}
    {N : Ac.{0}} [Tensor N] (P : PackOn D N) (J : TFun N B.R.N)
    (h : P.Small (fun X => len B.R.N (J X))) :
    ∃ L : Low.Landing C P J, Landed B p s L

attribute [instance] Airport.abel Airport.depth Airport.measured Airport.core Airport.sem
  Airport.tail Airport.star Airport.window Airport.complete Airport.scalar

end

class AirportAPI [GenericKit.{0}] : Prop where
  airport [HaveSys] (B : Base) [B.Valid]
    [Full B.R] [SlopeTensor B.R]
    (p : Nat.Primes) [(B.prime p).Central] (e) :
    Nonempty (Airport B p e)

end OAI.NumberTheory.Langlands.LatticeModifications
