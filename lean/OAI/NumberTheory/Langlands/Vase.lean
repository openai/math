module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Header
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Run
public import OAI.NumberTheory.Langlands.LatticeModifications.Ballot
public import OAI.NumberTheory.Langlands.LatticeModifications.Ridge
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber
public import OAI.NumberTheory.Langlands.Casting
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cradle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Stream

/-!
# D seasons

A Rise can be observed in bare and wider modes. In the latter case
only the short price is measured, as in Paper 4. We index lamps by
`Season` to keep the underlying film uniformly expressible; downstream,
two season-lamp normalizations will compute literally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-- Drop all apart cubes. -/
@[instance_reducible]
def Edict.hush {I D ι : Type} {M : Machine I} (e : Edict M D ι) : Edict M D ι :=
  { e with apart := fun _ => False }

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}

namespace Rise

variable (x : Rise l y I)
variable {m : Actual B p} (t : Timbral m)
variable [QLinear B.N] {g : Foundry B S} (s : g.Shop)

/-- Raw island width (when equipment takes the raw width). -/
abbrev W₀ := fun i => (x.isle i).W

/-- Bare-width years. -/
abbrev dYears := t.years s x.host x.W₀

abbrev run (H : I → ℝ) : Lander.Run g.costumer (t.theme x.host) where
  actor := t.castYear s x.host
  win i := t.window (x.host i)
  d := x.W₀
  e := H

/-- Season: bare uses the W-level, paid uses a larger one instead. -/
inductive Season (x : Rise l y I) : Type where
  | bare
  | paid (H : I → ℝ)

namespace Season

variable {x}

@[instance_reducible]
def L : x.Season → I → ℝ
  | .bare => x.W₀
  | .paid H => H

abbrev level (j : x.Season) (i : I) := Cloud.normalize (j.L i)

@[instance_reducible]
def factor : x.Season → I → ℝ
  | .bare => fun _ => 1
  | .paid H => fun i => (Cloud.normalize (H i)).val / (Cloud.normalize (x.W₀ i)).val

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] in
lemma pos (j : x.Season) (i) : 0 < j.factor i := by
  cases j with
  | bare => exact zero_lt_one
  | paid H => exact div_pos (Cloud.normalize _).2 (Cloud.normalize _).2


abbrev socket (j : x.Season) (d : Podium B) (i) := d.armor.socket (j.level i)

@[instance_reducible]
def τ (j : x.Season) (d : Podium B) (i) :
    AT (AF.id (j.socket d i).H.C) (AF.id (j.socket d i).H.C) :=
  match j with
  | .bare => 0
  | .paid H => letI : QLinear d.A.op.C := d.minusQ; d.A.op.scalar (Cloud.normalize (H i)) (Cloud.normalize (x.W₀ i))

@[instance_reducible]
def glow (j : x.Season) (d : Podium B) (i : I) : Lamp d.armor.B where
  H := (j.socket d i).H
  eye := d.armor.eye (j.level i)
  τ := j.τ d i
  factor := j.factor i
  pos := j.pos i

abbrev lamp (j : x.Season) (i) := j.glow (t.here (x.host i)) i

@[instance_reducible]
def viewer (j : x.Season) (r : x.Forms t) :
    Viewer ((x.dYears t s).machine r) where
  lamp := j.lamp t
  mask _ := ()

lemma bare_viewer (r : x.Forms t) :
    (bare : x.Season).viewer t s r = (x.dYears t s).viewer r :=
  rfl

lemma paid_viewer (H) (r : x.Forms t) :
    (paid H : x.Season).viewer t s r = (x.run t s H).paid r :=
  rfl

end Season

variable {t}

/-- Replica years for Actual, on the burst. -/
abbrev replica (p : m.Polished) :
    Costume.Yearly g.costumer ((m.script S).theme x.Rows) :=
  fun _ => m.costume p s

abbrev epYears (p : m.Polished) :=
  (x.replica s p).years (fun i => Cloud.normalize (x.W₀ i.1))

namespace Season

variable {x}

@[instance_reducible]
def epViewer (j : x.Season) (p : m.Polished) (n : x.Pages m) :
    Viewer ((x.epYears s p).machine n) where
  lamp i := j.glow m.toPodium i.1
  mask _ := ()

omit [Serre.Available] [Brew] [Blend] in
lemma bare_epViewer (p) (n : x.Pages m) :
    (bare : x.Season).epViewer s p n = (x.epYears s p).viewer n :=
  rfl

end Season
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

end
end

/-!
# Season vases

We need flexibility on the era constructions:

* Which width at which to use the D office; this comes with season.
* Which orders are being used from Paper 4.
* Which guard width H ≥ season width L.
* Which specialization reel.
* Which policy (ballot) for licensing motion axes.

Later we'll have requirements on all of these. Here we set just
the syntactic choices that determine the edict and kiosk.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise
open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}


/-- Era apparatus. -/
abbrev engine (x : Rise l y I) (s : g.Shop) (r : x.Forms t) :=
  (x.dYears t s).machine r

abbrev Ballot (x : Rise l y I) (s : g.Shop) (r : x.Forms t) (D : Type) :=
  PIT.Ballot (x.engine s r) D

namespace RawD

variable (rd : x.RawD s r) (v : t.Valid) (H : I → ℝ)

@[instance_reducible]
def paper : Coat.Paper (x.engine s r).R where
  coat i := (rd.jD i).coat
  ink i := t.ink v s (x.host i) (Cloud.normalize (H i)) (rd.jD i)

abbrev guard := (rd.paper v H).guard

def storage : (rd.paper v H).Storage :=
  fun i => t.adder v s (x.host i) (Cloud.normalize (H i)) (rd.jD i)

end RawD

namespace Season

abbrev eyes (j : x.Season) (t : Timbral m) := fun i => (j.lamp t i).eye

abbrev ridgeAir (j : x.Season) (t : Timbral m) (U : UFrame I) :=
  ridge U (fun i => (j.lamp t i).film)

section

variable (j : x.Season) (rd : x.RawD s r) (v : t.Valid)
variable {H : I → Heart}

abbrev Reel (a : Coat.Air U H) :=
  Coat.Reel (j.eyes t) (j.ridgeAir t U) (rd.paper v j.L) a

end

/-- Season D office and legacy orders. Has *no* ballot or guard-width. -/
structure Vase (j : x.Season) (s : g.Shop) (r : x.Forms t)
    (U : UFrame I) (f : Face) (D ι : Type) where
  duo : Duplex (j.viewer t s r).lamp D
  head : Heading D ι
  orders : Orders (x.engine s r) D

namespace Vase
variable (a : j.Vase s r U f D ι)

@[instance_reducible]
def office : Office (x.engine s r) D :=
  ⟨j.viewer t s r,a.duo⟩

@[instance_reducible]
def old : Edict (x.engine s r) D ι where
  toWharf := (x.dYears t s).wharf r U f
  head := a.head
  toOrders := a.orders

variable (rd : x.RawD s r) (v : t.Valid) (H : I → ℝ)

abbrev edict (β : x.Ballot s r D) :=
  a.old.poll (rd.guard v H) β

abbrev kiosk :=
  a.office.kiosk (r.station U f) (rd.storage v j.L)

abbrev turns {N : I → Heart} {n : Coat.Air U N} (z : j.Reel rd v n) :=
  (a.kiosk rd v).turns z

end Vase

end Season

/-- Bare D office. -/
@[instance_reducible]
def mug (x : Rise l y I) (s : g.Shop) (r : x.Forms t) (U : UFrame I) (f : Face) :
    (Season.bare : x.Season).Vase s r U f Idle f where
  duo := (bareOffice f ((x.dYears t s).viewer r)).duo
  head := bareHead f
  orders := ((x.dYears t s).edict r U f).hush.toOrders

abbrev epEngine (x : Rise l y I) (s : g.Shop) (p : m.Polished) (n : x.Pages m) :=
  (x.epYears s p).machine n

namespace Season

/-- EP-side analogue, without need of specialized reader. -/
structure Glass (j : x.Season) (s : g.Shop) (p : m.Polished) (n : x.Pages m)
    (U : UFrame I) (f : Face) (D ι : Type) where
  duo : Duplex (j.epViewer s p n).lamp D
  head : Heading D ι
  orders : Orders (x.epEngine s p n) D

/-- Legacy reader selection (bare ignores duo). -/
@[instance_reducible]
def legacy {J : Type} {M : Machine J} (j : x.Season) (V : UFrame J) (o : Office M D) :
    Reader M D :=
  match j with
  | .bare => o.toViewer.reader V
  | .paid _ => o.reader V

namespace Glass
variable {hp : m.Polished} {n : x.Pages m} (a : j.Glass s hp n U f D ι)

@[instance_reducible]
def office : Office (x.epEngine s hp n) D :=
  ⟨j.epViewer s hp n,a.duo⟩

@[instance_reducible]
def edict : Edict (x.epEngine s hp n) D ι where
  toWharf := (x.epYears s hp).wharf n (x.burst U) f
  head := a.head
  toOrders := a.orders

abbrev reader := j.legacy (x.burst U) a.office

end Glass
end Season

/-- Bare Actual office. -/
@[instance_reducible]
def jug (x : Rise l y I) (s : g.Shop) (p : m.Polished) (n : x.Pages m) (U : UFrame I) (f : Face) :
    (Season.bare : x.Season).Glass s p n U f Idle f where
  duo := (bareOffice f ((x.epYears s p).viewer n)).duo
  head := bareHead f
  orders := ((x.epYears s p).edict n (x.burst U) f).toOrders

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise

end
end

/-!
# Posing

Policy-indexed reels for reading in D seasons. Also allow more general
slots to do direct episode movements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open scoped Ac

def cushion (A : Cloud) : ℕ → A.N
  | 0 => 0
  | 1 => tUnit _
  | n+2 => bip (cushion A (n+1)) (tUnit _)

lemma rank_cushion (A : Cloud) : ∀ n, A.W.rank (cushion A n) = n
  | 0 => by rw [cushion, A.W.rank_zero, Nat.cast_zero]
  | 1 => by rw [cushion, A.R.rank_unit, Nat.cast_one]
  | n+2 => by rw [cushion,A.W.rank_bip,A.R.rank_unit,Nat.cast_succ,rank_cushion]

open Filter LatticeModifications Place Supply PIT
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}


variable {k : Cabin}

namespace Pack

variable (u : Pack (chart p) k) (t : Timbral m)

def padding : t.Pad k :=
  fun j => cushion _ (u.copies j).val

def shoot (v : t.Valid) (z : Island l y) (e : Bool) :
    t.Exposure z.v.a k (u.padding t) where
  z := z.turns e u.spin
  t := u.time
  tpos := u.tpos
  scale := u.scale
  pos := u.pos
  tends := tendsto_const_nhds.congr fun i => by
    have := (v.valid z.v.a).slots.rank (u.tpos i)
    rw [((t.V.brew fun _ => m.A).R.rank_tensor),this]
    erw [rank_cushion]
    exact (u.product i).symm

end Pack

namespace Rise

open Timbral

abbrev dBand (x : Rise l y I) := fun i => (x.isle i).v.a

/-- Posing for a reel. We always keep a constant lens. -/
structure Pose (x : Rise l y I) (v : t.Valid) where
  lens : Lens
  probe (i) : t.Probe v (x.dBand i) x.cabin lens
  adjust : I → ℝ → ℝ
  positive (i r) : 0 < r → 0 < adjust i r
  check (i r) : adjust i r * (probe i).readout.scale = r

variable (x) (v : t.Valid)

@[instance_reducible]
def epPose (z : ∀ i, (x.dBand i).Ends x.cabin.J) : x.Pose v where
  lens := epLens m x.cabin
  probe i := t.epProbe v _ _ (z i)
  adjust _ := id
  positive _ _ := id
  check i _ := by rw [t.epProbe_scale, mul_one, id_eq]

@[instance_reducible]
def slotPose (q : k.Reindex x.cabin) {K : I → t.Pad k}
    (u : ∀ i, t.Exposure (x.dBand i) k (K i)) : x.Pose v where
  lens := t.slotLens k
  probe i := t.slotProbe v _ _ k q (u i)
  adjust i r := r / (u i).scale
  positive i _ h := div_pos h (u i).pos
  check i _ := by rw [t.slotProbe_scale, div_mul_cancel₀ _ (u i).pos.ne']

@[instance_reducible]
def pose : x.Reads → x.Pose v
  | .ep e s => x.epPose v (x.turns e s)
  | .slot _ q e u => x.slotPose v q (fun i => (u i).shoot t v (x.isle i) e)


variable {x v}

namespace Pose

variable (z : x.Pose v) (j : x.Season) (U : UFrame I)

abbrev heart := fun i => z.lens.heart (j.level i)

@[instance_reducible]
def air : Coat.Air U (z.heart j) where
  factor i := z.adjust i (j.factor i)
  nonneg i := (z.positive i _ (j.pos i)).le

@[instance_reducible]
def reel (rd : x.RawD s r) : j.Reel rd v (z.air j U) where
  film i := (z.probe i).film (j.level i)
  level _ := .of_forall fun i => z.check i _

end Pose

namespace Season.Vase

variable (a : j.Vase s r U f D ι) (rd : x.RawD s r)

abbrev read (z : x.Pose v) :=
  a.turns rd v (z.reel j U rd)

/-- Reader at a pose determined by policy. -/
abbrev watch (v : t.Valid) (p : x.Reads) :=
  a.read rd (x.pose v p)

end Season.Vase
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
