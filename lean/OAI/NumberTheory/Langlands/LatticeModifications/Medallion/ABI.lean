module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auctioneer
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Treaty
public import OAI.NumberTheory.Langlands.LatticeModifications.Cost

/-!
# Epoch medallion

* Syntax (`Minted`, `Coined`) for issuing Year impulse pairs
* API: from a license to deals and masked costs

`t.fx` (left side) houses Y; `t.fy` (right) X. Thus the carrier
comparison is right to left; `cross` arguments X then Y. The
`payX` deal is fixed across Y licenses.

No API activation here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Medallion

open Emission Supply PIT Cuisine DG Pair Pair.Illum Exchange.Borealis Tide Stereo
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

section

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
  {U : UFrame I} {m : f.records I}
  {F G : Face} {t : Twin}
  {Z : Type}

abbrev bare (e : Spool f U) (m : f.records I) (c : Seal.Mode) (p : Bay F) :=
  Bare e F m c p.Wide

abbrev paid (e : Spool f U) (m : f.records I) (c : Seal.Mode) (p : Bay F)
    (k : XP.Narrow (f.years I)) (a : ℚ) :=
  Paid e F m c k a (Aim p.Wide p a)

section

variable {p : Bay F} {k : XP.Narrow (f.years I)} {a : ℚ}
  {e : Spool f U} {c : Seal.Mode}

lemma bare.allows_iff (x : bare e m c p) {w} : x.allows w ↔ p.Wide w :=
  ⟨fun h => h.sel, fun h => ⟨h.1,h⟩⟩

lemma paid.allows_iff (u : paid e m c p k a) (hp : p.Sound) (ha : 0 < a) {w b} :
    u.allows w b ↔ Aim p.Wide p a w b :=
  ⟨fun h => h.sel, fun h => ⟨h.live hp ha,h⟩⟩

lemma paid.allows_zero (u : paid e m c p k a) (hp : p.Sound) (ha : 0 < a)
    (x : bare e m c p) {w} (h : x.allows w) : u.allows w 0 := by
  have h := x.allows_iff.mp h
  exact (u.allows_iff hp ha).mpr (.free h hp ha h.1.nonneg h.2)

end

section Deals

variable {e : Spool f U} {c : Seal.Mode} (r : Recipe U (f.lamp m) Z)
  {k : XP.Narrow (f.years I)} {a : ℚ}
  {l w : Qty → Prop} {pose : Qty → ℚ → Prop}

abbrev bothBare (fee : Qty → Z → ℝ)
    (y : Bare e G m c l) (x : Bare e F m c w) : Deal y.hall x.hall Z :=
  auction r (fun q _ _ => fee q) y.mount y.lens y.isOpen x.mount x.lens x.isOpen

abbrev payY (fee : Qty → ℚ → Z → ℝ)
    (v : Paid e G m c k a pose) (x : Bare e F m c w) : Deal v.hall x.hall Z :=
  auction r (fun q b _ => fee q b) v.mount v.lens v.isOpen x.mount x.lens x.isOpen

abbrev payX (fee : Qty → ℚ → Z → ℝ)
    (y : Bare e G m c l) (u : Paid e F m c k a pose) : Deal y.hall u.hall Z :=
  auction r (fun q _ b => fee q b) y.mount y.lens y.isOpen u.mount u.lens u.isOpen

end Deals

variable [GeneralizedBooleanAlgebra Z]
  (p : (f.years I).Buttons) (s : ℕ → ℕ)
  (σ : Strait t) (a : ℚ) (r : Recipe U (f.lamp m) Z)

omit [Db.Law] in
lemma changeGood {σ : Strait t} {r : Recipe U (f.lamp m) Z} {fee fee' : Qty → Z → ℝ}
    (h : r.Good (m.station U t.face) σ.Wide fee)
    (e : ∀ q, σ.Wide q → ∀ z, fee q z = fee' q z) :
    r.Good (m.station U t.face) σ.Wide fee' where
  earns {x _ _ _ _} hx s := by
    rw [← show fee x = fee' x from funext (e x hx)]
    exact h.earns hx s
  sends := h.sends

structure Minted (fee : Qty → Z → ℝ) : Prop where
  ready : Ready U p s t m
  inert : f.W.Inert
  sound : σ.Sound
  pos : 0 < a
  act : Tide.Active σ m r
  good : r.Good (m.station U t.face) σ.Wide fee
  punch : ∃ high, Punch t U m r high ∧ ∀ q, σ.Wide q → high q

section License

variable (kY kX : XP.Narrow (f.years I))
  (feeY feeX : Qty → ℚ → Z → ℝ) (cross : Qty → ℚ → ℚ → Z → Prop)

structure Treats (z : Primetime.Zoom t Z) (k : Bool → XP.Narrow (f.years I))
    (v : ℝ) : Prop where
  strait : z.σ = σ
  aperture (i) : z.aperture i = a
  left : k false = kY
  right : k true = kX
  treaty : Lease.PairTreaty z r k v
  left_fee (q b) : Aim σ.Wide σ.left a q b → ∀ ω, feeY q b ω = v * z.xi false q b ω
  right_fee (q b) : Aim σ.Wide σ.right a q b → ∀ ω, feeX q b ω = v * z.xi true q b ω
  cont (i b ω) : ContinuousOn (fun q => z.xi i q b ω) {q | z.lease i q b}
  crosses (q b d ω) : Aim σ.Wide σ.right a q b → Aim σ.Wide σ.left a q d →
    cross q b d ω → z.cross true q b d ω

structure Coined : Prop where
  left : kY.Backed U t.fx a m p s
  right : kX.Backed U t.fy a m p s
  treats : ∃ z k v, Treats σ a r kY kX feeY feeX cross z k v

end License

section

variable (fee : Qty → Z → ℝ) (c : Seal.Mode)

abbrev wage (r : Recipe U (f.lamp m) Z) (σ : Strait t)
    (p : Bay F) (a : ℚ) (k : XP.Narrow (f.years I)) :=
  r.bonus σ.Wide p a fun b => ((k.office F a m).duo.hi b).salad U

/-- A bound on the rank of the supremum (`max`, specifying the common object explicitly). -/
def Cap (kY kX : XP.Narrow (f.years I)) (q : Qty) (b d : ℚ) (ω : Z) (δ : ℝ) : Prop :=
  Aim σ.Wide σ.right a q b → Aim σ.Wide σ.left a q d →
  ∀ {box y n w}, Swell ((f.years I).machine m) (m.station U t.face) q box y n w →
    rk (max (α := Sb (r.total ω q box).obj)
      ((wage r σ σ.right a kX).share ω q b box)
      ((wage r σ σ.left a kY).share ω q d box)) ≤ w * δ

section

variable {σ a r}
  {kY kX : XP.Narrow (f.years I)}
  {feeY feeX : Qty → ℚ → Z → ℝ} {cross : Qty → ℚ → ℚ → Z → Prop}
  {z : Primetime.Zoom t Z} {k : Bool → XP.Narrow (f.years I)} {v : ℝ}

omit [Db.Law]
variable (h : Treats σ a r kY kX feeY feeX cross z k v)
include h

lemma Treats.lease (i) :
    z.lease i = Aim σ.Wide (Primetime.bay σ i) a := by
  unfold Primetime.Zoom.lease
  rw [h.strait, h.aperture]

lemma Treats.salaryY :
    Lease.salary z r k false = wage r σ σ.left a kY := by
  unfold Lease.salary Lease.desk
  rw [h.strait, h.aperture, h.left]
  rfl

lemma Treats.salaryX :
    Lease.salary z r k true = wage r σ σ.right a kX := by
  unfold Lease.salary Lease.desk
  rw [h.strait, h.aperture, h.right]
  rfl

lemma Treats.cap {q b d ω δ}
    (bd : z.lease true q b → z.lease false q d →
      ∀ {box y n w}, Swell ((f.years I).machine m) (m.station U t.face) q box y n w →
        rk (Lease.portion z r k true ω q b box ⊔
          Lease.portion z r k false ω q d box) ≤ w * δ) :
    Cap σ a r kY kX q b d ω δ := by
  intro hx hy box y n w sw
  have e := bd (by rw [h.lease]; exact hx) (by rw [h.lease]; exact hy) sw
  rw [Lease.portion_eq, Lease.portion_eq] at e
  unfold Lease.salary Lease.desk at e
  rw [h.strait, h.aperture true, h.aperture false, h.left, h.right] at e
  exact e

end

structure Coin (kY kX : XP.Narrow (f.years I))
    (feeY feeX : Qty → ℚ → Z → ℝ) (cross : Qty → ℚ → ℚ → Z → Prop) : Prop where
  nightY : Nighttime f U t.fx m c kY a s
  nightX : Nighttime f U t.fy m c kX a s
  left (e : Spool f U) : Nonempty (paid e m c σ.left kY a)
  right (e : Spool f U) : Nonempty (paid e m c σ.right kX a)
  playsY {e : Spool f U} (v : paid e m c σ.left kY a) (x : bare e m c σ.right) :
    (payY r feeY v x).Plays (stepBank U _)
  playsX {e : Spool f U} (y : bare e m c σ.left) (u : paid e m c σ.right kX a) :
    (payX r feeX y u).Plays (stepBank U _)
  pullX {e : Spool f U} (y : bare e m c σ.left) (j : y.Eye)
    {x : bare e m c σ.right} {u : paid e m c σ.right kX a}
    {i k} (s : Slip x u i k) (ω) :
    (y.hall.wire j ◁ₐ s.incl).pull ((bothBare r fee y x).ker j i ω)
      = (payX r feeX y u).ker j k ω
  pullY {e : Spool f U} {y : bare e m c σ.left} {v : paid e m c σ.left kY a}
    {j k} (s : Slip y v j k) (x : bare e m c σ.right) (i : x.Eye) (ω) :
    (s.incl ▷ₐ x.hall.wire i).pull ((bothBare r fee y x).ker j i ω)
      = (payY r feeY v x).ker k i ω
  carrier {e : Spool f U}
    {x : bare e m c σ.right} {u : paid e m c σ.right kX a}
    {y : bare e m c σ.left} {v : paid e m c σ.left kY a}
    {i k j l} (s : Slip x u i k) (t : Slip y v j l) {ω} :
    cross (j.w + i.w) (u.rate k) (v.rate l) ω →
    maskCost ω ((bothBare r fee y x).ker j i)
      ((y.hall.wire j ◁ₐ s.incl).range ⊔ (t.incl ▷ₐ x.hall.wire i).range) ≤
    maskCost ω ((bothBare r fee y x).ker j i) (t.incl ▷ₐ x.hall.wire i).range
  cap {e : Spool f U}
    {x : bare e m c σ.right} {u : paid e m c σ.right kX a}
    {y : bare e m c σ.left} {v : paid e m c σ.left kY a}
    {i k j l} (s : Slip x u i k) (t : Slip y v j l) {ω δ} :
    Cap σ a r kY kX (j.w + i.w) (u.rate k) (v.rate l) ω δ →
    maskCost ω ((bothBare r fee y x).ker j i)
      ((y.hall.wire j ◁ₐ s.incl).range ⊔ (t.incl ▷ₐ x.hall.wire i).range) ≤ δ

structure Mint : Prop where
  dayY : Daytime f U t.fx m c s
  dayX : Daytime f U t.fy m c s
  left (e : Spool f U) : Nonempty (bare e m c σ.left)
  right (e : Spool f U) : Nonempty (bare e m c σ.right)
  plays {e : Spool f U} (y : bare e m c σ.left) (x : bare e m c σ.right) :
    (bothBare r fee y x).Plays (stepBank U _)
  coin {kY kX feeY feeX cross} : Coined p s σ a r kY kX feeY feeX cross →
    Coin s σ a r fee c kY kX feeY feeX cross

end

end

class API : Prop where
  mint {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
    {U : UFrame I} {m : f.records I} {Z : Type} [GeneralizedBooleanAlgebra Z]
    {t : Twin} {p : (f.years I).Buttons} {s : ℕ → ℕ}
    {σ : Strait t} {a : ℚ} {r : Recipe U (f.lamp m) Z} {fee} :
    Minted p s σ a r fee → ∀ (c : Seal.Mode), c.up → Mint p s σ a r fee c

end OAI.NumberTheory.Langlands.LatticeModifications.Medallion
