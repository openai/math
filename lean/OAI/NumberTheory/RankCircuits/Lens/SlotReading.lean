/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.LensAt
public import OAI.NumberTheory.RankCircuits.Lens.LowLens
public import OAI.NumberTheory.RankCircuits.Lens.HighLens
public import OAI.NumberTheory.RankCircuits.Lens.Reading
public import OAI.NumberTheory.RankCircuits.Lens.PaintVL

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station
open Params Chassis Sheets Plates Trial Factory
variable {z : Station} {g : Scale} {n : HitSide} {L H : Slot} {S : HFinset hPrimes}

namespace LensCross
variable (lc : z.LensCross n L H S)
include lc


/-- Low reading. Requires radial stability only on the wide side. -/
theorem lowRead (gd : g ≤ z.d) (rd : n.Reads L H g)
    (U : (z.X L).Sub) (split : n = .hi → (z.rad L).Split g U) :
    z.LowRead g n L H S (z.rad L) U (fun p => (z.lensLowAt n L H p U).dim) where
  cross := lc
  gd := gd
  reads := rd
  sized := ⟨1,z.rad_sized lc.low⟩
  split := split
  prices _ hp := (lc.lowProjection hp).quote
    (z.radialModel lc.low (lc.has hp) z.valid_canon) gd (rd.hit (lc.hit hp)) U
  legal := by legal

/-- High reading. Requires radial stability only on the wide side.
Also scalar stability and prime log moderate. -/
theorem highRead (gd : g ≤ z.d) (rd : n.Reads L H g)
    (logs : ∀ p : HPrime, p ∈ S → g.Mod p.log)
    (U : (z.X H).Sub) (split : n = .lo → (z.rad H).Split g U)
    (st : z.ScalarStable H g U) :
    z.HighRead g n L H S (z.rad H) U (fun p => (z.lensHighAt n L H p U).dim) where
  cross := lc
  gd := gd
  reads := rd
  sized := ⟨1,z.rad_sized lc.high⟩
  split := split
  prices _ hp := (lc.highProjection hp).quote
    (z.vlModel lc.high (lc.has hp) z.valid_canon) (n.high_sub ..)
    gd (rd.hit (lc.hit hp)) (logs _ hp)
    (by rtrop only [rd,gd,(z.rad_sized lc.high).dim,U.dim_nonneg,U.dim_le]) st
  legal := by legal

theorem lowRead_full {U : (z.X L).Sub} (narrow : n = .lo) :
    z.LowRead z.d n L H S (z.rad L) U (fun p => (z.lensLowAt n L H p U).dim) :=
  lc.lowRead le_rfl lc.reads U (by simp [narrow])

variable {p : HPrime}

theorem low_mono (hp : p ∈ S) : Monotone (z.lensLowAt n L H p) :=
  fun _ _ h => Hom.image_mono _ ((z.barModel L (lc.has hp) .canon).mono h)

theorem high_mono (hp : p ∈ S) : Monotone (z.lensHighAt n L H p) :=
  fun _ _ h => Hom.image_mono _ ((z.barModel H (lc.has hp) .canon).mono h)

theorem low_bot (hp : p ∈ S) : z.lensLowAt n L H p ⊥ = ⊥ := by
  simp [lensLowAt,(z.barModel L (lc.has hp) .canon).bot]

theorem high_bot (hp : p ∈ S) : z.lensHighAt n L H p ⊥ = ⊥ := by
  simp [lensHighAt,(z.barModel H (lc.has hp) .canon).bot]

theorem low_top (hp : p ∈ S) : z.lensLowAt n L H p ⊤ = ⊤ := by
  simp [lensLowAt,(z.barModel L (lc.has hp) .canon).top,(lc.low_surj hp).range]

theorem high_top (hp : p ∈ S) : z.lensHighAt n L H p ⊤ = ⊤ := by
  simp [lensHighAt,(z.barModel H (lc.has hp) .canon).top,(lc.high_surj hp).range]

theorem low_lip (hp : p ∈ S) (U V : (z.X L).Sub) :
    (z.lensLowAt n L H p U).leak (z.lensLowAt n L H p V) ≤
      z.G.res (n.depth L H p) * U.leak V :=
  (lc.lowProjection hp).lip (z.barModel L (lc.has hp) .canon) U V

theorem high_lip (hp : p ∈ S) (U V : (z.X H).Sub) :
    (z.lensHighAt n L H p U).leak (z.lensHighAt n L H p V) ≤
      (4 * z.G.res (n.depth L H p)) * U.leak V :=
  (lc.highProjection hp).lip (z.vlModel lc.high (lc.has hp) z.valid_canon) (n.high_sub ..) U V

end LensCross
end Station
end OAI.NumberTheory.RankCircuits.Square
