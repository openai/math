/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pool.Hits
public import OAI.NumberTheory.RankCircuits.Lens.LensAt
public import OAI.NumberTheory.RankCircuits.Flags.Zip

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square.Station

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

variable (z : Station)

/-- Lens pool, low narrow. -/
abbrev pool (L H : Slot) :=
  Πₕ i : z.hitIdx L H, z.lensObj .lo L H (ival i)

@[legal] theorem legal_pool : Legal z.pool := by unfold pool; legal

variable {L H : Slot} {p : HPrime}

/-- Project a canonical reduction by a surjective map. -/
def paintCut {A : z.H.Obj} (hp : z.Has p) (f : z.Y L p .canon ⟶ₕ A)
    (h : f.Surjective) : CutMap (z.X L) A where
  toFun U := f.image (z.paint L p .canon U)
  mono := fun _ _ e => f.image_mono ((z.home ..).red_mono hp e)
  bot := by rw [paint,(z.home ..).red_bot hp,f.image_bot]
  top := by rw [paint,(z.home ..).red_top hp,f.image_top,h.range]
  legal := by legal

@[legal] theorem legal_paintCut : Legal (@paintCut z) := by unfold paintCut; legal

variable {s t : Slot} {k : ℕˢ}

def loCut (hp : z.Pairing s t p k) (l : z.Live L) (a : s ≤ L) :
    CutMap (z.X L) (z.Lens s t p) :=
  z.paintCut hp.has (z.loOn s t L p) (z.loOn_surj hp l a)

@[legal] theorem legal_loCut : Legal (@loCut z) := by unfold loCut; legal

theorem loCut_eq (hp : z.Pairing s t p k) (l : z.Live L) (a : s ≤ L) (U) :
    z.loCut hp l a U = (z.loOn s t L p).image (z.paint L p .canon U) := rfl

/-- Single hit of a pool, low. -/
def poolLowCut (hp : p ∈ z.hits L H) :
    CutMap (z.X L) (z.lensObj .lo L H p) :=
  z.loCut (z.hits_pairing hp) (z.hits_low hp) (HitSide.lo.low_sub ..).le

@[legal] theorem legal_poolLowCut : Legal (@poolLowCut z) := by
  unfold poolLowCut; legal

theorem poolLowCut_eq (hp : p ∈ z.hits L H) (U) :
    z.poolLowCut hp U = z.lensLowAt .lo L H p U := rfl

def poolLow (L H : Slot) : CutMap (z.X L) (z.pool L H) where
  toFun U := Sub.pi fun i : z.hitIdx L H => z.poolLowCut (z.mem_hits_ival i) U
  mono := fun _ _ e => Sub.pi_mono (fun i => (z.poolLowCut _).mono e)
  bot := by simp only [CutMap.bot, Sub.pi_bot]
  top := by simp (disch := licit) only [CutMap.top, Sub.pi_top]
  legal := by legal

@[legal] theorem legal_poolLow : Legal z.poolLow := by unfold poolLow; legal

theorem poolLow_eq (U) :
    z.poolLow L H U = Sub.pi fun i => z.lensLowAt .lo L H (ival i) U := rfl

def hiCut (hp : z.Pairing s t p k) (l : z.Live H) (a : t ≤ H) :
    CutMap (z.X H) (z.Lens s t p) :=
  z.paintCut hp.has (z.hiOn s t H p) (z.hiOn_surj hp l a)

@[legal] theorem legal_hiCut : Legal (@hiCut z) := by unfold hiCut; legal

theorem hiCut_eq (hp : z.Pairing s t p k) (l : z.Live H) (a : t ≤ H) (U) :
    z.hiCut hp l a U = (z.hiOn s t H p).image (z.paint H p .canon U) := rfl

/-- Single hit of a pool, high. -/
def poolHighCut (hp : p ∈ z.hits L H) :
    CutMap (z.X H) (z.lensObj .lo L H p) :=
  z.hiCut (z.hits_pairing hp) (z.hits_high hp) (HitSide.lo.high_sub ..).le

@[legal] theorem legal_poolHighCut : Legal (@poolHighCut z) := by
  unfold poolHighCut; legal

theorem poolHighCut_eq (hp : p ∈ z.hits L H) (U) :
    z.poolHighCut hp U = z.lensHighAt .lo L H p U := rfl

def poolHigh (L H : Slot) : CutMap (z.X H) (z.pool L H) where
  toFun U := Sub.pi fun i : z.hitIdx L H => z.poolHighCut (z.mem_hits_ival i) U
  mono := fun _ _ e => Sub.pi_mono (fun i => (z.poolHighCut _).mono e)
  bot := by simp only [CutMap.bot, Sub.pi_bot]
  top := by simp (disch := licit) only [CutMap.top, Sub.pi_top]
  legal := by legal

@[legal] theorem legal_poolHigh : Legal z.poolHigh := by unfold poolHigh; legal

theorem poolHigh_eq (U) :
    z.poolHigh L H U = Sub.pi fun i => z.lensHighAt .lo L H (ival i) U := rfl

end OAI.NumberTheory.RankCircuits.Square.Station
