/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Breeze.Pilot
public import OAI.NumberTheory.RankCircuits.Freeze.Beacon
public import OAI.NumberTheory.RankCircuits.MW.Stage.Convex
public import OAI.NumberTheory.RankCircuits.MW.Wheel.Lit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Breeze
open NSA Growth ScaleSeq HX HX.Obj Square Igneous Freeze

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Cabinet
open scoped Square.CastFees Stage.Bounds Rotor.Hints

variable [PlaceAPI] [SQ.Passage]
variable {z : Archive} {T : Torch z} {S : Stage z.main} {R : Rotor (booth T) S}


open Arena
open Tango hiding Panel
open Assembly

/-- Normalized tide. -/
def current (T : Torch z) (s : Slot) (η : ℝˢ)
    {g : Scale} (l : g ≤ Camp.main.G) (u : Wave z.E) : Loss (wharfAt z s l) :=
  g.res ((2*η)⁻¹) • Loss.owe (T.dock s l (plain z u)) 0


theorem fee' {C : Cabinet} {S : Stage C.z} {u}
    (w : C.Works u) (F : S.V.Flag) :
    C.fee S.s F u = (S.V.unitView.act (C.play S.s u) F.unitPt).owe F.unitPt 0 := by
  rw [Cabinet.fee,←w.sound S.live,Iso.leak_eq_over,←S.volume,←Flag.nowe_zero]
  rw [Arena.Obj.act_eq,Flag.unitPt,Arena.Obj.move_project]

theorem fee {u : Wave z.E} (w : (booth T).Works u) (h : (booth T).Clear u)
    (F : (z.main.X S.s).Flag) :
    (booth T).fee S.s F u =
      (T.dock S.s le_rfl (plain z u) F.unitPt).owe F.unitPt 0 := by
  rw [Torch.dock,←play_cold S.live w h]
  exact fee' (C := booth T) (S := S) w F

theorem energy (x : (booth T).Loop) {t : Test z.E} (b : Blue t)
    (F : (z.main.X S.s).Flag) :
    R.energy x t F = current T S.s R.η le_rfl ((booth T).probe x t) F.unitPt := by
  rw [Rotor.energy,Rotor.p,one_div,current,Loss.smul_apply,max_eq_left (by rw [←one_div]; exact R.pos.le),
    Loss.owe_apply,min_self]
  rw [fee (T := T) (S := S) ((booth T).works_probe x b) (by trop [(booth T).price_probe x b])]


namespace Kiwi
variable (k : Kiwi R)



theorem vec_loop (L : Pole (Dot z.E)) :
    k.fruit.loop L = k.c • aim (idir L.vec) := by
  cases L <;>
    (dsimp only [Palette.loop,fruit,Pole.vec]
     standardize
     funext p
     simp [Keys.sense,add_smul, sub_smul, Pi.single_apply,ite_smul,
       Finset.sum_add_distrib, Finset.sum_sub_distrib,smul_add,smul_sub])

theorem energy_loop (L : Pole (Dot z.E)) {t : Test z.E} (b : Blue t)
    (F : (z.main.X S.s).Flag) :
    R.energy (k.fruit.loop L) t F =
      current T S.s R.η le_rfl (test k.c (idir L.vec) t) F.unitPt := by
  rw [energy _ b,k.vec_loop]
  have e (x : SensorDial z.E) : (booth T).probe x t = query x t := by standardize; rfl
  rw [e]; rfl

theorem lit {c} (cap : R.Cap c)
    {Y : Panel (Dot z.E) → (z.main.X S.s).Flag} (box : ∀ p, (Y p).box c)
    (iso : Mirror (fun p => (Y p).unitPt))
    (cal : ∀ v : Dot z.E → ℤ, v ≠ 0 → ∀ {e : Test z.E}, Blue e →
      Calibrated (fun p => (Y p).unitPt) (fun i => (v i : ℝ))
        (current T S.s R.η le_rfl (test k.c (idir v) e))) :
    k.fruit.Lit c Y := by
  have ne (L : Pole (Dot z.E)) : L.vec ≠ 0 := by
    intro h
    apply Palette.real_ne L
    funext; simp [Pole.real,h]
  refine ⟨cap,box,iso,?_,?_⟩
  · intro L p b
    rw [Rotor.pulse,k.energy_loop L (standard_blue ..)]
    exact Capped.st ((cal _ (ne L) (standard_blue ..)).matches_price p)
  · intro L p e he t ht F _ d
    rw [k.energy_loop L he]
    exact (cal _ (ne L) he).supports p ht F.unitPt d
