/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Rod.Pitch
public import OAI.NumberTheory.RankCircuits.Pas.Recurrence.Rotor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX Pas
set_option synthInstance.maxSize 4096

namespace Pas

/-- Compatible axis assignment. -/
def chordAxis (j : ℤ) : Fin 12 :=
  if j = 0 then 0 else if j = 1 then 1 else ⟨2 + (j%3).toNat, by omega⟩

lemma chord_small (j) : chordAxis j < 8 := by
  show (chordAxis j).val < 8
  unfold chordAxis; split_ifs <;> norm_num; omega

lemma chord_ne {i j} (h : i=0 ∨ i=1 ∨ j=i+1 ∨ j=i+2) (e : i ≠ j) : chordAxis i ≠ chordAxis j := by
  apply ne_of_apply_ne Fin.val
  unfold chordAxis; split_ifs <;> norm_num <;> omega

end Pas

namespace Assembly.Cab
variable [PlaceAPI] {z : Archive} {p : HPrime}
variable {X : z.main.H.Obj} (F : Cab z) (K : Deck z p X)

local notation "a" => traceP z.E p
local notation "P" => (p.nat:ℤˢ)
local notation "D" => (P - a + 1)

namespace Boiler
variable {F K} (B : Boiler F K)
local notation "Y" => B.steam

def roller (g : Gear) (step : ℤ → ℝˢ) (θ C : ℝ) : Rotor X.Flag where
  C := C
  θ := θ
  p := P
  «a» := traceP z.E p
  step := step
  full := g = .rollers
  d U V := (U.nd V).val
  o := Y
  M j b Z := F.hum K g j (chordAxis j) b • Z



namespace Pitch
variable {B} {g : Gear} {step : ℤ → ℝˢ} {θ C : ℝ} (h : B.Pitch g step θ C)
include h
local notation "M" => F.hum K g
variable {b : ℤˢ}


omit h [PlaceAPI] in
lemma mist_iff (x y : X.Flag) : Mist 2 x y ↔ (x.nd y).val ≺ 1 := by
  constructor <;> intro k <;> rtrop only [k]

local notation "R" => B.roller g step θ C

lemma good : (R).Good where
  C_nn := h.rate
  p_pos := by show 0 < P; standardize; exact_mod_cast p.prop.pos
  phase := by
    dsimp only [roller]; push_cast; exact h.phase
  step_next j _ := by dsimp only [roller]; push_cast; exact h.rise j
  step_pos j _ := h.pos j
  step_tiny j _ := h.tiny j
  fog := ⟨fun x => congrArg Scale.R.val x.unitPt.d_self, fun x y => congrArg Scale.R.val (x.unitPt.d_comm y.unitPt),
    fun x y z => x.unitPt.d_triangle y.unitPt z.unitPt⟩
  iso _ _ _ _ _ := congrArg Scale.R.val (nd_smul ..)
  speed j hj _ hb := h.speed_all j hj (chordAxis j) hb
  comm i j k _ _ _ _ hb hc := by
    have e : i=j ∨ chordAxis i ≠ chordAxis j :=
      or_iff_not_imp_left.mpr (chord_ne (by omega))
    intro Z
    dsimp only [roller]
    rw [← mul_smul,← mul_smul,(hum_comm (chord_small _) (chord_small _) e
      (h.fits (j:=i) hb) (h.fits (j:=j) hc)).eq]
  add j _ _ _ hb hc :=
    (mist_iff ..).mp <| B.hum_add (chord_small j) j (h.fits (j:=j) hb) (h.fits (j:=j) hc)
  relation j _ _ hb :=
    (mist_iff ..).mp <| h.relation (i:=chordAxis j) (o:=chordAxis (j+1)) (r:=chordAxis (j+2)) j
      ⟨chord_small _,chord_small _,chord_small _,chord_ne (by omega) (by omega),
       chord_ne (by omega) (by omega), chord_ne (by omega) (by omega)⟩
      (h.fits (j:=j+2) hb)


variable {u : ℝ} {j m : ℤ} {i o : Fin 12}

lemma matchAxis (hi : i < 8) (hb : HasSt (b * step j) u) :
    Mist 2 (M j i b • Y) (M j (chordAxis j) b • Y) :=
  h.axis j hi (chord_small _) (h.fits (j:=j) (by trop only [hb]))

lemma wobble (hg : g = .rollers) {c : ℤˢ} (hi : i < 8) (ho : o < 8)
    (hb : HasSt (b * step j) u) (hc : HasSt (c * step m) u) :
    (M j i b • Y).nd (M m o c • Y) ≤ₐ[2] z.main.G.ofReal (Roll.wobble θ (4*C) u m j) := by
  have q : ((M j (chordAxis j) b • Y).nd (M m (chordAxis m) c • Y)).val
      ≤ₐ[2] std (Roll.wobble θ (4*C) u m j) :=
    h.good.return_wobble (i:=m) (j:=j) hg hb hc
  rtrop only [q,(h.matchAxis hi hb).nd (h.matchAxis ho hc)]

lemma formula (hg : g = .rollers) (hi : i < 8) {c d : ℤˢ}
    (hb : HasSt (b * step j) u)
    (hc : HasSt (c * step 0) (Roll.va θ (j*θ) * u))
    (hd : HasSt (d * step 1) (Roll.vb θ (j*θ) * u)) :
    Mist 2 (M j i b • Y) (M 0 0 c • M 1 1 d • Y) :=
  (h.matchAxis hi hb).trans ((mist_iff ..).mpr (h.good.formula (j:=j) hg hb hc hd))
