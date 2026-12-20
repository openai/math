/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Wheel.Lit
public import OAI.NumberTheory.RankCircuits.MW.Wheel.Raw
public import OAI.NumberTheory.RankCircuits.MW.Palette.Fair

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Palette

open NSA Growth HX HX.Obj Square Cabinet Assembly
open Tango hiding Panel
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : Palette R ι)

open Basin

/-- Lit chart internal to a basin. -/
def Surf {B : Basin R} (Y : Panel ι → B.Pt) := P.Lit B.c (fun p => (Y p).flag)

namespace Lit
variable {P} {c : ℝˢ} {Y : Panel ι → S.V.Flag} (l : P.Lit c Y) {r : ℝ}

def basin (l : P.Lit c Y) (hr : 0 < r) : Basin R :=
  ⟨c,Y 0,r,hr,l.cap⟩

def map (hr : 0 < r) (p : Panel ι) : (l.basin hr).Pt :=
  ⟨Y p,l.box p,show (Y p).nd (Y 0) ≼ 1 by trop only [l.iso p 0]⟩

theorem surf (hr : 0 < r) : P.Surf (l.map hr) := l

end Lit

namespace Surf
variable {P} {B : Basin R} {Y : Panel ι → B.Pt} (l : P.Surf Y) {s : ℝ}
include l

theorem lit : P.Lit B.c (fun p => (Y p).flag) := l

theorem iso (p q) : dist (Y p) (Y q) ^ 2 = p.dsq q :=
  ((((Y p).nd (Y q)).pow 2).eq (l.lit.iso p q)).mpr (.refl _)

theorem reg (p) : P.Reg (Y p) := fun L b =>
  by trop only [l.lit.matches_price L p b,R.pulse_nn (P.loop L) b (Y p).flag]

theorem speed (L : Pole ι) (p) (t : ℝ) :
    dist (Y p) (Y (p.flow L.real t)) ^ 2 = 3*t^2 := by
  rw [l.iso]; simpa using p.dsq_flow (real_ne L) 0 t

theorem bracket (L : Pole ι) (p) {t : ℝ} (ht : 0 < t) {X J}
    (e : P.Energy s L X J) :
    p.price L.real * (1 + br (Y p) (Y (p.flow L.real t)) X / t) ≤ s*J := by
  obtain ⟨d,b,j⟩ := e
  rw [br,l.speed,div_div,add_comm (3*t^2)]
  exact (HasSt.le
    ((HasSt.of_up _).mul (.add .one (.div (.sub
        (.add (((Y p).nd X).pow _) (.mul (.ofNat 3) ((HasSt.of_up t).pow 2)))
        (((Y _).nd X).pow 2))
      (.mul (.ofNat 2) (.of_up t)) (by positivity))))
    j).mpr
    (l.lit.supports L p b t ht X.flag X.box ((Y p).pair X))

theorem supports (L : Pole ι) (p) (hs : s = p.price L.real) {t : ℝ} (ht : 0 < t) :
    Supports t 1 (Y p) (Y (p.flow L.real t)) (P.Energy s L) := by
  subst s
  intro X J e
  have h := (mul_le_mul_iff_right₀ (p.price_pos (real_ne L))).mp (l.bracket L p ht e)
  cash only [h,ht]
theorem post (f : P.Fair B s) (p L J) (hJ : p.price L.real = s*J) :
    f.market.Post (Y p) L J := by
  refine f.post (l.reg p) (hJ ▸ l.lit.matches_price L p false) ?_
  have x := p.price_pos (real_ne L)
  have j : 0 < J := by cash only [x,hJ,f.pos]
  intro q h
  refine ⟨(J-q)/(2*J),by positivity,?_⟩
  intro X K e d
  rw [lt_div_iff₀ (by positivity)] at d
  have low := l.bracket L p (t:=1) zero_lt_one e
  rw [hJ,mul_assoc,div_one] at low
  have le := (mul_le_mul_iff_right₀ f.pos).mp low
  have b : 1 - 2*dist (Y p) X ≤ 1 + br (Y p) (Y (p.flow L.real 1)) X := by
    cash only [dist_nonneg (x:=Y p) (y:=X),l.speed L p 1,
      br_bound (Y p) (Y (p.flow L.real 1)) X]
  cash only [d,le,mul_le_mul_of_nonneg_left b j.le]

end Surf

theorem free {P : Palette R ι} {B : Basin R} {X : B.Pt} {h : ℝ}
    (r : S.Lease B.c X.flag (B.rate*h)) :
    P.spot 0 X h := by
  apply price_of_lease
  simpa [carry,P.gate_zero,play_one S.live] using r
