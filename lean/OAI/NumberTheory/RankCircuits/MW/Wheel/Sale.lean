/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Wheel.Ring
public import OAI.NumberTheory.RankCircuits.MW.Palette.Insert
import OAI.NumberTheory.RankCircuits.MW.Palette.Zero
import OAI.NumberTheory.RankCircuits.MW.Rotor.Main
import OAI.NumberTheory.RankCircuits.MW.Rotor.Flight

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

open Real (exp)
open Tango.Panel (straight)
open Basin

theorem fair {B : Basin R} {s : ℝ} (e : B.rate = P.ρ*s) (pos : 0 < s) :
    P.Fair B s := ⟨e,pos,R.bg,R.brokers⟩

/-- Full positive mark applied. -/
abbrev stake := carry S P.mark

theorem gate_positive : P.gate (signed (fun _ => true)) = P.mark := by
  rw [gate_signed,pass_positive]

namespace Surf
variable {P} {B : Basin R} {Y : Panel ι → B.Pt} (l : P.Surf Y)
include l

/-- Sharp diagonal full-sign pricing. -/
theorem terms {k} (r : Lets S B.c (fun p => (Y p).flag) k)
    (base : P.ρ ≠ 0 → B.rate = P.ρ)
    (p : Panel ι) (d : p.Diagonal) (ε : ι → Bool) :
    (∀ h, P.spot (signed ε) (Y p) h → P.ρ * p.swap.charge ≤ B.rate*h) ∧
    (∀ h, P.spot 0 (Y p) h →
      P.spot (signed ε) (Y p) (h + P.ρ*p.swap.charge/B.rate)) := by
  have v := signed_valid C ε
  by_cases z : P.ρ = 0
  · rw [z,zero_mul,zero_div]
    simp only [add_zero]
    exact ⟨fun h t => mul_nonneg B.pos.le (Price.nn t),
      fun _ t => collapsed R.brokers z (l.reg p) t v⟩
  let f := P.fair (B:=B) (s:=exp (0+0)) (by simp [base z]) (Real.exp_pos _)

  let x : Cell ι := ⟨p.a,p.b,p.logDiag⟩
  have q : ring 0 0 straight x = p := by simpa [ring_straight,x] using d.eq
  have t : tariff straight (signed ε) x = p.swap.charge := by
    have e : p.swap = Panel.diag x.v x.u x.c := (congrArg Panel.swap d.eq).symm
    simp_rw [tariff,load_straight,signed_mass,e,Panel.charge_diag,
      Real.exp_add,one_mul,Finset.mul_sum]
  have w := (l.wheel 0 0 f r).panel straight
  have free := w.live_zero x
  obtain ⟨paid,eq⟩ := w.spot_price (W:=signed ε) v x
  rw [q] at free paid eq
  rw [t] at eq
  rw [← base z,mul_div_cancel_left₀ _ B.pos.ne']
  constructor
  · intro h g
    have b := Market.spot_le paid.val g
    exact mul_le_mul_of_nonneg_left (by linarith only [eq,b,free.nn]) B.pos.le
  · intro h g
    exact Market.up paid.val paid.price (by rw [eq]; gcongr; exact Market.spot_le free.val g)
end Surf

theorem basePrice : ∃ r, 0 < r ∧ (P.ρ ≠ 0 → r = P.ρ) := by
  by_cases h : P.ρ = 0
  · exact ⟨1,one_pos,fun n => (n h).elim⟩
  · exact ⟨_, lt_of_le_of_ne P.nonneg (Ne.symm h),fun _ => rfl⟩

namespace Lit
variable {P} {c : ℝˢ} {Y : Panel ι → S.V.Flag} (l : P.Lit c Y)
include l

/-- Recovery at the full mark. -/
theorem sale {k} (r : Lets S c Y k)
    {p : Panel ι} (d : p.Diagonal) {h} (a : S.Lease c (Y p) h) :
    S.Lease c (P.stake (Y p)) (h + P.ρ*p.swap.charge) := by
  obtain ⟨_,pos,base⟩ := P.basePrice
  let B := l.basin pos
  have w := (l.surf pos).terms r base p d (fun _ => true)
  have g := w.2 (h/B.rate) (free (by rw [mul_div_cancel₀ h B.pos.ne']; exact a))
  rw [spot,gate_positive] at g
  have e := Price.lease g
  rw [← add_div,mul_div_cancel₀ _ B.pos.ne'] at e
  exact e

/-- Sharp insertion at a diagonal point, allowing a prescribed starting flag
representative with good height and pulse. -/
theorem insert (cheap : ∀ p, Capped (S.invoice (Y p)) 0)
    {g : Scale} (lo : S.r ≤ g) (hi : g < S.k.f)
    {p : Panel ι} (d : p.Diagonal)
    {F : S.V.Flag} (a : P.Anchor c F (dues p)) (n : F.nd (Y p) ≺ 1) :
    P.Insert c F g (P.ρ*p.swap.charge) := by
  obtain ⟨_,pos,base⟩ := P.basePrice
  let Z := l.map pos p
  let X : (l.basin pos).Pt := ⟨F,a.box,Z.mem (show F.nd (Y p) ≼ 1 by trop only [n])⟩
  have x : dist X Z = 0 := ((X.nd Z).eq .zero).mpr
    (show F.nd (Y p) =ₐ[2] 0 by trop only [n])
  rw [← bill_dues]
  apply insert_sharp X a lo hi
  rintro ε h ⟨G,y,f⟩
  rw [bill_dues]
  have r : Lets S c Y 0 := ⟨le_rfl,fun q => by
    rw [zero_mul]; exact S.lease (l.box q) (cheap q)⟩
  have z : dist Z G = 0 := by
    rw [dist_comm] at x
    linarith only [dist_triangle Z X G,x,y,dist_nonneg (x:=Z) (y:=G)]
  exact ((l.surf pos).terms r base p d ε).1 h ⟨G,z,f⟩
