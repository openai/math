module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Canton
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Coat
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Stamp

/-!
# Point activation at a shining seal
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Emission Filter Lander _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped _root_.Topology Ac

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}

variable [Serre.Available.{0}] {D : Daylight S} {c : Census}
  {v : Stay h.plate U y} {j : ℕ} {φ : Fleck (fun i => (v.T i).venue) j}
  {a : ℚ}

variable (coat : Coat D h) (P : Permit D c h)
    (morn : Morning D U v.T v.g φ a)
    {e : I → ℝ} (ww : ∀ᶠ i in U.f, 1 ≤ e i)
include coat P

include morn ww in
lemma Coat.seal (n : ℕ) :
    Podium.Shine n (h.narrow e (waxSeal m v.T φ)) U v.g a v.r S.clock.totalDim
      (fun _ b => φ.blot.rent b) :=
  coat v _ morn ww (fun _ _ => ite_eq_left rfl)
    (fun l p t => P.sign morn t l p) n

variable [SprintKit] [PrintedKit]

include morn ww in
lemma Coat.streak :
    Streak h.tag v.d v.T v.g φ a v.r (h.narrow e (waxSeal m v.T φ)) := by
  obtain ⟨_,za,morn'⟩ := morn.lift
  have br := (coat.seal P morn' ww 3).brilliance morn.pos za
  refine ⟨br.lit,.of_forall (fun i => ?_),br.fee,fun lx pos t => P.pre morn (v.tier t) lx pos e⟩
  have sd : (h.treasury (waxSeal m v.T φ i)).Sound := Backdrop.Opals.sound ..
  exact sd.joins _ _ _

lemma Coat.points :
    PointLights D m.outpost h.plate h.tag where
  settles := P.settles
  issue ww season winter under covers ok sub morn := by
    obtain ⟨_,final,climate⟩ := season.limit
    exact ⟨_,coat.streak
      (v := ⟨⟨_,_,_,_,_,season.fits,final,climate,winter,under,covers,sub,_,morn.slots⟩,_,ok⟩)
      P morn ww⟩


end OAI.NumberTheory.Langlands.LatticeModifications.KH
