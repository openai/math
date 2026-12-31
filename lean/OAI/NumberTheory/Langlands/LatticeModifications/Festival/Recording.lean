module

public import OAI.NumberTheory.Langlands.LatticeModifications.Soundcheck
public import OAI.NumberTheory.Langlands.Light
public import OAI.NumberTheory.Langlands.Digit.API
import OAI.NumberTheory.Langlands.Fr.Clear
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid.ScreenBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGoodPull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Valid

/-!
# Playlist regularity

From regular physical readings and thermal accompaniment.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Festival

open _root_.Filter EN Lab Compression ArithmeticIntersections Arith Meters

variable {B : Base} {T : PlaceTower} {p : Nat.Primes}

section Local

variable {N : Sky finiteKit B.R} [N.Good] {M : Sky.Screen B N (Physical.script T)}
    {w : ℝ} {E} (hm : M.Valid E Physical.rate w) (hp : p ∈ E)
include hm hp


variable [Digit.API] [LightAPI] [PlayedAPI] [EvalAPI]

theorem played_tape {ι : Type} [Fintype ι] [DecidableEq ι]
    {A} {z : Msg ι Unit A} (hz : z.Valid) {s : Traj p ι} (hs : s.Sane)
    {t} (ht : 0 ≤ t) :
    OnTape N fun e : (B.prime p).Eval =>
      played (Physical.model (M.eval e)) z s.Λ s.M t := by
  have hb : Bright N w := ⟨hm.pos, fun A => hm.rate_eq A⟩
  let v := B.prime p
  let P := Physical.model (M.prime p)
  let Q (e : v.Eval) := Physical.model (M.eval e)
  have hp₁ : Player P w :=
    ⟨Physical.valid (hm.good_prime hp) hm.pos (hb.loc v).rate, hb.loc v⟩
  have hp₂ (e) : Player (Q e) w :=
    ⟨Physical.valid (hm.good_eval hp e) hm.pos (hb.fiber e).rate, hb.fiber e⟩
  obtain ⟨g,b,hgb⟩ : ∃ g b, Fr.Bounds g b s.M t := by
    obtain ⟨n,h⟩ := (Fr.eventually_bounds 1 hs.step t).exists
    exact ⟨_,_,h⟩
  let a : Traj.Env p ι := ⟨s.Λ,g,b⟩
  have hr : N.reg (a.point P s.M t) := hm.reg hp ⟨a.lab,a.path s.M t⟩
  have L := PlayedAPI.laws ι hp₁
  have hok : OK w z a.dest t (a.point P s.M t) :=
    ⟨hp₁.good,hz,L.valid _,L.caps _ ht hgb⟩
  have h := (hb.setup _).laws hok hr
  exact ⟨_, h.regular, fun e =>
    (h.eval_compress e).trans ((PlayedAPI.laws ι (hp₂ e)).played_eq a hz ht hgb).symm⟩

end Local

variable {K : LabelKit} {R : RateAtlas K} [HaveSys] [LengthComplete B.R.G]
variable [Digit.API] [LightAPI] [PlayedAPI] [EvalAPI] [ThermalNaturalAPI]

theorem tracks (f : Festival B T R) [f.sky.Good]
    {E r} (hm : f.screen.Valid E r 1)
    (hr : ∀ (w : PosReal) A, r (R w A) = w * Physical.rate A)
    (hp : p ∈ E) : f.Tracks p where
  played w _ _ _ _ _ hz _ hs _ ht := played_tape (hm.slot w (hr w)) hp hz hs ht
  thermal w m ι _ t ht := by
    let N := f.sky.pull (R w)
    have hm' := hm.slot w (hr w)
    have hb : Bright N w := ⟨w.prop, hm'.rate_eq⟩
    change OnTape N (fun e => tensPi _ _)
    refine OnTape.parts _ fun i => ?_
    have hs := OnTape.sun (v := B.prime p) (N := N)
      ((m.box ι i).thermal N.gen t)
    obtain ⟨x,hx,rx⟩ := hs
    exact ⟨_,hx,fun e => (rx e).trans ((hb.fiber_transfer e).thermal _ ht).2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Festival
