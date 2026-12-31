module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.RigHeats
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Mild
public import OAI.NumberTheory.Langlands.EN.Direction
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles

/-!
# Composing two successive reheats
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open EN Lab Real

variable {K : LabelKit} {S L : Lab K} {G : Geo K}
variable {m : Micro} {B r : ℝ}


/-- Firings, pad then work. -/
def blaze (m : Micro) (B : ℝ) : Firepower := ⟨B^10000, m.M^(0.05 : ℝ)⟩

namespace Panel

structure Sized (p : Panel S L) (G : Geo K) (m : Micro) (B r : ℝ) : Prop where
  fast : BrashM m
  cash : Brash m B
  pos : 0 < r
  wide : rate G p.pad ≤ r*m.M^(0.02 : ℝ)
  small : rate G L ≤ r*B

def wax (r : ℝ) (m : Micro) : ℝ := √r/m.M^(0.3 : ℝ)
def wick (r B : ℝ) : ℝ := √r/B^50000

/-- Isolated reheat lines. -/
structure Spark (p : Panel S L) (m : Micro) (B r c : ℝ)
    (x : Echo G S) (y : Echo G L) (i : Tits (State G (L.prod p.rest)))
    (z : Tits (State G p.rest)) : Prop extends p.Sized G m B r where
  center : p.center = B^10000 * c
  pad : Reheat 0 (readDir G (.snd ..)) (x.push p.screen).dir (tensDir i 0) 0 (wax r m)
  work : Reheat 0 (readDir G (.fst ..)) i (tensDir y.dir z) (r*c) (wick r B)

variable {p : Panel S L}

lemma Sized.range (h : p.Sized G m B r) : p.Range (blaze m B) G m r := by
  intro u hu
  rw [base, play, dist_comm, dist_tens_zero_sq, dist_tens_zero_sq,
    dist_self, zero_pow (by decide), add_zero, ← anchor, dist_anchor_zero_sq,
    dist_anchor_zero_sq]
  simp only [blaze]
  growth [h.wide,h.small,h.pos,h.fast,h.cash.lo,h.cash.hi h.fast,
    rate_nonneg G p.pad,rate_nonneg G L,hu]
namespace Spark

variable {c : ℝ} {x : Echo G S} {y : Echo G L} {i : Tits (State G (L.prod p.rest))}
    {z : Tits (State G p.rest)} (h : p.Spark m B r c x y i z)
include h

private lemma at_unit {u : ℝ} (hu : 0 < u) :
    let f := blaze m B
    let b := p.base f G u
    let D := reach B u
    let ξ := (x.push p.screen).dir
    |beta ξ 0 b - r*p.center*u| ≤ r*(u/B^5) ∧
    dist (ξ.ray b D) (p.play f u (y.point D) (z.ray 0 D)) ^ 2 ≤ r * (D/B^1002)^2 := by
  intro f b D ξ
  let s := f.pad*u
  let t := f.work*u
  have fs : f.pad = m.M^(0.05 : ℝ) := rfl
  have ft : f.work = B^10000 := rfl
  have := h.cash.pos
  have hs : 0 < s := mul_pos (fs ▸ by positivity) hu
  have ht : 0 < t := mul_pos (ft ▸ by positivity) hu
  let a := (readDir G (.snd (L.prod p.rest) p.pad)).ray 0 s
  let l := (readDir G (.fst L p.rest)).ray 0 t
  have ea : a = 0 ⊗ₑ anchor G p.pad s := by unfold a; rw [readDir_ray _ _ hs.le, readLine_snd]
  have el : l = anchor G L t ⊗ₑ 0 := by unfold l; rw [readDir_ray _ _ ht.le, readLine_fst]
  have eb : b = l ⊗ₑ anchor G p.pad s := by rw [el]; rfl

  have dist_ab : dist a b ^ 2 ≤ t^2 * (r*B) := by
    rw [ea,eb,dist_tens_tens_right,el,dist_comm,dist_tens_zero_sq,dist_anchor_zero_sq]
    simp only [dist_self,zero_pow (by decide : 2 ≠ 0),add_zero]
    exact mul_le_mul_of_nonneg_left h.small (sq_nonneg _)
  let ζ : Tits (State G p.out) := tensDir i 0
  have step : TracksRay a ξ ζ s (3*wax r m) := h.pad.tracks hs
  constructor
  · have eq : beta ζ a b = beta i 0 l := by
      rw [beta, ← ζ.busemann_sub 0, ea, eb]
      unfold ζ
      rw [busemann_tensDir,busemann_tensDir,Tits.busemann_self,beta]
      ring
    rw [← beta_add ξ 0 a,h.center,
      show r*(B^10000*c)*u = s*0 + t*(r*c) by unfold t; rw [ft]; ring]
    have e := step.cost hs b
    rw [eq] at e
    rw [add_sub_add_comm]
    refine (abs_add_le ..).trans ?_
    refine (add_le_add (Mild.symm h.pad.reads hs.le)
      ((abs_sub_le _ (beta i 0 l) _).trans (add_le_add e (Mild.symm h.work.reads ht.le)))).trans ?_
    growth unfold [wax,wick]
      [show s = _ from congrArg (·*u) fs,show t = _ from congrArg (·*u) ft,
       dist_ab,dist_nonneg (x:=a) (y:=b),hu,h.pos,h.cash.lo,h.cash.hi h.fast,h.fast]
  · have hD : 0 < D := by unfold D reach; positivity
    have htD : D ≤ t := by unfold D t; growth unfold [reach] [h.cash.lo,hu,ft]
    have hts : t ≤ s := by unfold t s; growth [fs,ft,hu,h.cash.lo,h.fast,h.cash.hi h.fast]
    have e₁ := (step.move hs b).short hD (htD.trans hts)
    have e₂ : TracksRay l i (tensDir y.dir z) D (3*wick r B) :=
      (h.work.tracks ht).short hD htD
    rw [TracksRay,div_le_iff₀ hD] at e₁ e₂
    have e₂' : dist (ζ.ray b D) (p.play f u (y.point D) (z.ray 0 D)) ≤ 3*wick r B*D := by
      refine le_trans ?_ e₂
      apply le_of_eq
      unfold ζ
      rw [eb,tensDir_ray,Tits.zero_ray,play,dist_tens_tens_right,el,
        tensDir_ray,anchor,ray_warm,y.dir_ray hD.le]
    refine (pow_le_pow_left₀ dist_nonneg
      ((dist_triangle ..).trans (add_le_add e₁ e₂')) _).trans ?_
    growth unfold [wax,wick]
      [show s = _ from congrArg (·*u) fs,show t = _ from congrArg (·*u) ft,
       hD,dist_ab,dist_nonneg (x:=a) (y:=b),hu,h.pos,h.cash.lo,h.cash.hi h.fast,h.fast]

lemma runs : p.Runs (blaze m B) B r x y where
  center hu := (h.at_unit hu).1
  warms hu := by
    let w : Echo G p.rest := ⟨z.ray 0, dist z 0 ^ 2, z.ray_zero _, by
      intro _ _ hs ht
      rw [z.dist_ray _ hs ht,mul_pow,sq_abs]⟩
    exact ⟨w, (h.at_unit hu).2⟩

lemma lon : |EN.lon (y.point 1) - r*c| ≤ r/B^5000 := by
  let J := Piece.fst L p.rest
  let a := i.ray 0 1
  let b := warm (y.point 1) 1 ⊗ₑ z.ray 0 1
  have e : dist (heat J a 1) b ≤ wick r B := by
    have e := h.work.at_time zero_lt_one
    rw [readDir_ray _ _ zero_le_one,readLine_fst,tensDir_ray,anchor,ray_warm,
      y.dir_ray zero_le_one,mul_one] at e
    exact e
  have e' := abs_entropy_sub J (heat J a 1) (warm (y.point 1) 1 ⊗ₑ z.ray 0 1)
  rw [entropy_heat _ _ zero_le_one,entropy_fst,lon_warm] at e'
  refine (abs_sub_le _ (-entropy J a) _).trans ?_
  have e'' := h.work.reads zero_le_one
  rw [one_mul,one_mul] at e''
  rw [show EN.lon (y.point 1) - -entropy J a =
    entropy J a - 1 * rate G L - -(EN.lon (y.point 1) + 1 * rate G L) by ring]
  refine (add_le_add (e'.trans <| mul_le_mul_of_nonneg_right e (sqrt_nonneg _)) e'').trans ?_
  growth unfold [wick] [rate_nonneg G L,h.small,h.pos,h.cash.lo]

end Spark

variable {K' : LabelKit} (F : KitFun K K') (p : Panel S L)


def comb : Gate (((F L).prod (F p.rest)).prod (F p.pad)) (F p.out) :=
  ((F.mul L p.rest).prod (.refl _)).trans (F.mul _ _)

/-- The panel with component labels individually repeated. -/
abbrev map : Panel (F S) (F L) where
  pad := F p.pad
  rest := F p.rest
  screen := (F.gate p.screen).trans (p.comb F).symm
  center := p.center

variable {F p} {H : Geo K'} {f : Firepower}

private lemma combine (u : ℝ) (y : State (H.pull F) L) (z : State (H.pull F) p.rest) :
    push (p.comb F) ((p.map F).play (G:=H) f u y z) = repeated (p.play f u y z) := by
  erw [comb, push_trans, play,push_prod,push_refl]
  rfl

lemma Range.map (h : p.Range f (H.pull F) m r) : (p.map F).Range f H m r := by
  intro u hu
  erw [← dist_push (p.comb F),push_zero,base,combine]
  exact h u hu


lemma Runs.map [GenericKit.{0}] [VelocityKit.{0}] {x : Echo (H.pull F) S} {y : Echo (H.pull F) L}
    (h : p.Runs f B r x y) (hB : 0 < B) :
    (p.map F).Runs (G:=H) f B r x y := by
  let X : Echo H (F S) := x
  let out : Echo H (F p.out) := x.push p.screen
  have eq : ((X.push (p.map F).screen).push (p.comb F)) = out := by
    apply echo_ext
    intro t
    change push _ (push ((F.gate _).trans _) _) = _
    rw [push_trans,push_push_symm]
    rfl
  constructor
  · intro u hu
    erw [← beta_beam_push _ (p.comb F),eq,push_zero,base,combine]
    exact h.center hu
  · intro u hu
    obtain ⟨z,hz⟩ := h.warms hu
    refine ⟨z,?_⟩
    dsimp only
    have hd : 0 ≤ reach B u := by unfold reach; positivity
    erw [← dist_push (p.comb F),← ray_beam_push _ _ _ hd,eq,base,combine,combine]
    exact hz

end Panel
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
