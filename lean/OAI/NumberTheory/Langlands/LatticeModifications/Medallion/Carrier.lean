module

public import OAI.NumberTheory.Langlands.LatticeModifications.Medallion.ABI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Metered
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Weld
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GalleryWash
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Rally
import OAI.NumberTheory.Langlands.LatticeModifications.Economy
import OAI.NumberTheory.Langlands.LatticeModifications.CostLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Dive
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.CatClimb
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! Masked costs are spread ranks; hence treaty ⇒ coin carrier. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Medallion

open Emission Supply PIT Cuisine DG Pair Pair.Illum Exchange.Borealis Tide Stereo
open scoped Ac Wage

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

private lemma cost_map {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
    {Z : Type} [GeneralizedBooleanAlgebra Z]
    {X : C} {Y : D}
    {g : AF C D} (hg : g.Scales 1)
    {f : Mor (g X) Y} (hf : f.IsIso)
    {K : Z → Sb X} {L : Z → Sb Y}
    (hK : ∀ ω, g.sub (K ω) = f.pull (L ω))
    {S : Sb X} {T : Sb Y}
    (h : g.sub S = f.pull T)
    (ω) : maskCost ω K S = maskCost ω L T := by
  have rank {A : Sb X} {B : Sb Y} (e : g.sub A = f.pull B) : rk A = rk B := by
    calc
      _ = (len D).sb (g.sub A) := (hg.sb_eq _).symm
      _ = (len D).sb (f.push (g.sub A)) := ((len D).sb_push_monic hf.monic _).symm
      _ = _ := by rw [e, hf.epic.push_pull]; rfl
  unfold maskCost
  refine congrArg _ (funext fun _ => Finset.sum_congr rfl fun z _ =>
    congrArg₂ (· - ·) (rank h) (rank ?_))
  rw [hg.exact.sub_inf, h, hK, Mor.pull_inf]

private lemma cost_carrier {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
    [LengthComplete D]
    {Z : Type} [GeneralizedBooleanAlgebra Z]
    {X : C} {Y : D}
    {g : AF C D} (hg : g.Scales 1)
    {f : Mor (g X) Y} (hf : f.IsIso)
    {K : Z → Sb X} {L : Z → Sb Y}
    (hK : ∀ ω, g.sub (K ω) = f.pull (L ω))
    {S S' : Sb X} {T T' : Sb Y}
    (h : g.sub S = f.pull T)
    (h' : g.sub S' = f.pull T')
    {B : D} {b : Z → Mor Y B} {ω : Z} {μ : Z → ℝ}
    (a : Assembly ω L μ b)
    {cr : Prop} {cap : ℝ → Prop}
    (e : cr → spread b T ≤ spread b T')
    (bound : ∀ δ, cap δ → rk (spread b T ⊔ spread b T') ≤ δ) :
    (cr → maskCost ω K (S ⊔ S') ≤ maskCost ω K S') ∧
    (∀ δ, cap δ → maskCost ω K (S ⊔ S') ≤ δ) := by
  have p : g.sub (S ⊔ S') = f.pull (T ⊔ T') := by
    rw [hg.exact.sub_sup, h, h', hf.epic.pull_sup]
  rw [cost_map hg hf hK p, cost_map hg hf hK h',
      a.cost, a.cost, spread_sup]
  exact ⟨fun h => by rw [sup_eq_right.mpr (e h)], bound⟩

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
  {U : UFrame I} {m : f.records I} {e : Spool f U} {c : Seal.Mode}
  {F G : Face} {t : Twin}
  {Z : Type}

section Change

variable {l w : Qty → Prop} {pose : Qty → ℚ → Prop} {a : ℚ} {τ : XP.Narrow (f.years I)}
  {x : Bare e F m c w} {u : Paid e F m c τ a pose} {i : x.Eye} {k : u.Eye}

private lemma slide (s : Slip x u i k) :
    Photo.Slide (u.lens.shot k) (x.lens.shot i) := ⟨s.box, s.width⟩

private lemma incl (s : Slip x u i k) : (slide s).entry = s.incl := by
  suffices h : ∀ p q : Photo f U m, ∀ a : Photo.Slide p q, ∀ e : p.full = q.full,
      a.entry = Eq.rec (motive := fun z _ => Mor p.wire z) p.ι e from
    h _ _ _ s.full
  rintro ⟨p, _⟩ ⟨q, _⟩ a
  have := a.slate
  change p = q at this
  subst q
  intro
  rfl

variable (r : Recipe U (f.lamp m) Z) (fee : Qty → Z → ℝ) (pay : Qty → ℚ → Z → ℝ)

lemma pullX (y : Bare e G m c l) (j : y.Eye) (s : Slip x u i k) (ω) :
    (y.hall.wire j ◁ₐ s.incl).pull ((bothBare r fee y x).ker j i ω)
      = (payX r pay y u).ker j k ω := by
  rw [← incl]
  exact ((slide s).openRight r (y.lens.shot j) ω).symm

lemma pullY (s : Slip x u i k) (y : Bare e G m c l) (j : y.Eye) (ω) :
    (s.incl ▷ₐ y.hall.wire j).pull ((bothBare r fee x y).ker i j ω)
      = (payY r pay u y).ker k j ω := by
  rw [← incl]
  exact ((slide s).openLeft r (y.lens.shot j) ω).symm

end Change

variable [GeneralizedBooleanAlgebra Z]
  {σ : Strait t} {p : (f.years I).Buttons} {s : ℕ → ℕ}
  {a : ℚ} {r : Recipe U (f.lamp m) Z} {fee : Qty → Z → ℝ}
  {kY kX : XP.Narrow (f.years I)}
  {feeY feeX : Qty → ℚ → Z → ℝ} {cross : Qty → ℚ → ℚ → Z → Prop}
  {z : Primetime.Zoom t Z} {k : Bool → XP.Narrow (f.years I)} {v : ℝ}

section

omit [Db.Law]
variable (h : Treats σ a r kY kX feeY feeX cross z k v)
include h

private lemma Treats.spread_le [U.CI] {q b d ω}
    (xb : Aim σ.Wide σ.right a q b) (yd : Aim σ.Wide σ.left a q d)
    (cr : cross q b d ω) {box y n w}
    (sw : Swell ((f.years I).machine m) (m.station U t.face) q box y n w) :
    spread (r.total ω q box).β ((wage r σ σ.right a kX).cut q b box) ≤
      spread (r.total ω q box).β ((wage r σ σ.left a kY).cut q d box) := by
  have e := h.treaty.carrier true q b d ω
    (by rw [h.lease]; exact xb) (by rw [h.lease]; exact yd)
    (h.crosses q b d ω xb yd cr) sw
  rw [Lease.portion_eq, Lease.portion_eq, Wage.share_eq, Wage.share_eq] at e
  rw [← h.salaryX, ← h.salaryY]
  exact e

end

lemma comparisons [Metered] (M : Minted p s σ a r fee)
    (C : Coined p s σ a r kY kX feeY feeX cross)
    {x : bare e m c σ.right} {u : paid e m c σ.right kX a}
    {y : bare e m c σ.left} {v : paid e m c σ.left kY a}
    {i k j l} (sx : Slip x u i k) (sy : Slip y v j l) (ω) :
    let cost := maskCost ω ((bothBare r fee y x).ker j i)
    let spanY := (sy.incl ▷ₐ x.hall.wire i).range
    let bill := cost ((y.hall.wire j ◁ₐ sx.incl).range ⊔ spanY)
    (cross (j.w + i.w) (u.rate k) (v.rate l) ω → bill ≤ cost spanY) ∧
    (∀ δ, Cap σ a r kY kX (j.w + i.w) (u.rate k) (v.rate l) ω δ → bill ≤ δ) := by
  have : U.CI := C.left.choose_spec.ci
  have loft : Loft U (f.lamp m) := U.ranked_climb (fun i => ((f.lamp m) i).H.C)
  have av := strait_avenue M.sound
  have wi : σ.right.Wide i.w := i.ok.sel
  have wj : σ.left.Wide j.w := j.ok.sel
  have wide := av.sum wj wi
  have ya : Aim σ.Wide σ.left a (j.w+i.w) (v.rate l) :=
    av.aim_sum (by rw [← sy.width]; exact l.ok.sel) wi
  have xa : Aim σ.Wide σ.right a (j.w+i.w) (u.rate k) := by
    rw [add_comm]
    exact av.symm.aim_sum (by rw [← sx.width]; exact k.ok.sel) wj

  have sp := Focus.splits M.ready y.focus x.focus j i wj.1 wi.1
  obtain ⟨_, wy⟩ := y.focus.clicks M.ready.l j wj.1
  obtain ⟨_, wx⟩ := x.focus.clicks M.ready.r i wi.1
  have sw := joint_click M.ready wy wx
  have accum := M.good.assembles loft wide sw ω

  have wells := Soak.bare y.finder x.finder M.ready (soaks e.toEcho M.inert M.good)
    j i wj.1 wi.1 wide
  have eY := weld_left M.ready M.inert e.toEcho r σ.Wide σ C.left x.finder l i (slide sy)
  have eX := weld_right M.ready M.inert e.toEcho r σ.Wide σ C.right y.finder j k (slide sx)

  obtain ⟨_, _, _, h⟩ := C.treats
  rw [← incl, ← incl]
  refine cost_carrier (f.see_scales U) sp.fuse wells eX eY accum
    (fun cr => h.spread_le xa ya cr sw) ?_
  intro δ cap
  have bd := cap xa ya sw
  rw [one_mul, Wage.share_eq, Wage.share_eq] at bd
  exact bd

section Selections

variable {p : Bay F} {w v : Qty} {τ : XP.Narrow (f.years I)}

omit [Serre.Available] [Db.Law] in
private lemma wide_more (hw : p.Wide w) (hv : F.White v) : p.Wide (w + v) :=
  ⟨white_more hw.1 hv.supports hv.nonneg, hw.2.trans_le
    (Rat.cast_le.mpr (le_add_of_nonneg_right (hv.nonneg p.hub)))⟩

lemma exists_bare (day : Daytime f U F m c s) (hw : p.Wide w) (e : Spool f U) :
    Nonempty (bare e m c p) := by
  obtain ⟨a⟩ := day.find
  obtain ⟨mount⟩ := (day.movie a).mount e
  refine ⟨⟨a, mount, ?_⟩⟩
  constructor
  · exact ⟨w, 0, hw.1, hw⟩
  · exact fun h => wide_more h.sel

lemma exists_paid (night : Nighttime f U F m c τ a s) (hp : p.Sound) (ha : 0 < a)
    (hw : p.Wide w) (e : Spool f U) : Nonempty (paid e m c p τ a) := by
  obtain ⟨f⟩ := night.find
  obtain ⟨l⟩ := (night.movie f).lens
  obtain ⟨mount⟩ := (night.movie f).mount e
  refine ⟨⟨f, l, mount, ?_⟩⟩
  constructor
  · have h := Aim.free (wide := p.Wide) hw hp ha hw.1.nonneg hw.2
    exact ⟨w, 0, h.live hp ha, h⟩
  · intro w v b d h g
    have x : Aim p.Wide p a w b := h.sel
    have y : XP.Live F a v d := g
    exact x.advance (wide_more x.wide y.white) y.nonneg y.le

end Selections

end OAI.NumberTheory.Langlands.LatticeModifications.Medallion
