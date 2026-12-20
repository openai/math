module
public import OAI.NumberTheory.RankCircuits.Crystal.Sidelane
public import OAI.NumberTheory.RankCircuits.Mac.Warm

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

open Arena Tunnel
variable [PlaceAPI] [Rails]
variable {s : Slot} {l : Low s}

open Crystal.Deck Hearth Dynamo Harp
variable [z.Ukulele] [z.Printer]
/-- Unary lag milestone (LD). -/
structure Pursuit : Prop where
  near {s : Slot} (l : Low s) {p : Permit} {x : z.Z.Pt} (h : z.Node p x)
      {a : Duet} (fresh : duetRow a 0 ∉ p.rows)
      {t c : ℝˢ} (hot : |t| ≤ clockCap) (cold : |c| ≤ clockCap)
      (lag : c = t + hlog (s.a / anchorFreq)) :
    let X := z.onto l (z.spark (.one (duetRow a 0) t) x)
    let Y := z.onto l (z.spark (.one (duetRow a 0) c) x)
    (X.d (z.fChase s a Y)).val ^ 2 ≤ U^1801

/-- Needed charge comparison for unary lag. -/
def Lap :=
  ∀ {s} (l : Low s) (a) {t c}, |t| ≤ clockCap →
    c = t + hlog (s.a / anchorFreq) →
    let f v := Tag.burn (.one (duetRow a 0) v) 1
    ∀ {p x}, z.Fired p (f c) x → ∀ {k} (sp : Harp.Sparse k),
      (z.poolHarp s).band sp.audible ((f t).score z.E) (z.fChase s a (z.onto l x)) ≤
        gS.res (z.harp.cost (f c) x).val

variable (l)

omit [PlaceAPI] [Rails] [z.Ukulele] [z.Printer] in
include l in
lemma fChase_lag :
    -U ≤ hlog (s.a / anchorFreq) ∧ hlog (s.a / anchorFreq) ≤ 0 := by
  have e : hexp U = expU 0 := by simp [expU]
  have p : 0 < s.a / anchorFreq := by trop
  have q : (hexp U)⁻¹ ≤ s.a / anchorFreq := by rw [e]; trop
  have r : s.a / anchorFreq ≤ 1 := by trop
  standardize with p q r
  exact ⟨(Real.le_log_iff_exp_le p).mpr (by rwa [Real.exp_neg]),Real.log_nonpos p.le r⟩

set_option linter.unusedSectionVars false
variable {z} [z.Airtime] {x : z.Z.Pt} {p : Permit} {f : Fuel}

private lemma spark_charge (h : z.Node p x) (ok : f.OK) :
    z.Charged (Permit.all p.retire) (.burn f 1) Weights.unary (fun _ => x) (z.spark f x) :=
  ⟨by simp [ok,burnOK_one],fun _ => h.mono (p.le_all le_rfl),by rw [Instrument.cost_burn_one]; rfl⟩

private lemma spark_track (h : z.Node p x) (ok : f.OK) :
    Tracks (z.harp.ignitionCost f x)
      (gS.res (z.harp.cost (.burn f 1) (z.spark f x)).val +
        (z.onto l (z.spark f x)).d (z.onto l x) ^ 2/2) := by
  have b := spark_charge h ok
  rw [Instrument.ignitionCost,← Instrument.cost_burn_one]
  exact Tracks.plus (by trop) b.charge_tracks
    ((((Node.exposed l b.output).d (Node.exposed l h)).sqr (by trop)).half (by trop))

theorem pursuit [z.Weld] (warm : z.harp.WarmLaunch z.seed) (lap : z.Lap) : z.Pursuit where
  near {s} l {p} {x} h {a} fresh {t c} hot cold lag := by
    have ok : (Fuel.one (duetRow a 0) t).OK := by simpa
    have ok' : (Fuel.one (duetRow a 0) c).OK := by simpa
    have w := fChase_lag l
    have le := Tracks.mono_cmp (by trop) (spark_track l h ok')
      ((spark_track l h ok).plus (by trop) (tracks_res (a:=U^1700) (by trop) (by trop)))
      (warm.unary h fresh cold hot (by cash) (by cash))
    have g := ((spark_charge h ok).report l).gap _
      (fun _ => lap l a hot lag (spark_charge h ok').fired)
    simp only [fid,Weights.E_const] at g
    have e (y) : (z.fChase s a y).d (z.onto l x) = y.d (z.onto l x) := by
      simpa only [h.fChase l fresh] using (z.fChase s a).d y (z.onto l x)
    rw [e] at g
    have d : (z.onto l (z.spark (.one (duetRow a 0) t) x)).d
        (z.fChase s a (z.onto l (z.spark (.one (duetRow a 0) c) x))) ^ 2 ≤
        2 * gS.res (U^1700) := by cash
    dsimp only
    rtrop only [d]

end OAI.NumberTheory.RankCircuits.Archive
