module
public import OAI.NumberTheory.ShaAV.MX.Assembly.API
public import OAI.NumberTheory.ShaAV.MX.Eval.Kit
import OAI.NumberTheory.ShaAV.MX.Loc.Config
import OAI.NumberTheory.ShaAV.MX.Loc.Margins
import OAI.NumberTheory.ShaAV.Analytic.Basic


noncomputable section
namespace SAV.MX

open Filter OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets OAI.NumberTheory.RankCircuits EC Raw Real Classical

variable [NNData] [NNTheory] [ArchTorusKit] [PathKit] [EvalKit]

namespace Loc

variable {X : AV} [X.Standard] [X.Algebraic] [NeZero X.g] {A : DynData X}
  (hr : Room A) (hs : (evalSlack X).bound ≤ A.u.L)
  {l : ℕ} (W : Draw A l) (j : ℕ)

local notation "G" => config hr
local notation "B" => A.u.Grid (2^l)
local notation "J" => (W.m + W.n j)

def factor {σ : Type} (p : X.Arc σ) : MvPowerSeries σ ℂ :=
  (p.form (4^l) (frame X A.b l))⁻¹ ^ J

include hs

/-- Torsion-test sample at offset `t`. -/
def torSample (t : A.u.Γ) (v : Arch A.K) :
    (G v).Sample B (Fin X.g) where
  point g := GridV.inc W.dvd g + A.iso t
  arc g := packetPoint X l (A.point l g + (A.tor t : X))
  factor g := factor W j (packetPoint X l (A.point l g + (A.tor t : X)))
  fits g := by
    have hpt : (G v).pt (GridV.inc W.dvd g + A.iso t) = A.point l g + (A.tor t : X) := by
      change (A.torus 1).symm _ = _
      apply (A.torus 1).injective
      rw [AddEquiv.apply_symm_apply, map_add, A.torus_point, A.torus_tor]
      rfl
    refine ⟨(packetPoint_base ..).trans hpt.symm, ?_⟩
    intro i hi c
    rw [hpt] at hi
    exact (packetPoint_gauss X l _ _ hi c).restrict (fun _ =>
      tiny_le W.dvd ((evalSlack X).one_le _) (((evalSlack X).le_bound _).trans hs))

local notation "slot" => slotRows X.wt (A.N l j) B

lemma read_tor (t : A.u.Γ) (v : Arch A.K) (x y : A.Slot l j) :
    (torSample hr hs W j t v).read slot (4^l * J) 1 (W.col j y) x =
      (W.pack j).center ((A.dom l).tor t) x y := by
  rw [ArrayData.Sample.read, mul_one]
  rfl

/-- Moving sample, for an axis probe or a still path. -/
def pathSample (p : A.Path) (hp : p.val = 0 ∨ ∃ i, p.val = X.param.axis i) (v : Arch A.K) :
    (G v).Sample B (Unit ⊕ Fin X.g) where
  point := GridV.inc W.dvd
  arc g := pathPoint X l (X.lift (A.point l g + 0) + p.val)
  factor g := factor W j (pathPoint X l (X.lift (A.point l g + 0) + p.val))
  fits g := by
    rw [add_zero]
    refine ⟨?_, fun i hi c => ?_⟩
    · rw [pathPoint_base, PV.Inf.base_add, PV.lift_base, p.property.1, add_zero]
      rfl
    exact (pathPoint_gauss X l (A.point l g) _ hp hi c).restrict (fun _ =>
      tiny_le W.dvd ((evalSlack X).one_le _) (((evalSlack X).le_bound _).trans hs))

def mon {g k : ℕ} (i : Fin k) : MvPowerSeries (Unit ⊕ Fin g) ℂ :=
  MvPowerSeries.X (.inl ()) ^ i.rev.val

lemma read_path (p : A.Path) (hp : p.val = 0 ∨ ∃ i, p.val = X.param.axis i) (v : Arch A.K)
    (k : ℕ) (x y : A.Slot l j × Fin k) :
    (pathSample hr hs W j p hp v).read (probeRows X.wt (A.N l j) k B) (4^l * J)
        (mon y.2) (W.col j y.1) x = (W.pack j).forward 0 p k x y := by
  rw [Pack.forward, Jet.press_coeff]
  exact coeff_probe_shift
    (frameEval X A.b l J ((pathSample hr hs W j p hp v).arc x.1.1) (W.col j y.1))
    x.2 y.2 x.1.2.val

omit hs [EvalKit] [X.Standard] [NeZero X.g] in
lemma forward_id (hid : (W.pack j).center 0 = 1) (k : ℕ) :
    (W.pack j).forward 0 A.still k = 1 := by
  have h : (W.pack j).eval 0 A.still = 1 := by
    ext x y : 2
    have he : (W.pack j).eval 0 A.still x y = PowerSeries.C ((W.pack j).center 0 x y) :=
      pathEval_zero (σ := Unit) X A.b l J (A.N l j) (A.point l) 0 (W.col j) x y
    rw [he,hid, Matrix.one_apply, Matrix.one_apply, apply_ite PowerSeries.C, map_one, map_zero]
  rw [Pack.forward, h, map_one]

include hr

lemma testLoc (he : (X.e : ℝ) ≤ A.u.L) :
    ∀ᶠ j in atTop, TestLoc j (W.pack j) (1 / 2) := by
  filter_upwards [stationary A l he, moving A l he, W.good, W.identity]
    with j htor hpath hg hid
  rw [← hg.degree] at htor hpath
  constructor
  · intro hl t
    refine localized hr (htor hl) (fun _ => 0) (fun _ _ _ => le_rfl) _ _
      (W.col j) (W.col_mem j) (fun _ => 1) (fun _ => 0)
      (torSample hr hs W j 0) (torSample hr hs W j t)
      ?_ (read_tor hr hs W j t) ?_ (fun _ _ => rfl)
    · intro v x y
      rw [read_tor, Domain.tor_zero, hid]
      exact Matrix.one_apply
    · intro v g
      change (GridV.inc W.dvd g + A.iso 0).val = _
      rw [map_zero, add_zero]
      rfl
  · intro hl i k hk
    have hi : (A.axis i).val = X.param.axis (i.cast A.dim) := rfl
    refine localized hr (hpath hl k hk) (fun x => x.2.val) (fun _ _ => probeRows_rev) _ _
      (fun x => W.col j x.1) (fun x => W.col_mem j x.1) mon Prod.snd
      (pathSample hr hs W j A.still (.inl rfl))
      (pathSample hr hs W j (A.axis i) (.inr ⟨_,hi⟩))
      ?_ (fun v => read_path hr hs W j _ _ v k) (fun _ _ => rfl)
      (fun _ g => (add_zero g.val).symm)
    intro v x y
    rw [read_path, forward_id W j hid]
    exact Matrix.one_apply

end Loc

public theorem localizationKit : LocalizationKit where
  loc X _ _ _ := by
    filter_upwards [Loc.room X, eventually_ge_L X (evalSlack X).bound, eventually_ge_L X X.e]
      with A hr hs he l W _
    exact Loc.testLoc hr hs W he

end SAV.MX
