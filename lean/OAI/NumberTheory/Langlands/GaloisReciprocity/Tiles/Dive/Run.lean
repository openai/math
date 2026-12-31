module

import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Plank
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.SummitCore
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Supply
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.WorldBuilder
import OAI.ArithmeticGeometry.Langlands.Pack.Clean

/-!
# Excluding sweep obstructions
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands
open ArithmeticGeometry.Langlands.Pack Logic.Langlands.Pulse Real

variable {M : Mission}

private lemma pick (x : ℝ) : ∃ N : ℕ, 2 ≤ N ∧ x < N := by
  obtain ⟨N,h⟩ := exists_nat_gt x
  exact ⟨N+2,by omega,by push_cast; linarith⟩

public theorem noShallow (law : Band.Theorem) (sup : M.Supply) [Sweep.API]
    (build : ProbeDecks M) :
    NoShallow realBase (M.value M.d) := by
  intro r hr
  obtain ⟨N,hN,over⟩ := pick (4*purse M r)
  let : NeZero N := ⟨by omega⟩
  refine ⟨N,hN,?_⟩
  intro I U t a₀ h₀ g₀
  obtain ⟨A,v,e⟩ := h₀.toTested.clean
  have h := h₀.of_eventuallyEq e
  have g := g₀.of_eventuallyEq e
  let : Scope := ⟨I,U⟩
  let a : ∀ [Tick], Pad ℝ := A Tick.val
  let T : ∀ [Tick], ℝ := t Tick.val
  let : ∀ [Tick], NeZero a.radix := ⟨(v _).radix.ne_zero⟩
  obtain ⟨clock,b,m,gap,w,weak⟩ := Sweep.API.obstruction
    (T := T) (a := a) h.toTested g (extra := glim a.depth) h.depth
  have va : ∀ [Tick], a.Valid := v _
  let P : ∀ [Tick], ℝ := a.depth + 1
  have hp : 1 ≤ glim P := by
    pulse; exact le_add_of_nonneg_left (depth_pos va).le
  obtain ⟨L,world,mesh⟩ := sup.build_mesh law hp
  have paid : Asphalt L P := by
    have : glim P = glim a.depth + 1 := by pulse; rfl
    exact ⟨world,mesh,zero_le_one.trans hp,this.symm ▸ (w id).1.add moderate_one⟩
  let n : ∀ [Tick], ℕ := ⌈exp a.depth⌉₊
  let : ∀ [Tick], NeZero n := ⟨(Nat.ceil_pos.mpr (exp_pos _)).ne'⟩
  have site : Lodge T a L P n := by
    refine ⟨⟨h.toTested,world,by pulse; exact le_add_of_nonneg_right zero_le_one,?_⟩,gap,m⟩
    pulse
    rw [← exp_le_exp, ←exp_le_exp (x := log _), exp_log (by exact_mod_cast NeZero.pos n)]
    refine ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_⟩
    rw [exp_add]
    nlinarith [add_one_le_exp 1, one_le_exp (depth_pos va).le]
  obtain ⟨d,en,f⟩ := build site paid hr h.dims
  exact over.not_ge (f (weak d en))

private lemma withdraw [Scope] [Clock]
    {T : ∀ [Tick], ℝ} {a : ∀ [Tick], Pad ℝ} [∀ [Tick], NeZero a.radix]
    {L : ∀ [Tick], Stage M} {n : ∀ [Tick], ℕ} [∀ [Tick], NeZero n] {cash : ℝ}
    (gap : PowerGap fuel (glim T).exp)
    {N : ℕ} [NeZero N] {b : ∀ [Tick], Fin N → Band}
    {d : ∀ [Tick], Sweep.Deck L.toMill a} {p : ∀ [Tick], Port (Base a M.r n) d.A}
    (dim : Sweep.Dim T b d)
    (start : ∀ {c : ∀ [Tick], Band}, Docked (2*T) c →
      Often (d.x c 0 = L.veil .low c (temp a) p a.shift))
    (fund : Deposit L T (temp a) p a.shift 1 cash) (hc : 0 < cash) :
    N ≤ 32*cash := by
  obtain ⟨place,ready,z,steam,small⟩ := dim
  have low : uf.std (1^2 / (8*cash)) ≤ dot z z := by
    refine fund (gap.moderate.trans credit.moderate) ready steam (by pulse; rfl) ?_ ?_ ?_
    · have : glim (log 1) = 0 := by pulse; exact log_one
      change glim (log 1) ≼ₙ _
      rw [this]; exact zero_leO
    · intro i
      have h := ((place i.1.1).row (i.1.2,i.2)).time
      refine (leO_of_abs_le ?_).trans ((limited_std 2).mul_leO (show glim T ≼ₙ glim T by rfl))
      pulse [h] with e; exact e.trans (le_abs_self _)
    · intro i
      have h := start ((place i.1.1.1).row (i.1.1.2,i.1.2))
      convert (show Infinitesimal (0:HR) from infinitesimal_zero) using 1
      pulse [h] with e; exact dist_eq_zero.mpr e
  have t : Often ((N:ℝ) ≤ 32*cash) := by
    pulse [low.trans small] with e
    have : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
    field_simp at e; linarith
  exact t.exists_tick.choose_spec

public theorem noDeep (law : Band.Theorem) (sup : M.Supply) [Sweep.API] [DeepFarAPI]
    (build : DiveDecks M) :
    NoDeep True realBase (M.value M.d) := by
  intro r hr
  obtain ⟨N,hN,over⟩ := pick (32*bank M r)
  let : NeZero N := ⟨by omega⟩
  refine ⟨N,hN,?_⟩
  intro I U t a₀ h₀ f₀ g₀
  obtain ⟨A,v,e⟩ := h₀.toTested.clean
  let : Scope := ⟨I,U⟩
  let a : ∀ [Tick], Pad ℝ := A Tick.val
  let T : ∀ [Tick], ℝ := t Tick.val
  let : ∀ [Tick], NeZero a.radix := ⟨(v _).radix.ne_zero⟩
  have c : Chart T a := ⟨h₀.of_eventuallyEq e⟩
  obtain ⟨K,hk,L,w,h⟩ := sup.build_deep law c.tall
  obtain ⟨n,ne,g,fund⟩ := c.fund w hr ⟨K,h⟩ (f₀.of_eventuallyEq e)
  obtain ⟨clock,b,m,gap,_,weak⟩ := Sweep.API.obstruction c.deep.toTested
    (g₀.of_eventuallyEq e) c.deep.layer_count
  have prec : Often (a.depth ≤ exp (3*rise a)) := by
    pulse [c.upper.lt (by pulse; positivity), c.tall.pos] with x y
    exact x.le.trans (exp_le_exp.mpr (by linarith))
  have site : Lodge T a L _ n := ⟨⟨c.deep.toTested,w,prec,g⟩,gap,m⟩
  obtain ⟨d,p,en,start⟩ := build site c hk h
  exact over.not_ge (withdraw gap (weak d en) start (fund p) (bank_pos M hr))

public theorem sweeps (law : Band.Theorem) (sup : M.Supply) [Sweep.API] [DeepFarAPI]
    (probe : ProbeDecks M) (dive : DiveDecks M) : Sweeps M :=
  ⟨noShallow law sup probe, noDeep law sup dive⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
