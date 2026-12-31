module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.RegisterLeaf
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Soundings
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Stable.Invariance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dest

/-! Individual marked-point formula, by counting destinations. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

open Topology.Langlands
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {Y : Special O}
  [S.OrbitLaw] [R.Valid]

private theorem vol (x : RootPt Y (baseAlg R.k)) :
    IsCO x.stabilizer ∧ 0 < R.Haar.real x.stabilizer := by
  obtain ⟨_, ho, h1, hk⟩ := Shape.OrbitLaw.deep x.badge O.level
  have e : IsOpen (x.stabilizer : Set R.JAll) := by
    refine x.stabilizer.isOpen_of_mem_nhds (Filter.mem_of_superset (ho.mem_nhds h1) fun j hj => ?_)
    obtain ⟨_, h, hj', hl⟩ := hk j hj
    refine ⟨_, h, RootPt.ext hj' ?_⟩
    exact ((Y.act.act_congr hl rfl).trans (Y.act.act_one x.pt)).symm
  have c := (Shape.OrbitLaw.stabilizer x.badge).1.of_isClosed_subset
    (x.stabilizer.isClosed_of_isOpen e) x.stabilizer_le
  exact ⟨⟨c, e⟩, ENNReal.toReal_pos (e.measure_pos _ ⟨_, x.stabilizer.one_mem⟩).ne'
    c.measure_lt_top.ne⟩

variable [S.CrossingLaw]

private abbrev At (x : RootPt Y (baseAlg R.k)) :=
  Rf Y.base (x.badge.low O.level)

private lemma counted [NeZero O.level]
    (cy : Charted Y.space) (d : DimLE Y.space (S.overhead O.level))
    (i : IrreducibleSpace Y.space.Pt)
    (x : RootPt Y (baseAlg R.k)) [Fintype (At x)]
    {g : At x → ℝ} {v : ℝ}
    (h : ∀ y : At x, ∀ j ∈ x.dest (x.poles (m := 𝟙 _) y), g y = v) :
    (∑ y, g y) / R.Haar.real x.badge.stabilizer = v / R.Haar.real x.stabilizer := by
  have : Nonempty (At x) := ⟨x.pt, x.low.symm⟩
  have k := Cup.Cart.refl Y.gd
  have e : (𝟙 Y.space : Y.space ⟶ Y.space).app x.pt = x.pt := rfl
  have on (y : At x) := RootPt.poles_dest (x := x) e k cy d i y
  have hv : R.Haar.real x.badge.stabilizer = Fintype.card (At x) * R.Haar.real x.stabilizer :=
    RootPt.dest_volume (t := fun y : At x => x.poles (m := 𝟙 _) y)
      (fun _ _ eq => Subtype.ext (congrArg RootPt.pt eq)) (fun _ => rfl)
      on (RootPt.dest_poles e k) (vol x).1.2
  rw [hv, show g = fun _ => v from funext fun y => (on y).elim (h y)]
  simp [mul_div_mul_left _ _ (show (Fintype.card (At x) : ℝ) ≠ 0 from by positivity)]

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

-- Same count as in RootProof's meter; directly on Y here.
omit [S.OrbitLaw] [R.Valid] [S.CrossingLaw] in
private lemma sum_events [NeZero O.level] (x : RootPt Y (baseAlg R.k)) [Fintype (At x)]
    {D : Setting R} (r : Reading D O) (z : ECy Y.space (S.overhead O.level))
    (fin : RatFin Y.map) :
    r.wingSample x.badge Y.map z =
      ∑ y : At x, (S.wingNumber Y.base z y : ℝ) • LocallyConstant.charFn ℝ
        ((x.poles (m := 𝟙 _) y).event_clopen r) := by
  ext d
  let T := Rf Y.map (r.lands x.badge d)
  have : Finite T := fin _
  let := Fintype.ofFinite T
  let i (a : T) : At x := ⟨a, by rw [Special.base, comp_app, a.prop]; exact r.base _ _⟩
  change (↑(∑ᶠ a : T, S.wingNumber Y.base z a) : ℝ) = LocallyConstant.evalₗ ℝ d (∑ _ : At x, _)
  rw [finsum_eq_sum_of_fintype, Rat.cast_sum, map_sum]
  refine Fintype.sum_of_injective i
    (fun _ _ e => Subtype.ext (congrArg (·.val) e)) _ _ ?_ ?_
  · intro y hy
    rw [map_smul, LocallyConstant.evalₗ_apply,
      LocallyConstant.coe_charFn, Set.indicator_of_notMem, smul_zero]
    exact fun e => hy ⟨⟨y, e.symm⟩, rfl⟩
  · intro a
    rw [map_smul, LocallyConstant.evalₗ_apply,
      LocallyConstant.coe_charFn, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    exact a.prop.symm

public theorem registered (s : Soundings S) (st : Stable S) : Registered S where
  vol := vol
  raw {l} _ {X H f} stage d i _ _ x z := by
    have : NeZero (Layer.plain S l).level := ‹NeZero l›
    obtain ⟨cal, price⟩ := (s.raw l).leaf stage d i
    rw [price x.badge x.pt x.low z]
    have : Finite (At x) := cal.finite _
    let := Fintype.ofFinite (At x)
    change (↑(∑ᶠ y : At x, S.wingNumber f z y.val) : ℝ) / _ = _
    rw [finsum_eq_sum_of_fintype, Rat.cast_sum]
    exact counted stage.charted d i x fun y _ _ =>
      congrArg _ (st.raw stage d i z y.val x.pt)
  screen {D O} _ ho r {ν} hv {X H f} stage d i _ _ x z := by
    obtain ⟨cal, fin, price⟩ := (s.screen r ho hv).leaf stage d i
    rw [price x.badge x.pt x.low z]
    have : Finite (At x) := cal.finite _
    let := Fintype.ofFinite (At x)
    have m := sum_events x r z fin
    change r.wingSample x.badge f z = _ at m
    rw [m, map_sum]
    refine counted stage.charted d i x fun y _ hj => ?_
    rw [map_smul, ← ν.amount_eq (RootPt.event_clopen ..), smul_eq_mul]
    rw [RootPt.dest_amount r hv hj, mul_comm]
    exact congrArg _ (congrArg _ (st.screen ho stage d i z y.val x.pt))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
