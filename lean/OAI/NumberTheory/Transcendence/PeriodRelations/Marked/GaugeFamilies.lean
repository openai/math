module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.GaugeConstruction
import OAI.NumberTheory.Transcendence.Geo.Gauge.Relations
import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs

/-!
# Crossing theorem

Extend the crossing formula to all templates. Q on a visit
is the gauge matrix times the inverse period matrix.

`Template.crossing`: the crossing gauge realizes the crossing matrix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Matrix Filter Cell Geo Tame ModelQ ConstructibleMaps
open scoped Kronecker

variable {k : Type} [Field k] [CharZero k] {s : k →+* ℂ}
variable {M N : ModelQ k} {X Y : Cell (SchFT M)}
variable {i j l : ℤ}
variable {m n p : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  [DecidableEq p] [Fintype p]

open Groups Module

namespace Template

variable {A : Type} [CommRing A]

/-- Gauge action at a visit. -/
def response (T : Template A n) (v : Visit A) : GL n ℂ :=
  (T.gsys v.s v.t).T v.g

variable (T : Template M n)

def panel : Panel M n where
  Q v := (T.response v * (T.period v.c)⁻¹).val
  unit _ := Units.isUnit _

lemma response_cell {r : Frame X i n} (v : Visit M) :
    (cell r).response v = r.toBFrame.gauge v.s v.t v.g := by
  simp only [response,gsys]
  rfl

def flight (R : Tune s) : GL n ℂ :=
  glim R.lens (fun i => T.response (R.visit M i)) *
  (glim R.lens (fun i => T.period (R.visit M i).c))⁻¹ *
  T.period (s.comp M.inc)

def weave (d : Duo s) : GL n ℂ :=
  (T.flight d.L.tune)⁻¹ * GeneralLinearGroup.map d.σ (T.flight d.R)

section

variable [Core]

lemma response_plain (v : Visit M) : T.response v.plain = 1 :=
  ((Core.sound T).nori v.s v.t).T_one

lemma transfer (R : Tune s) :
    T.panel.transfer R = (T.flight R).val := by
  unfold Panel.transfer flight
  rw [← glim_inv, ← glim_mul, Units.val_mul, glim_val]
  have h : T.response (.generic M s) = 1 :=
    T.response_plain (.generic M s)
  dsimp only [panel]
  rw [h,one_mul, ← Matrix.coe_units_inv, inv_inv]

lemma panel_crossing (d : Duo s) :
    T.panel.crossing d = (T.weave d).val := by
  unfold Panel.crossing weave
  rw [T.transfer,T.transfer, ← Matrix.coe_units_inv]
  rfl

end

variable (d : Duo s)

lemma weave_sum (U : Template M m) :
    (T.sum U).weave d = glSum (T.weave d,U.weave d) := by
  have h (R : Tune s) : (T.sum U).flight R = glSum (T.flight R,U.flight R) := by
    simp only [flight,response,gsys,period,RSys.sum_T,glim_sum,
      ← map_inv, ← map_mul]
    rfl
  rw [weave,h,h,map_glSum, ← map_inv, ← map_mul]
  rfl

lemma weave_tens (U : Template M m) :
    (T.tens U).weave d = glTens (T.weave d,U.weave d) := by
  have h (R : Tune s) : (T.tens U).flight R = glTens (T.flight R,U.flight R) := by
    simp only [flight,response,gsys,period,RSys.tens_T,glim_tens,
      ← map_inv, ← map_mul]
    rfl
  rw [weave,h,h,map_glTens, ← map_inv, ← map_mul]
  rfl

lemma weave_dual : (T.dual).weave d = glDual (T.weave d) := by
  have h (R : Tune s) : (T.dual).flight R = glDual (T.flight R) := by
    simp only [flight,response,gsys,period,RSys.dual_T,glim_dual,map_mul,map_inv]
  rw [weave,h,h,map_glDual,weave,map_mul,map_inv]

lemma weave_reindex (e : n ≃ m) :
    (T.reindex e).weave d = glReindex e (T.weave d) := by
  have h (R : Tune s) : (T.reindex e).flight R = glReindex e (T.flight R) := by
    simp only [flight,response,gsys,period,RSys.reindex_T,glim_reindex,map_mul,map_inv]
  rw [weave,h,h,map_glReindex,weave,map_mul,map_inv]

lemma weave_trivial : (trivial (A := M) n).weave d = 1 := by
  simp [weave,flight,response,glim_one]

variable [CrossKit]

def Agrees : Prop :=
  T.weave d = (T.gsys s M.inc).T d.gauge

lemma agrees_iff :
    T.Agrees d ↔ T.panel.crossing d = ((T.gsys s M.inc).T d.gauge).val := by
  rw [Agrees,panel_crossing,Units.ext_iff]

lemma agrees_mark (c : MarkChange M n) (h : T.Agrees d) :
    (T.mark c).Agrees d := by
  let f := fun p => (GeneralLinearGroup.map (algebraMap ℤ ℂ) (c.b p)).val
  have rel : T.panel.Related (T.mark c).panel f := by
    refine ⟨c.tame.map (fun b => (GeneralLinearGroup.map (algebraMap ℤ ℂ) b).val),
      fun p => .of_rat fun a b =>
      ⟨((c.b p).val a b : ℤ), ?_⟩, M,le_rfl,c.d.val, ?_⟩
    · exact (Rat.cast_intCast _)
    intro v
    change (c.betti v.c).val * T.panel.Q v =
      (T.mark c).panel.Q v * (c.derham v.c).val
    dsimp only [panel]
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    simp only [response,gsys,period,RSys.changeFrames_T,Visit.c]
    group
  have eq := rel.crossing d
  rw [panel_crossing, panel_crossing, h] at eq
  rw [Agrees, gsys, RSys.changeFrames_T, eq_mul_inv_iff_mul_eq]
  exact Units.ext eq.symm

lemma agrees_tate : (tate (A := M)).Agrees d := by
  let L := (tate (A := M)).dual
  have gsysL {K : Type} [Field K] (s : K →+* ℂ) (t : M →+* K) :
      L.gsys s t = GSys.lefschetz s := by simp [L,GSys.tate]
  have h : L.Agrees d := by
    obtain ⟨X,x,u,eQ,hQ,hg⟩ := seed_gm M
    have e : L.panel = u.panel := by
      refine Panel.ext (funext fun v => ?_)
      dsimp only [panel,response,Seed.panel]
      rw [gsysL,hQ,hg]
      rw [period,period,glDual_unit,inv_inv,Units.val_mul]
    rw [agrees_iff,e,d.crossing_seed,hg,gsysL]
  dsimp only [Agrees,L] at h
  rw [weave_dual,gsys,RSys.dual_T,glDual_unit,glDual_unit] at h
  exact inv_injective h

lemma agrees_res {e : M ≤ N} {U : Template N n}
    (h : T.Restricts (into e) U) : U.Agrees d ↔ T.Agrees d := by
  have pe : U.panel = T.panel.restrict e := by
    refine Panel.ext (funext fun v => ?_)
    dsimp only [panel,response,Panel.restrict]
    rw [h.period,h.gsys]
    rfl
  rw [agrees_iff,agrees_iff,pe,Panel.crossing_restrict,h.gsys,inc_comp]

end Template

/-! ### The cell template, via a smooth chart above it -/

variable {A : Type} [CommRing A] {U V : Cell (SchFT A)}

omit [DecidableEq n] [Fintype n] in
lemma DFrame.Shows.basis {r : DFrame U i n} {f : V ⟶ U} {η : n → V.HN i}
    (h : r.Shows f η) {K : Type} [Field K] (s : K →+* ℂ) {t : A →+* K}
    (y : Fiber V t) :
    FormsBasis K (fun j => y.evalN i (η j)) := by
  let x := Fiber.std U t
  let e := LinearEquiv.ofBijective _ (h.computes s x y)
  exact ((r.d s x).map e).formsBasis.congr fun j => h.eqn s x y j

omit [DecidableEq n] in
lemma exists_bFrame [SpreadKit] [QBase (Sp A)]
    (h : ∀ (t : A →+* ℂ) (x : Fiber U t), Nonempty (Basis n ℂ (x.cell.HD i))) :
    Nonempty (BFrame U i n) := by
  apply exists_BFrame
  intro c
  let y := Fiber.std U c.toRingHom
  have hdim := y.finrank_D (RingHom.id ℂ) i
  rw [RingHom.id_comp,Sp.pt_toRingHom] at hdim
  obtain ⟨b⟩ := h _ y
  rw [← hdim, finrank_eq_card_basis b,Nat.card_eq_fintype_card]

namespace Template

variable [CrossKit] (d : Duo s)

lemma agrees_ordinary (r : Frame X i n) (h : r.toDFrame.Ordinary) :
    (cell r).Agrees d := by
  obtain ⟨Y,hY,f,η,h⟩ := h
  obtain ⟨q⟩ := exists_bFrame fun _ y => ⟨(h.basis (RingHom.id ℂ) y).basis⟩
  let y := Fiber.std Y M.inc
  let u : Seed Y i n := ⟨q,η,y,Soft.fromN hY s y i,h.basis s y⟩
  have rel : (cell r).panel.Related u.panel (q.pull r.toBFrame f) := by
    refine u.related _ _ (q.pull_step ..)
      (fun c => .of_rat fun _ _ => ⟨_,rfl⟩) η ?_
    intro v
    dsimp only [panel,u,Visit.pt,Visit.c]
    rw [r.via_cols h q, response_cell, Units.val_mul, ← Matrix.mul_assoc,
      BFrame.pull_gauge, Matrix.mul_assoc]

  have unit : IsUnit (q.pull r.toBFrame f (M.point s)) := by
    have hv := u.unit_Q s
    dsimp only [Seed.Q,u] at hv
    rw [r.via_cols h q] at hv
    exact (IsUnit.mul_iff.mp hv).1
  have eq := rel.crossing d
  rw [d.crossing_seed] at eq
  rw [agrees_iff]
  apply unit.mul_left_cancel
  rw [eq,gsys]
  exact (q.pull_gauge (t := M.inc) s r.toBFrame f d.gauge).symm

lemma agrees_cell (r : Frame X i n) :
    (cell r).Agrees d := by
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨N,e,h⟩ := ((eventually_ge_atTop M).and r.toDFrame.eventually_ordinary).exists
  rw [← (cell r).agrees_res d ((cell r).restricts (into e)), Template.restrict]
  exact agrees_ordinary d _ (h e _)

theorem crossing (T : Template M n) :
    (T.gsys s M.inc).T d.gauge =
      (T.flight d.L.tune)⁻¹ * GeneralLinearGroup.map d.σ (T.flight d.R) := by
  symm
  change T.weave d = _
  induction T with
  | cell r => exact agrees_cell d r
  | tate => exact agrees_tate d
  | trivial => rw [weave_trivial, gsys]; rfl
  | dual _ ih => rw [weave_dual,ih,gsys,RSys.dual_T]
  | sum _ _ ih g => rw [weave_sum,ih,g,gsys,RSys.sum_T]
  | tens _ _ ih g => rw [weave_tens,ih,g,gsys,RSys.tens_T]
  | reindex _ _ ih => rw [weave_reindex,ih,gsys,RSys.reindex_T]
  | mark _ c ih => exact agrees_mark _ d c ih

end Template

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
