module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ends
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Source
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.QIdeal.Radicals
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside

/-!
# Uniform amplification for broad detectors

At a terminal root compare two tests: reaching the root, and the
wide ping. No dependence on subsequent trait, degree of refinement
or choice of epoch.

We pull both tests to a common plain-layer correspondence only. In
particular, no need for a global model composition carrying both
the loom and the pings. Apply radical comparison there, and only
then specialize back to probes on the relevant models.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory Filter Set
variable {R : Roster} {S : Shape R} {O P : Layer S} {T U : Trait S}
variable {M : Model O T} {N : Model P U}

namespace Model

def beam (M : Model O T) {l : ℕ} (h : l ≤ O.level) :
    M.space ⟶ (Layer.plain S l).space :=
  M.map ≫ (O.forgetPlain h).map

namespace Map
variable (a : N.Map M) (e : a.layer.e = 1)
include e

lemma beam {l : ℕ} (h : l ≤ O.level) :
    a.map ≫ M.beam h = N.beam (h.trans (ENat.natCast_le_natCast.mp a.layer.le)) := by
  unfold Model.beam
  rw [← Category.assoc,a.over,Category.assoc,← Layer.Map.trans_map,
    Layer.Map.trans_forgetPlain _ e]

set_option backward.isDefEq.respectTransparency.types false in
private lemma timeEq {A} (x : N.space A) :
    M.farm.param.val (a.map.app x) = N.farm.param.val x := by
  change core.proj R.p A (O.t.app ((a.map ≫ M.map).app x)) = _
  rw [a.over,comp_app,a.layer.t,e,R.ram_one]; rfl
/-- Here equivariance on the total model isn't assumed. -/
def probe (y : N.farm.param.Touch) : M.farm.param.Touch where
  A := y.A
  x := a.map.app y.x
  hx := by erw [a.timeEq e]; exact y.hx
  norm := by erw [a.timeEq e]; exact y.norm

end Map

lemma beam_base :
    M.farm.spIncl ≫ M.beam le_rfl ≫ (Layer.plain S O.level).base =
    M.farm.special.base := by
  ext A x : 2
  change (S.forget le_rfl).app (O.base.app (M.map.app x.val.1)) = O.base.app x.val.2.val
  rw [S.forget_refl, x.property]; rfl

lemma beam_vanish {l} (h : l ≤ O.level) :
    ptMap (M.farm.spIncl ≫ M.beam h) ⁻¹' (Layer.plain S l).genericᶜ = univ := by
  rw [Layer.generic_eq _ T, compl_compl]
  apply Set.eq_univ_of_forall
  intro x
  cases x with
  | point A y p =>
    rw [mem_preimage,ptMap_point,Parameter.point_zeroSet]
    change core.proj R.p A (M.farm.t.app (M.farm.spIncl.app y)) ∈ _
    rw [M.farm.t_spIncl,map_zero]
    exact p.asIdeal.zero_mem

end Model

open Ordnance

namespace Fount
variable {b : Badge S R.home} {W : Fount b O.level} [ChartedAPI R.k]

private lemma compare (h : W.Valid) (c : Charted M.space)
    (cp : Charted (Layer.plain S O.level).space)
    (J : QIdeal M.space) (under : J.vanishing ⊆
      ptMap M.farm.spIncl '' (ptMap M.farm.special.base ⁻¹' b.canopy O.level)) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (V : ValEnv R.k) (x : M.space V.R) (w : W.X V.R),
        (M.beam le_rfl).app x = W.f.app w →
        M.farm.param.val x ≠ 0 →
        V.vIdeal (J.val x) ≤ d * V.vIdeal (W.I.val w) := by
  let p := pb.fst (M.beam le_rfl) W.f
  let q := pb.snd (M.beam le_rfl) W.f
  have sub : (J.pull p).vanishing ⊆ (W.I.pull q).vanishing := by
    rw [QIdeal.vanishing_pull,QIdeal.vanishing_pull]
    intro x hx
    obtain ⟨z,hz,e⟩ := under hx
    apply h.covers
    rw [mem_preimage,← ptMap_comp,
      ← (pb.condition (M.beam le_rfl) W.f : p ≫ _ = q ≫ _),ptMap_comp,← e]
    constructor
    · erw [← ptMap_comp, ← mem_preimage, M.beam_vanish]
      exact trivial
    · erw [mem_preimage, ← ptMap_comp, ← ptMap_comp, Model.beam_base]
      exact hz
  obtain ⟨d,pos,D⟩ := QIdeal.valuation_domination
    (c.pullback h.chart cp (pb.isPullback ..)) (h.fg.pull _) sub
  refine ⟨d,pos,fun V x w e nx => D V ⟨⟨x,w⟩,e⟩ ?_⟩
  change W.I.val w ≠ ⊥
  intro e'
  have g := h.time ((W.I.mem_vanishing w ⊥).mpr (by rw [e']; exact bot_le))
  rw [mem_preimage,ptMap_point,Layer.generic_eq _ T,compl_compl,Parameter.point_zeroSet,← e] at g
  exact nx g

variable {A : Ordnance S} {X : A.Rig}

/-- Comparison witnessed by the stream. -/
def Signals {l : ℕ} (W : Fount b l) (d : X.Notes) : Prop :=
  ∃ h : l ≤ X.O.level, ∀ y : X.Fingers, ∃ x : W.X y.A.R,
    W.f.app x = (X.M.beam h).app y.x ∧
    y.A.vIdeal (W.I.val x) ≤ W.D * y.eval d

private lemma Valid.gain (h : W.Valid) (c : Charted M.space)
    (cp : Charted (Layer.plain S O.level).space)
    (J : QIdeal M.farm.space) (under : J.vanishing ⊆
      ptMap M.farm.spIncl '' (ptMap M.farm.special.base ⁻¹' b.canopy O.level)) :
    ∃ d : ℝ, 0 < d ∧
      ∀ {A : Ordnance S} (X : A.Rig) {s : X.Notes}, W.Signals s →
      ∀ (a : X.M.Map M) (unit : a.layer.e = 1) (y),
        M.farm.testVal J (a.probe unit y) ≤ d * y.eval s := by
  obtain ⟨d,p,D⟩ := compare h c cp J under
  refine ⟨_, mul_pos p h.pos, ?_⟩
  rintro A X s ⟨hi,S⟩ a u y
  obtain ⟨w,e,k⟩ := S y
  rw [mul_assoc]
  refine le_trans (D y.A (a.probe u y).x w ?_ (a.probe u y).hx) (mul_le_mul_of_nonneg_left k p.le)
  refine Eq.trans ?_ e.symm
  exact congrArg (fun f => f.app y.x) (a.beam u le_rfl)

end Fount
namespace Loom
variable [ChartedAPI R.k]
variable {B I : Type*} [LinearOrder I] {w : Loom M.farm B I}
variable {l : Lace M.farm.special.gd B I}
variable {r : M.farm.Ladder} {ac : M.farm.Accent}
variable {n : ℕ} {b : Fin n → Badge S R.home}

/-- At every high rig in every epoch, a **single** amplification factor
works against all terminals and touches, along any unit model map (not
necessarily equivariant on total spaces). -/
theorem Works.speaker {W} (v : Founts.Valid (S := S) W)
    (pos : 0 < O.level)
    (c : Charted M.space) (cp : Charted (Layer.plain S O.level).space)
    (hw : w.Works l r ac)
    (orchard : Orchard b O.level) (roots : w.Roots b) :
    ∃ boost : ℝ, 0 < boost ∧
      ∀ {A : Ordnance S} {a} {p : A.Birch}, p.Source a W →
      ∀ᶠ X in atTop, ∃ ping : Fin n → X.Notes,
        (∀ i, p.tells X (ping i) (A.beacon (b i).coast)) ∧
        ∀ (f : X.M.Map M) (unit : f.layer.e = 1),
        ∀ t, w.F.dim t = 0 → ∀ y : X.Fingers,
          ∃ i, w.reach (f.probe unit y) t ≤ boost * y.eval (ping i) := by
  have one (i) : Orchard (fun _ : Unit => b i) O.level :=
    ⟨fun _ _ ne => (ne (Subsingleton.elim ..)).elim,fun _ => orchard.irred i,
      fun _ => orchard.dim i⟩
  let F (i) := W.atLevel (b i) O.level pos (one i)
  have vf (i) : (F i).Valid := v ..
  let Term := {t // w.F.dim t = 0}
  choose i prox using fun t : Term => roots t.1 t.2
  choose d _ amp using
    fun t : Term => (vf (i t)).gain c cp (w.proximity t.1) (prox t)
  obtain ⟨D,hi⟩ := (Set.finite_range d).bddAbove
  refine ⟨max 1 D, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro A a p src
  filter_upwards [eventually_all.mpr fun j => src.stream (b j) _ pos (one j)] with X h
  choose ping told hping using h
  refine ⟨ping, told, ?_⟩
  intro f unit t ht y
  let e : Term := ⟨t,ht⟩
  refine ⟨i e,?_⟩
  rw [hw.reach]
  refine (amp e X (show (F (i e)).Signals (ping (i e)) from hping _) f unit y).trans ?_
  refine mul_le_mul_of_nonneg_right ((hi (mem_range_self e)).trans (le_max_right ..)) ?_
  exact nonneg_of_mul_nonneg_right (src.range (told _) y).1 A.positive

end Loom

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
