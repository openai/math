module

public import OAI.NumberTheory.Transcendence.LogExpr
public import OAI.NumberTheory.Transcendence.Geo.Log.WeightSh
public import OAI.NumberTheory.Transcendence.Geo.ModSh.TopMap

/-!
# Recognition by restriction to the complement

We set up the classical definition: degree-i forms on the complement
locally expressible with dlog of the chosen equations (at most m factors),
differentials and coefficients from the ambient space.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.DiffSh.ClassicalLog

open Filter Topology TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : RingSh (TopSite X)} {B : RingSh (TopSite Y)}
  {P : PrelogSh A} {Q : PrelogSh B} {D : DiffSh P} (E : DiffSh Q)
  {j : C(Y,X)} (f : RingSh.Map (TopSite.map j) A B)
  {I : X → Type}

/-- A function regular near x. -/
abbrev Regular (A : RingSh (TopSite X)) (x : X) := {a : A.Raw // A.RegAt x a}

/-- Evaluate on the complement with dlog interpreted literally as dz/z. -/
def eval {x : X} {J : Type} (z : J → Regular A x) (y : Y) {i m : ℤ}
    (a : LogExpr (Regular A x) J i m) : (E.stalk y).Forms :=
  a.eval (E.stalk y) (fun r => f.rawMap r.val y)
    (fun k =>
      let w := f.rawMap (z k).val y
      (E.stalk y).of (Ring.inverse w) * (E.stalk y).Dx w)

/-- Classical log forms, with bound m on dlog count. -/
def IsForm (z : ∀ x, I x → Regular A x) {U : Opens X} (i m : ℤ)
    (t : (E.piece i).Sec (Opens.comap j U)) : Prop :=
  ∀ x ∈ U, ∃ a : LogExpr (Regular A x) (I x) i m,
    ∀ᶠ y in comap j (𝓝 x), ∀ h, (t.app y h).val = eval E f (z x) y a

variable {E f} {φ : P.Map Q f}

/-- Identification with the classical definition using chosen equations z. -/
structure Identifies (u : D.Allows E φ) (z : ∀ x, I x → Regular A x) : Prop where
  units (x k) : ∀ᶠ y in comap j (𝓝 x), IsUnit (f.rawMap (z x k).val y)
  injective (U : Opens X) (i : ℤ) : Function.Injective ((u.pieceMap i).app U)
  weight_range (U : Opens X) (i m : ℤ) (t : (E.piece i).Sec (Opens.comap j U)) :
    IsForm E f z i m t ↔
    ∃ s, (u.pieceMap i).app U s = t ∧ ∀ x h, s.app x h ∈ D.weight m x i

theorem Identifies.range {u : D.Allows E φ} {z : ∀ x, I x → Regular A x}
    (h : Identifies u z) (U : Opens X) (i : ℤ) (t) :
    IsForm E f z i i t ↔ t ∈ Set.range ((u.pieceMap i).app U) := by
  simp [h.weight_range, D.weight_top _ _ _ le_rfl]

theorem Identifies.range' {u : D.Allows E φ} {z : ∀ x, I x → Regular A x}
    (h : Identifies u z) (U : Opens X) (i : ℤ) (t) :
    (∃ m, IsForm E f z i m t) ↔ t ∈ Set.range ((u.pieceMap i).app U) := by
  constructor
  · rintro ⟨m,a⟩
    obtain ⟨s,e,-⟩ := (h.weight_range ..).mp a
    exact ⟨s,e⟩
  · exact fun e => ⟨_, (h.range ..).mpr e⟩

/-- Injectivity into the complement (stalk-local version). -/
def Detects (u : D.Allows E φ) : Prop :=
  ∀ (i : ℤ) (x : X) {s t : (D.piece i).Raw}, (D.piece i).RegAt x s →
    (D.piece i).RegAt x t →
    (∀ᶠ y in comap j (𝓝 x), (u.pieceMap i).rawMap s y = (u.pieceMap i).rawMap t y) →
    s x = t x

/-- Equations give a free chart at the point. -/
def Free (P : PrelogSh A) {x : X} {J : Type} (z : J → Regular A x) : Prop :=
  (P.stalk x).IsLog ∧ ∃ w, (P.stalk x).IsFreeChart w ∧
    ∀ k, P.α x (w k) = (z k).val x

private structure Lift {x : X} {J : Type} (P : PrelogSh A) (z : J → Regular A x) where
  w : J → P.Raw
  free : (P.stalk x).IsFreeChart (fun k => w k x)
  reg (k) : P.sheets.RegAt x (w k)
  eqn (k) : P.α x (w k x) = (z k).val x

section

variable {x : X} {J : Type} {z : J → Regular A x}

private lemma exists_lift (h : Free P z) : Nonempty (Lift P z) := by
  obtain ⟨-,w,hw,e⟩ := h
  choose r reg hr using fun k => P.sheets.exists_regAt (w k)
  exact ⟨r, (funext hr).symm ▸ hw, reg, fun k => by rw [hr]; exact e k⟩

private lemma Lift.eqn_map (l : Lift P z) (k : J) :
    ∀ᶠ y in comap j (𝓝 x),
      Q.α y (φ.map y (l.w k (j y))) = f.rawMap (z k).val y := by
  have e := (P.good.regAt (l.reg k)).eventuallyEq (z k).property (l.eqn k)
  exact (tendsto_comap.eventually e).mono fun y h =>
    (φ.comm y _).trans (congrArg (f.stalk y) h)

variable (D) {i m : ℤ}

private def Lift.eval (l : Lift P z) (a : LogExpr (Regular A x) J i m) : (D.piece i).Raw :=
  fun b => ⟨a.value (D.stalk b) (fun r => r.val b) (fun k => l.w k b), a.mem ..⟩

private lemma Lift.eval_reg (l : Lift P z) (a : LogExpr (Regular A x) J i m) :
    (D.piece i).RegAt x (l.eval D a) := by
  suffices D.cdga.sheets.RegAt x (fun b =>
      a.value (D.stalk b) (fun r => r.val b) (fun k => l.w k b)) from this
  unfold LogExpr.value
  induction a with
  | zero => simp only [LogExpr.eval]; exact Sheets.regAt_zero _ _
  | add _ _ h k => simp only [LogExpr.eval]; exact h.add k
  | one => simp only [LogExpr.eval]; exact Sheets.regAt_one _ _
  | coeff r _ h => simp only [LogExpr.eval]; exact (D.map_of.regAt r.2).mul h
  | dx r _ h => simp only [LogExpr.eval]; exact (D.map_Dx.regAt r.2).mul h
  | dlog k _ h => simp only [LogExpr.eval]; exact (D.map_Dlog.regAt (l.reg k)).mul h

variable {D}
variable (u : D.Allows E φ)
variable (hu : ∀ y m, IsUnit (Q.α y m))

include hu

private lemma Lift.eval_map (l : Lift P z) (a : LogExpr (Regular A x) J i m) :
    ∀ᶠ y in comap j (𝓝 x),
      ((u.pieceMap i).rawMap (l.eval D a) y).val = ClassicalLog.eval E f z y a := by
  change ∀ᶠ y in _, (u y).map.f
    (a.value (D.stalk (j y)) (fun r => r.val (j y)) (fun k => l.w k (j y))) = _
  unfold ClassicalLog.eval LogExpr.value
  induction a with
  | zero => exact .of_forall fun y => by rw [LogExpr.eval, map_zero, LogExpr.eval]
  | add _ _ h k =>
    filter_upwards [h,k] with y h k
    rw [LogExpr.eval, map_add, h, k, LogExpr.eval]
  | one => exact .of_forall fun y => by rw [LogExpr.eval, map_one, LogExpr.eval]
  | coeff _ _ h =>
    filter_upwards [h] with y h
    rw [LogExpr.eval, map_mul, h, (u y).map_of, LogExpr.eval]; rfl
  | dx _ _ h =>
    filter_upwards [h] with y h
    rw [LogExpr.eval, map_mul, h, (u y).map_Dx, LogExpr.eval]; rfl
  | dlog k _ h =>
    filter_upwards [h,l.eqn_map (φ := φ) k] with y h e
    rw [LogExpr.eval, map_mul, h, LogExpr.eval]
    congr 1
    rw [Function.comp_apply, (u y).map_Dlog, ← e]
    dsimp only
    rw [(E.stalk y).Dx_α,
      ← mul_assoc, ← map_mul, Ring.inverse_mul_cancel _ (hu ..), map_one, one_mul]

end

variable {u : D.Allows E φ} {z : ∀ x, I x → Regular A x}

lemma Detects.injective (h : Detects u) (U : Opens X) (i : ℤ) :
    Function.Injective ((u.pieceMap i).app U) := by
  intro s t e
  obtain ⟨r,hr,er⟩ := s.good.exists_extend
  obtain ⟨v,hv,ev⟩ := t.good.exists_extend
  refine Sheets.Hom.ext (funext fun x => funext fun hx => ?_)
  rw [← er, ← ev]
  refine h i x (hr hx.down) (hv hx.down) ?_
  filter_upwards [tendsto_comap.eventually (U.isOpen.eventually_mem hx.down)] with y hy
  rw [ModSh.Map.rawMap_apply, ModSh.Map.rawMap_apply, er _ ⟨hy⟩, ev _ ⟨hy⟩]
  exact congrArg (fun w => w.app y ⟨hy⟩) e

private lemma Detects.glue (h : Detects u) {U : Opens X} {i m : ℤ}
    (t : (E.piece i).Sec (Opens.comap j U))
    (local_lift : ∀ x ∈ U,
      ∃ s, (D.piece i).RegAt x s ∧ s x ∈ D.weight m x i ∧
        ∀ᶠ y in comap j (𝓝 x), ∀ hy, (u.pieceMap i).rawMap s y = t.app y hy) :
    ∃ s, (u.pieceMap i).app U s = t ∧ ∀ x hx, s.app x hx ∈ D.weight m x i := by
  choose! r hr wr er using local_lift
  have g : (D.piece i).RegOn U (fun x => r x x) := by
    intro x hx
    refine (hr x hx).congr ?_
    filter_upwards [(hr x hx).eventually, U.isOpen.eventually_mem hx,
      (eventually_comap.mp (er x hx)).eventually_nhds] with a g ha e
    refine h i a g (hr a ha) ?_
    filter_upwards [er a ha, eventually_comap.mpr e,
      tendsto_comap.eventually (U.isOpen.eventually_mem ha)] with y e₁ e₂ hy
    exact (e₂ ⟨hy⟩).trans (e₁ _).symm
  refine ⟨g.sec, Sheets.Hom.ext (funext fun y => funext fun hy => ?_),
    fun x hx => wr x hx.down⟩
  exact (eventually_comap.mp (er (j y) hy.down)).self_of_nhds y rfl hy

/-- Recognition theorem. -/
theorem Detects.identifies (h : Detects u)
    (hu : ∀ y m, IsUnit (Q.α y m)) (hz : ∀ x, Free P (z x)) :
    Identifies u z where
  units x k := by
    obtain ⟨l⟩ := exists_lift (hz x)
    filter_upwards [l.eqn_map (φ := φ) k] with y e
    rw [← e]; exact hu _ _
  injective := h.injective
  weight_range U i m t := by
    constructor
    · intro ht
      refine h.glue t (fun x hx => ?_)
      obtain ⟨a,ha⟩ := ht x hx
      obtain ⟨l⟩ := exists_lift (hz x)
      refine ⟨_, l.eval_reg D a, a.weight .., ?_⟩
      filter_upwards [ha,l.eval_map u hu a] with y e r hy
      exact GA.Piece.ext (r.trans (e hy).symm)
    · rintro ⟨s,rfl,w⟩ x hx
      obtain ⟨l⟩ := exists_lift (hz x)
      obtain ⟨r,hr,er⟩ := s.good.exists_extend
      have onto : Function.Surjective (fun a : Regular A x => a.val x) := by
        intro b
        obtain ⟨a,h,e⟩ := A.sheets.exists_regAt b
        exact ⟨⟨a,h⟩,e⟩
      obtain ⟨a,ha⟩ := LogExpr.exists_value onto (hz x).1 l.free
        (w x ⟨hx⟩) (s.app x ⟨hx⟩).property
      have e := (hr hx).eventuallyEq (l.eval_reg D a)
        ((er x ⟨hx⟩).trans (GA.Piece.ext ha).symm)
      refine ⟨a, ?_⟩
      filter_upwards [tendsto_comap.eventually e,l.eval_map u hu a] with y ey eq hy
      rw [← eq, ModSh.Map.app_apply]
      exact congrArg (fun t => ((u.pieceMap i).stalk y t).val) ((er (j y) hy).symm.trans ey)

end OAI.NumberTheory.Transcendence.DiffSh.ClassicalLog
