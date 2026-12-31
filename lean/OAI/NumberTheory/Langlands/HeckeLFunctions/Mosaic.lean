module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.WireLens.Lens
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint.Pigment
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Flares.Array
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint.PaintCost
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.ScopeGraph

/-!
# Color scopes for many axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open ArithmeticIntersections Arith FundamentalCurve Tower Scope TimeGroup WireSys
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {n : ℕ}

structure Mosaic (T : Tower B) (n : ℕ) extends WireLens (T.prod (Fin n))

namespace Mosaic

variable (M : Mosaic T n) {X Y : B.R.N}

theorem exists_mosaic [HasWireRealizations.{0}] [T.ProductLaws] :
    Nonempty (Mosaic T n) := by
  obtain ⟨L⟩ := WireLens.exists (T.prod (Fin n))
  exact ⟨⟨L⟩⟩

theorem attained [T.ProductLaws] : M.S.sys.Attained :=
  M.toWireLens.attained

abbrev mix (T : Tower B) : (Fin n → Time) →* (Fin n → T.Z) where
  toFun z i := ((z i).1,1)
  map_one' := rfl
  map_mul' _ _ := funext fun _ => Prod.ext rfl (one_mul _).symm

abbrev colors : M.S.Flares n where
  cost i _ _ f := (-T.d i (M.graph f)).toENNReal
  action := (M.action (T.action (Fin n))).comp (mix T)

abbrev beam := M.colors.beam

theorem act_graph (z : Fin n → Time) (f : M.S.A X Y) :
    T.act (mix T z) (M.graph f) = M.graph (M.colors.tr z f) :=
  M.toWireLens.act_graph (T.action _) (mix T z) f

theorem graph_inj {f g : M.S.A X Y} : M.graph f = M.graph g ↔ f = g :=
  M.out.app_inj.trans M.S.graph_inj

omit [B.R.NeutralTensor] in
theorem mix_here (i : Fin n) (z : Time) :
    mix T (Flares.here i z) = T.here i (z.1,1) := by
  funext j
  change ((if j = i then z else 1).1, 1) = _
  by_cases h : j = i
  · rw [ite_eq_left h, h, here_self]
  · rw [ite_eq_right h, here_ne _ h]; rfl

theorem cost (i) (f : M.S.A X Y) :
    M.colors.cost i f = (-T.d i (M.graph f)).toENNReal := rfl

section
variable [T.ProductLaws]

theorem scaled (z) (i) (f : M.S.A X Y) :
    M.colors.cost i (M.colors.tr z f) =
      ENNReal.ofReal (scale (z i)) * M.colors.cost i f := by
  rw [cost,cost, ← M.act_graph, ProductLaws.d_act,
    ← mul_neg, EReal.toENNReal_mul, EReal.real_coe_toENNReal]
  · rfl
  · exact_mod_cast (scale_pos _).le

theorem zero (i) (f : M.S.A X Y) :
    M.colors.cost i f = 0 ↔ (T.const i).mem (M.graph f) := by
  rw [cost, EReal.toENNReal_eq_zero_iff, EReal.neg_le_zero,
    ← ProductLaws.d_eq_zero]
  exact ⟨fun h => le_antisymm (ProductLaws.d_nonpos ..) h, Eq.ge⟩

theorem cont : M.colors.action.IsContinuous :=
  fun _ p => (M.toWireLens.cont _ (ProductLaws.continuous ..) p).comp (f := mix T) (continuous_pi fun i =>
    (continuous_apply i).fst.prodMk continuous_const)

theorem air (i) : Paint.Air (M.beam i) where
  cont := fun _ p => (M.cont p).comp (f := Flares.here i) (continuous_pi fun j => by
    show Continuous fun z => if j = i then z else 1
    split <;> fun_prop)
  fix z f hf := by
    apply M.graph_inj.mp
    show M.graph (M.colors.tr (Flares.here i z) f) = _
    rw [← M.act_graph, mix_here]
    exact T.mem_const.mp ((M.zero i f).mp hf) _
  scale z f := by
    have h := M.scaled (Flares.here i z) i f
    rw [show Flares.here i z i = z from ite_eq_left rfl] at h
    exact h

end

abbrev paint {i : Fin n} (e : T.Active i) : M.S.Paint e.R where
  F := e.F
  emb := e.emb.comp M.out

theorem gray {i : Fin n} (e : T.Active i) [e.Valid] : (M.paint e).Gray :=
  fun X => (e.neutral_bundle X).deg

variable [B.Valid] [T.Valid] [ActiveAPI]

theorem matches_beam {i : Fin n} (e : T.Active i) [e.Valid] :
    (M.paint e).Match (M.beam i) :=
  fun f => congrArg (fun x => (-x).toENNReal) (e.d_cut (M.graph f)).symm

theorem engine {k : Type} [Field k] (k₀ : Scalars B.R.N k) {i : Fin n}
    (e : T.Active i) [e.Valid] :
    ((M.paint e).engine k₀ (M.beam i)).Valid :=
  (M.gray e).match_engine k₀ (M.matches_beam e)

theorem valid [Paint.Palette] : M.colors.Valid where
  beam i := by
    obtain ⟨e,he⟩ := T.exists_active i
    exact (M.paint e).beam (Paint.Palette.pigment e.base)
      (M.gray e) (M.air i) (M.matches_beam e)
  cont := M.cont
  scale z i := M.scaled z i

end Mosaic

end OAI.NumberTheory.Langlands.HeckeLFunctions
