module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.PressAPI.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule.Resource
import OAI.NumberTheory.Langlands.Recording.Layers.LayersSum
import OAI.NumberTheory.Langlands.Recording.TestVia

/-!
The repeated room passes the same test as one slot. Press closure.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press

open scoped Ac
open Recording AlignCal

namespace Capsule

variable {τ : Type} {N C : Ac.{0}} [Tensor N] [Tensor C]
  [Abel N] [Measured N] [Abel C] [Measured C]
variable {u : Capsule τ N} {sg : Signs τ N} {δ : ℝ} {budget : ℕ}

private lemma tests_repeated (ht : u.Test δ budget) (J : Type) :
    (u.room J).Test (fun _ _ => (u.layers.inc false).range) δ budget := by
  obtain ⟨A, g, fits, rect, close⟩ := ht
  let B : Room J N := ⟨fun _ => A.left (), fun _ => A.right ()⟩
  refine ⟨B, fun _ _ => g () (), ⟨fun _ => fits.1 (), fun _ => fits.2 ()⟩, ?_,
    fun _ _ => close () ()⟩
  obtain ⟨K, _, l, r, hb, rfl⟩ := rect
  refine ⟨K, inferInstance, fun k _ => l k (), fun k _ => r k (), hb, ?_⟩
  funext i j
  simp only [Finset.sum_apply]

private lemma runs [TensorMeasured N]
    (hu : u.Good sg) (ht : u.Test δ budget)
    {f : TFun N C} (hf : f.toAF.Scales 1) (J : Type) :
    Pencil.Runs δ budget (u.board f J) where
  pos := ⟨fun _ => hu.left_pos.trans_eq (hf.len_eq _).symm,
    fun _ => hu.right_pos.trans_eq (hf.len_eq _).symm⟩
  test := by
    have h : (u.room J).Test (fun i j => ((u.panels J i j).inc false).range) δ budget :=
      tests_repeated ht J
    exact testVia (P := u.panels J) hf h
  valid _ _ :=
    (Layers.link_move _ (f.mul u.left u.right).symm).valid (hu.valid.map hf.exact)
  halves _ _ k := by
    change len C (f (u.layers.obj k)) / len C (f u.left ⊗ₒ f u.right) = _
    have hp : 0 < len N (u.left ⊗ₒ u.right) := by
      rw [len_tObj]; exact mul_pos hu.left_pos hu.right_pos
    rw [(len C).iso (f.mul ..), hf.len_eq, hf.len_eq, hu.half, div_right_comm, div_self hp.ne']

end Capsule

public theorem PressAPI.proved : PressAPI where
  pencil hf hsg hc hb := by
    intro δ hδ
    obtain ⟨u, budget, hu, ht⟩ := hc δ hδ
    refine ⟨budget, ?_⟩
    intro J σ _ _ _ _ p w _ _ q X r hr
    have run := Capsule.runs hu ht hf J
    exact ⟨_, u.panels J, run, Capsule.resource hu hsg hf hb run.valid p r hr q⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press
