module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveTapeAPI
public import OAI.NumberTheory.Langlands.RankPP.RankComplete
public import OAI.NumberTheory.Langlands.Degree.Capacity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
import OAI.NumberTheory.Langlands.RankHomLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI

/-!
# Pair cuts of a realization

Read a product cut on a tensor in any realization, separated over
its two factors. Also wrappers for `e.cut` (no separation).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac
open ArithmeticIntersections Arith WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {X Y X' Y' : B.R.N}

namespace Realization

variable (e : T.Realization J)

/-- Generic fiber functor on base wires. -/
abbrev fiber := e.F.seq e.R.genT

theorem integral_fiber (f : Mor X Y) :
    (e.F.bundle X).Integral (e.F.bundle Y) (e.fiber.map f) :=
  Bundle.integral_map _ _ (e.F.map f)

/-! ### The ordinary cut -/

theorem cut_injective : Function.Injective (e.cut (X := X)) := e.emb.injective

theorem cut_le_cut {p q : (T.prod J).pred X} :
    e.cut p ≤ e.cut q ↔ p ≤ q := e.emb.app_le_app

theorem cut_inf (p q : (T.prod J).pred X) :
    e.cut (p ⊓ q) = e.cut p ⊓ e.cut q := e.emb.app_inf ..

theorem cut_sup (p q : (T.prod J).pred X) :
    e.cut (p ⊔ q) = e.cut p ⊔ e.cut q := e.emb.app_sup ..

theorem cut_top : e.cut (X := X) ⊤ = ⊤ := e.emb.app_top

theorem cut_bot : e.cut (X := X) ⊥ = ⊥ := e.emb.app_bot

theorem rk_cut (p : (T.prod J).pred X) : rk (e.cut p) = rk p := e.emb.rk_app _

theorem gap_cut (p q : (T.prod J).pred X) :
    gap (e.cut p) (e.cut q) = gap p q := e.emb.gap_app ..

theorem dist_cut (p q : (T.prod J).pred X) :
    dist (e.cut p) (e.cut q) = dist p q := e.emb.dist_app ..

theorem cut_map (f : Mor X Y) (p : (T.prod J).pred X) :
    e.cut ((T.prod J).map f p) = (e.fiber.map f).push (e.cut p) := e.emb.app_map ..

theorem cut_pre (f : Mor X Y) (p : (T.prod J).pred Y) :
    e.cut ((T.prod J).pre f p) = (e.fiber.map f).pull (e.cut p) := e.emb.app_pre ..

/-! ### Pair cut -/

/-- Like `e.cut`, but open one tensor of wires. -/
def cut₂ (p : (T.prod J).pred (X ⊗ₒ Y)) :
    ((e.F.bundle X).tensor (e.F.bundle Y)).Cut :=
  (e.mul X Y).hom.pull (e.cut p)

theorem mul_push_cut₂ (p : (T.prod J).pred (X ⊗ₒ Y)) :
    (e.mul X Y).hom.push (e.cut₂ p) = e.cut p :=
  (e.mul X Y).hom_epic.push_pull _

@[simp] theorem cut₂_inf (p q : (T.prod J).pred (X ⊗ₒ Y)) :
    e.cut₂ (p ⊓ q) = e.cut₂ p ⊓ e.cut₂ q := by rw [cut₂, cut_inf, Mor.pull_inf]; rfl

@[simp] theorem cut₂_sup (p q : (T.prod J).pred (X ⊗ₒ Y)) :
    e.cut₂ (p ⊔ q) = e.cut₂ p ⊔ e.cut₂ q := by
  rw [cut₂, cut_sup]
  exact (e.mul X Y).hom_epic.pull_sup ..

@[simp] theorem cut₂_top : e.cut₂ (X := X) (Y := Y) ⊤ = ⊤ := by
  rw [cut₂, cut_top, Mor.pull_top]

@[simp] theorem cut₂_bot : e.cut₂ (X := X) (Y := Y) ⊥ = ⊥ := by
  rw [cut₂, cut_bot, Mor.pull_bot, (e.mul X Y).hom_monic.ker]

@[simp] theorem cut₂_le_cut₂ {p q : (T.prod J).pred (X ⊗ₒ Y)} :
    e.cut₂ p ≤ e.cut₂ q ↔ p ≤ q :=
  (e.mul X Y).hom_epic.pull_le_pull.trans e.cut_le_cut

theorem cut₂_injective : Function.Injective (e.cut₂ (X := X) (Y := Y)) :=
  (e.mul X Y).hom_epic.pull_injective.comp e.cut_injective

@[simp] theorem rk_cut₂ (p : (T.prod J).pred (X ⊗ₒ Y)) : rk (e.cut₂ p) = rk p := by
  rw [← e.rk_cut p, ← mul_push_cut₂]
  exact ((len _).sb_push_monic (e.mul X Y).hom_monic _).symm

@[simp] theorem gap_cut₂ (p q : (T.prod J).pred (X ⊗ₒ Y)) :
    gap (e.cut₂ p) (e.cut₂ q) = gap p q := by
  rw [gap, ← cut₂_inf, rk_cut₂, rk_cut₂, gap]

@[simp] theorem dist_cut₂ (p q : (T.prod J).pred (X ⊗ₒ Y)) :
    dist (e.cut₂ p) (e.cut₂ q) = dist p q := by
  rw [dist_eq_rdist, dist_eq_rdist, rdist, gap_cut₂, gap_cut₂, rdist]

private def cutHom (X) :
    RankHom ((T.prod J).pred X) ((e.F.bundle X).Cut) where
  toFun := e.cut
  map_inf' := e.cut_inf
  map_sup' := e.cut_sup
  map_bot' := e.cut_bot
  map_top' := e.cut_top
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' p := (e.rk_cut p).trans (one_mul _).symm

private def cutHom₂ (X Y) :
    RankHom ((T.prod J).pred (X ⊗ₒ Y)) (((e.F.bundle X).tensor (e.F.bundle Y)).Cut) where
  toFun := e.cut₂
  map_inf' := e.cut₂_inf
  map_sup' := e.cut₂_sup
  map_bot' := e.cut₂_bot
  map_top' := e.cut₂_top
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' p := (e.rk_cut₂ p).trans (one_mul _).symm

section

variable [(T.prod J).Complete] [e.R.Coherent] {ι : Sort*}

theorem cut_iInf (p : ι → (T.prod J).pred X) :
    e.cut (⨅ i, p i) = ⨅ i, e.cut (p i) :=
  (e.cutHom X).map_iInf _

theorem cut₂_iInf (p : ι → (T.prod J).pred (X ⊗ₒ Y)) :
    e.cut₂ (⨅ i, p i) = ⨅ i, e.cut₂ (p i) :=
  (e.cutHom₂ X Y).map_iInf _

theorem cut_iSup (p : ι → (T.prod J).pred X) :
    e.cut (⨆ i, p i) = ⨆ i, e.cut (p i) :=
  (e.cutHom X).map_iSup _

theorem cut₂_iSup (p : ι → (T.prod J).pred (X ⊗ₒ Y)) :
    e.cut₂ (⨆ i, p i) = ⨆ i, e.cut₂ (p i) :=
  (e.cutHom₂ X Y).map_iSup _

end

theorem cut₂_cyl (Y) (p : (T.prod J).pred X) :
    e.cut₂ ((T.prod J).ten.cyl Y p) = (tRight (e.F.bundle Y).gen).sub (e.cut p) := by
  apply (e.mul X Y).hom_monic.push_injective
  rw [mul_push_cut₂]
  exact e.emb.app_cyl ..

theorem cut₂_lcyl (X) (q : (T.prod J).pred Y) :
    e.cut₂ ((T.prod J).ten.lcyl X q) = (tLeft (e.F.bundle X).gen).sub (e.cut q) := by
  apply (e.mul X Y).hom_monic.push_injective
  rw [mul_push_cut₂, ← TensorPP.ofCategory_lcyl]
  exact (e.emb.app_lcyl ..).trans (e.R.wireSys.pull_lcyl ..)

theorem cut₂_rect (p : (T.prod J).pred X) (q : (T.prod J).pred Y) :
    e.cut₂ ((T.prod J).ten.rect p q) = Sb.tensor (e.cut p) (e.cut q) := by
  rw [TensorPP.rect, cut₂_inf, cut₂_cyl, cut₂_lcyl, Sb.tensor_eq_inf]

/-- Natural map through two factors. -/
theorem cut₂_map {f : Mor (X ⊗ₒ Y) (X' ⊗ₒ Y')}
    {g : Mor ((e.F.bundle X).gen ⊗ₒ (e.F.bundle Y).gen)
      ((e.F.bundle X').gen ⊗ₒ (e.F.bundle Y').gen)}
    (h : g ≫ₐ (e.mul X' Y').hom = (e.mul X Y).hom ≫ₐ e.fiber.map f)
    (p : (T.prod J).pred (X ⊗ₒ Y)) :
    e.cut₂ ((T.prod J).map f p) = g.push (e.cut₂ p) := by
  apply (e.mul X' Y').hom_monic.push_injective
  rw [mul_push_cut₂, cut_map, ← Mor.seq_push, h, Mor.seq_push, mul_push_cut₂]

theorem cut₂_pre {f : Mor (X ⊗ₒ Y) (X' ⊗ₒ Y')}
    {g : Mor ((e.F.bundle X).gen ⊗ₒ (e.F.bundle Y).gen)
      ((e.F.bundle X').gen ⊗ₒ (e.F.bundle Y').gen)}
    (h : g ≫ₐ (e.mul X' Y').hom = (e.mul X Y).hom ≫ₐ e.fiber.map f)
    (q : (T.prod J).pred (X' ⊗ₒ Y')) :
    e.cut₂ ((T.prod J).pre f q) = g.pull (e.cut₂ q) := by
  rw [cut₂, cut₂, cut_pre, ← Mor.seq_pull, ← h, Mor.seq_pull]

theorem cut₂_map_tensor (f : Mor X X') (g : Mor Y Y')
    (p : (T.prod J).pred (X ⊗ₒ Y)) :
    e.cut₂ ((T.prod J).map (f ⊗ₐ g) p) = (e.fiber.map f ⊗ₐ e.fiber.map g).push (e.cut₂ p) :=
  e.cut₂_map (e.fiber.mul_nat f g) p

theorem cut₂_pre_tensor (f : Mor X X') (g : Mor Y Y')
    (p : (T.prod J).pred (X' ⊗ₒ Y')) :
    e.cut₂ ((T.prod J).pre (f ⊗ₐ g) p) = (e.fiber.map f ⊗ₐ e.fiber.map g).pull (e.cut₂ p) :=
  e.cut₂_pre (e.fiber.mul_nat f g) p

theorem cut₂_map_wr (f : Mor X X')
    (p : (T.prod J).pred (X ⊗ₒ Y)) :
    e.cut₂ ((T.prod J).map (f ▷ₐ Y) p) = (e.fiber.map f ▷ₐ (e.F.bundle Y).gen).push (e.cut₂ p) :=
  e.cut₂_map (e.fiber.mul_nat_right f Y) p

theorem cut₂_pre_wr (f : Mor X X')
    (p : (T.prod J).pred (X' ⊗ₒ Y)) :
    e.cut₂ ((T.prod J).pre (f ▷ₐ Y) p) = (e.fiber.map f ▷ₐ (e.F.bundle Y).gen).pull (e.cut₂ p) :=
  e.cut₂_pre (e.fiber.mul_nat_right f Y) p

theorem cut₂_map_wl (g : Mor Y Y')
    (p : (T.prod J).pred (X ⊗ₒ Y)) :
    e.cut₂ ((T.prod J).map (X ◁ₐ g) p) = ((e.F.bundle X).gen ◁ₐ e.fiber.map g).push (e.cut₂ p) :=
  e.cut₂_map (e.fiber.mul_nat_left X g) p

theorem cut₂_pre_wl (g : Mor Y Y')
    (p : (T.prod J).pred (X ⊗ₒ Y')) :
    e.cut₂ ((T.prod J).pre (X ◁ₐ g) p) = ((e.F.bundle X).gen ◁ₐ e.fiber.map g).pull (e.cut₂ p) :=
  e.cut₂_pre (e.fiber.mul_nat_left X g) p

theorem cut₂_map_braid
    (p : (T.prod J).pred (X ⊗ₒ Y)) :
    e.cut₂ ((T.prod J).map (tBraid X Y).hom p) = (tBraid _ _).hom.push (e.cut₂ p) :=
  e.cut₂_map (e.fiber.braid X Y).symm p

theorem cut₂_pre_braid
    (p : (T.prod J).pred (Y ⊗ₒ X)) :
    e.cut₂ ((T.prod J).pre (tBraid X Y).hom p) = (tBraid _ _).hom.pull (e.cut₂ p) :=
  e.cut₂_pre (e.fiber.braid X Y).symm p

theorem mul_hom (X Y) :
    (e.mul X Y).hom =
      ((e.F.bundle X).tensor (e.F.bundle Y)).map (e.F.bundle (X ⊗ₒ Y)) (e.F.mul X Y).hom := by
  exact Mor.aid_seq _

theorem mul_inv (X Y) :
    (e.mul X Y).inv =
      (e.F.bundle (X ⊗ₒ Y)).map ((e.F.bundle X).tensor (e.F.bundle Y)) (e.F.mul X Y).inv := by
  exact Mor.seq_aid _

theorem d_mul_push (X Y) (U : ((e.F.bundle X).tensor (e.F.bundle Y)).Cut) :
    (e.F.bundle (X ⊗ₒ Y)).d ((e.mul X Y).hom.push U) =
      ((e.F.bundle X).tensor (e.F.bundle Y)).d U :=
  Bundle.Integral.d_retract ⟨_, (e.mul_hom X Y).symm⟩ ⟨_, (e.mul_inv X Y).symm⟩
    (e.mul X Y).hom_inv U

theorem d_cut₂_eq (p : (T.prod J).pred (X ⊗ₒ Y)) :
    ((e.F.bundle X).tensor (e.F.bundle Y)).d (e.cut₂ p) =
      (e.F.bundle (X ⊗ₒ Y)).d (e.cut p) := by
  rw [← e.d_mul_push, mul_push_cut₂]

theorem capacity_cut₂ [e.R.Coherent] (p : (T.prod J).pred (X ⊗ₒ Y)) (w : ℝ) :
    ((e.F.bundle X).tensor (e.F.bundle Y)).degree.capacity (e.cut₂ p) w =
      (e.F.bundle (X ⊗ₒ Y)).degree.capacity (e.cut p) w := by
  rw [← mul_push_cut₂]
  exact (Bundle.capacity_push (e.mul X Y).hom_monic (e.d_mul_push X Y) _ _).symm

end Realization

namespace Active

variable [ActiveAPI] [B.Valid] [T.Valid] {y : J} (e : T.Active y) [e.Valid]

theorem d_cut₂ (p : (T.prod J).pred (X ⊗ₒ Y)) :
    ((e.F.bundle X).tensor (e.F.bundle Y)).d (e.cut₂ p) = T.d y p := by
  rw [Realization.d_cut₂_eq, e.d_cut]

theorem clear₂_iff (p : (T.prod J).pred (X ⊗ₒ Y)) :
    ((e.F.bundle X).tensor (e.F.bundle Y)).Clear (e.cut₂ p) ↔ (T.const y).mem p := by
  rw [Bundle.Clear, Realization.d_cut₂_eq]
  exact e.clear_iff _

end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
