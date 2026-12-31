module

public import OAI.NumberTheory.Langlands.Transverse.Finite
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.Transverse.Proof
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange
import OAI.NumberTheory.Langlands.TensorPP.PPPull
import OAI.NumberTheory.Langlands.OfCategoryRank
import OAI.NumberTheory.Langlands.RawPP.Length.LengthBipro

/-!
# P1 calculus:transverse (rank case; generic cuts)

* `transverse_rank`: rank case.
* `plan_generic`: tool for arithmetic bundle and formal bundle cases,
  giving estimates on generic cuts for fixed universal decomposition.
* `Splinter` is a decomposition and `row` its projection.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open CategoryTheory.Langlands

open scoped Ac

variable {B G : Ac.{0}} [Tensor B] [Tensor G] [Abel G] {X : B} {m : ℕ}

@[expose] public section

/-- Decomposition into m equal slices after amplification by C. -/
structure Splinter (X : B) (m : ℕ) where
  C : B
  S : B
  split : IsoA (X ⊗ₒ C) (bipro (fun _ : Fin m => S))

/-- Projection to the indicated slices. -/
def Splinter.row (p : Splinter X m) (I : Finset (Fin m)) :
    Mor (X ⊗ₒ p.C) (bipro (fun _ : I => p.S)) :=
  p.split.hom ≫ₐ bipro.lift (fun i => bipro.proj _ i.val)

/-- P1 eq. calculus:projectionbound with `r` rank, `x` rank of cut,
`y` rank of projection to slices I. -/
def Sharp (I : Finset (Fin m)) (r x y : ℝ) : Prop :=
  min (x/r) (I.card/m) - y/r ∈ Set.Icc 0 (Real.sqrt (x/r * (1-x/r) / m) / 2)

/-- Projection of U⊗C to slices I (in the generic category with
bundle functor F). -/
def Splinter.image (p : Splinter X m) (F : TFun B G)
    (I : Finset (Fin m)) (U : Sb (F X)) :
    Sb (F (bipro (fun _ : I => p.S))) :=
  (F.map (p.row I)).push ((F.mul X p.C).hom.push (U.tensor ⊤))

/-- The universal decomposition with free normalizer N. -/
def plan [QLinear B] (X N : B) (m : ℕ) : Splinter X m where
  C := battery X N m
  S := cell X N m
  split := scatter X N m

def charge (m : ℕ) (r : ℝ) := (m * r ^ (m-1))⁻¹

theorem charge_pos {r : ℝ} (hr : 0 < r) (hm : 0 < m) :
    0 < charge m r := by unfold charge; positivity

theorem plan_sizes [QLinear B] {ρ : B → ℝ}
    (hw : Weighting ρ) (hm : 0 < m) (hx : 0 < ρ X)
    {N : B} (hn : ρ N = charge m (ρ X)) :
    ρ (plan X N m).C = 1 ∧ ρ (plan X N m).S = ρ X / m := by
  have hb : ρ (battery X N m) = 1 := by
    rw [hw.battery_mass,hn,charge,mul_inv_cancel₀ (by positivity)]
  refine ⟨hb, ?_⟩
  change ρ (cell X N m) = _
  rw [hw.cell_share _ _ hm,hb,mul_one]

/-- Multiplicative length. -/
structure Sized (L : Length G ℝ) : Prop where
  unit : L (tUnit G) = 1
  mul (A B : G) : L (A ⊗ₒ B) = L A * L B

end

variable [TensorExact G] (F : TFun B G) {L : Length G ℝ}

abbrev cylinders : TensorPP F.toAF.pp.toRawPP :=
  (TensorPP.ofCategory _).pull F

theorem rect_id {Y : B} (U : Sb (F X)) (V : Sb (F Y)) :
    (cylinders F).rect U V = (F.mul X Y).hom.push (U.tensor V) := by
  rw [← TensorPP.ofCategory_rect]
  exact (TensorPP.ofCategory _).pull_rect F U V

omit [TensorExact G] in
theorem unit_size (h : Sized L) : L (F (tUnit _)) = 1 := by
  rw [← L.iso F.unit,h.unit]

omit [TensorExact G] in
public theorem Sized.weighting (h : Sized L) :
    Weighting (fun X => L (F X)) where
  nonneg X := L.nonneg _
  unit := unit_size F h
  mul X Y := by rw [← L.iso (F.mul X Y),h.mul]
  bip X Y := by
    have eq (Z) : (F.toAF.ppLength L) (⊤ : F.toAF.pp.pred Z) = L (F Z) := L.sb_top _
    simp only [← eq]; exact (F.toAF.ppLength L).top_bip X Y
  copies ι _ X := by
    have eq (Z) : (F.toAF.ppLength L) (⊤ : F.toAF.pp.pred Z) = L (F Z) := L.sb_top _
    simp only [← eq, (F.toAF.ppLength L).top_bipro, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]

theorem rect_size (h : Sized L) {Y : B} (U : Sb (F X)) (V : Sb (F Y)) :
    L.sb ((cylinders F).rect U V) = L.sb U * L.sb V := by
  rw [rect_id,L.sb_push_monic (F.mul _ _).hom_monic]
  change L.rk _ = _
  rw [L.rk_monic (U.incl_monic.tensor V.incl_monic),h.mul]

  rfl

theorem gen_eval (h : Sized L) :
    Eval (fun X => L (F X)) (cylinders F) (F.toAF.ppLength L) where
  mono := F.toAF.ppLength_mono _
  cyl Y _ U := by
    rw [← TensorPP.rect_top,← L.sb_top (F Y)]
    exact rect_size F h U _

public theorem Sharp.of_bounds {r x y : ℝ} (hr : 0 < r) {I : Finset (Fin m)}
    (h : r * (min (x/r) (I.card/m) - noise m (x/r)) ≤ y ∧ y ≤ r * min (x/r) (I.card/m)) :
    Sharp I r x y := by
  rw [mul_comm r _, ← le_div_iff₀ hr,mul_comm r _, ← div_le_iff₀ hr] at h
  exact ⟨sub_nonneg.mpr h.2, sub_le_comm.mp h.1⟩

attribute [local instance] finiteAPI

/-- The universal decomposition obeys the projection estimate on generic cuts
for any multiplicative length. -/
public theorem plan_generic [QLinear B] (h : Sized L) (hm : 0 < m)
    (hx : 0 < L (F X)) {N : B} (hn : L (F N) = charge m (L (F X))) :
    let p := plan X N m
    L (F p.C) = 1 ∧ L (F p.S) = L (F X) / m ∧
    ∀ I U, Sharp I (L (F X)) (L.sb U) (L.sb (p.image F I U)) := by
  intro p
  have hw := h.weighting F
  obtain ⟨hb,hs⟩ := plan_sizes hw hm hx hn
  refine ⟨hb, hs, fun I U => Sharp.of_bounds hx ?_⟩
  let θ := L.sb U / L (F X)
  have ha : 0 ≤ θ := div_nonneg (L.sb_nonneg _) hx.le
  have ha' : θ ≤ 1 := (div_le_one hx).mpr (L.sb_le _)
  have sc : scale (F.toAF.ppLength L) = 1 := (L.sb_top _).trans (unit_size F h)
  have hd : F.toAF.ppLength L U = scale (F.toAF.ppLength L) * (θ * L (F X)) := by
    rw [sc,one_mul,div_mul_cancel₀ _ hx.ne']; rfl
  have bal : Balanced (fun X => L (F X)) (cylinders F) (F.toAF.ppLength L)
      U (θ * L (F X)) 0 := by
    intro Y V
    rw [div_mul_cancel₀ _ hx.ne',zero_mul,add_zero]
    exact (rect_size F h V U).le
  have b := readout_bound hw (gen_eval F h) N hm
    (Subtype.val_injective (p := fun i => i ∈ I)) ha ha' hd bal
  change L (F (battery X N m)) = 1 at hb
  dsimp only at b
  rw [sc,hb,one_mul,mul_one,Fintype.card_coe] at b
  rw [Splinter.image,← rect_id,TensorPP.rect_top]
  exact b

/-- P1 calculus:transverse, rational abelian tensor category
with multiplicative rank. -/
public theorem transverse_rank [QLinear G]
    (L : Length G ℝ) (hmul : ∀ A B, L (A ⊗ₒ B) = L A * L B)
    (sizes : ∀ a : ℝ, 0 < a → ∃ N, L N = a)
    {X : G} (hx : 0 < L X) (hm : 0 < m) :
    ∃ p : Splinter X m, L p.C = 1 ∧ L p.S = L X / m ∧
    ∀ I (U : Sb X), Sharp I (L X) (L.sb U) (L.sb ((p.row I).push (U.tensor ⊤))) := by
  have h : Sized L := by
    refine ⟨mul_right_cancel₀ hx.ne' ?_, hmul⟩
    rw [← hmul,one_mul,L.iso (tLUnit _)]
  obtain ⟨N,hn⟩ := sizes _ (charge_pos hx hm)
  obtain ⟨a,b,c⟩ := plan_generic (.id G) (X := X) (N := N) h hm hx hn
  refine ⟨plan X N m, a, b, fun I U => ?_⟩
  have e := c I U
  rw [Splinter.image, show ((TFun.id G).mul X (plan X N m).C).hom = aid _ from rfl, Mor.aid_push] at e
  exact e

end OAI.NumberTheory.Langlands.Transverse
