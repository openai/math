module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block.Price
public import OAI.CategoryTheory.Langlands.TensorScaling
public import OAI.NumberTheory.Langlands.AF.Scales.ScalesScore
public import OAI.NumberTheory.Langlands.RankHom.NormalizedMap

/-!
# Maps paying at least the same earnings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open CategoryTheory.Langlands

section
variable {L M N : Type*}
  [CompleteLattice L] [Ranked L]
  [CompleteLattice M] [Ranked M]
  [CompleteLattice N] [Ranked N]

structure Up (f : RankHom L M) (d : L → ℝ) (g : M → ℝ) : Prop where
  reg : ∃ c, Regular d c
  reg' : ∃ c, Regular g c
  le (x) : f.scale * d x ≤ g (f x)
  top : f.scale * d ⊤ = g ⊤

namespace Up

variable {d : L → ℝ} {g : M → ℝ} {i : N → ℝ}
    {f : RankHom L M} {j : RankHom M N}

lemma trans (h : Up f d g) (k : Up j g i) : Up (j.comp f) d i where
  reg := h.reg
  reg' := k.reg'
  le x := by
    rw [RankHom.comp_scale,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (h.le x) j.scale_nonneg).trans (k.le _)
  top := by rw [RankHom.comp_scale,mul_assoc,h.top,k.top]

variable [CutOK L] [CutOK M]

lemma center (h : Up f d g) (a : ℝ) : Up f (center d a) (center g a) where
  reg := ⟨_,h.reg.choose_spec.center a⟩
  reg' := ⟨_,h.reg'.choose_spec.center a⟩
  le x := by
    unfold Obstruction.center; rw [RankHom.rk_apply]
    linarith only [h.le x]
  top := by
    unfold Obstruction.center; rw [mul_add,h.top,f.rk_top_scale]
    ring


lemma collect_le (h : Up f d g) {X : Score L} (hx : X.L1) :
    f.scale * collect d X ≤ collect g (f.mapScore X) := by
  refine ((h.reg.choose_spec.ticket hx).mul _).le
    (h.reg'.choose_spec.ticket (hx.mapScore f)) h.top (fun t => ?_)
  rw [RankHom.ge_mapScore]
  exact h.le _

lemma gross_le (h : Up f d g) (hp : 0 < f.scale) {X : Score L} (hx : X.L1) :
    gross d X ≤ gross g (f.mapScore X) := by
  rw [gross,gross,f.rk_top_scale, ← mul_div_mul_left _ _ hp.ne']
  exact div_le_div_of_nonneg_right (h.collect_le hx)
    (mul_nonneg hp.le (rk_nonneg _))

lemma earn_le (h : Up f d g) (hp : 0 < f.scale) {X : Score L} (hx : X.L1)
    (F : Score L) :
    earn d F X ≤ earn g (f.mapScore F) (f.mapScore X) := by
  rw [earn,earn,f.nd2_mapScore hp]
  exact sub_le_sub_right (h.gross_le hp hx) _


end Up
end

open scoped Ac

section
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]

abbrev pre (Y X : D) := (tLeft_scales Y).rankHom X
abbrev post (Y X : D) := (tRight_scales Y).rankHom X

lemma post_eq (Y X : D) :
    post Y X = (tBraid Y X).rankHom.comp (pre Y X) := by
  refine RankHom.ext (fun U => ?_) (by simp [pre,post])
  symm
  change (tBraid Y X).hom.push ((tLeft Y).sub U) = (tRight Y).sub U
  rw [AF.sub, ← Mor.range_seq]
  change (Y ◁ₐ U.incl ≫ₐ (tBraid Y X).hom).range = (U.incl ▷ₐ Y).range
  -- Braid naturality and surjectivity on images.
  rw [tBraid_nat, (tBraid ..).hom_epic.range_seq]

end

namespace Block.Fair

open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {I K : Type} [Fintype I] [Fintype K]
    {X : Block W f I} {Y : Block W f K}
    {R : ℝ} {d : I → M → ℝ} {g : K → M → ℝ}

lemma fee_wire {σ} (h : X.Fair d R) (e : X.Wire Y σ) (hd : ∀ i, d i = g (σ i)) :
    Up e.out.rankHom (X.fees d R) (Y.fees g R) where
  reg := ⟨_,h.regular⟩
  reg' := ⟨_,(h.move e hd).regular⟩
  le x := by rw [IsoA.rankHom_apply, h.fees_wire e hd, IsoA.scale_rankHom, one_mul]
  top := by rw [IsoA.scale_rankHom,one_mul, ← h.fees_wire e hd,map_top]


variable [TensorExact C]

lemma raw_wire {σ} (h : X.Fair d R) (e : X.Wire Y σ) (hd : ∀ i, d i = g (σ i)) :
    Up e.out.rankHom (X.price d R) (Y.price g R) where
  reg := ⟨_,h.priceReg⟩
  reg' := ⟨_,(h.move e hd).priceReg⟩
  le x := by rw [IsoA.rankHom_apply, h.price_wire e hd, IsoA.scale_rankHom, one_mul]
  top := by rw [IsoA.scale_rankHom,one_mul, ← h.price_wire e hd,map_top]

variable [TensorMeasured D]

lemma fee_pre (h : X.Fair d R) (Z : Stage f) :
    Up (pre Z.out X.out) (X.fees d R) ((X.pad Z).fees d R) :=
  ⟨⟨_,h.regular⟩,⟨_,(h.pad Z).regular⟩,(h.fees_pad Z).le,(h.fees_pad Z).top⟩

lemma raw_pre (h : X.Fair d R) (Z : Stage f) :
    Up (pre Z.out X.out) (X.price d R) ((X.pad Z).price d R) :=
  ⟨⟨_,h.priceReg⟩,⟨_,(h.pad Z).priceReg⟩,(h.price_pad Z).le,(h.price_pad Z).top⟩

lemma fee_post (h : X.Fair d R) (Z : Stage f) :
    Up (post Z.out X.out) (X.fees d R) ((X.right Z).fees d R) := by
  rw [post_eq]
  exact (h.fee_pre Z).trans ((h.pad Z).fee_wire (X.braid Z) (fun _ => rfl))


lemma raw_post (h : X.Fair d R) (Z : Stage f) :
    Up (post Z.out X.out) (X.price d R) ((X.right Z).price d R) := by
  rw [post_eq]
  exact (h.raw_pre Z).trans ((h.pad Z).raw_wire (X.braid Z) (fun _ => rfl))

end Block.Fair

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
