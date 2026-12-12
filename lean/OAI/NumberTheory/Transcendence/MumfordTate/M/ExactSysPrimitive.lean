module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSystemSpec
public import OAI.NumberTheory.Transcendence.Geo.Kahler.PolarAPI
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysFacts
import OAI.NumberTheory.Transcendence.Geo.Gauge.Ordinary
import OAI.NumberTheory.Transcendence.Groups.VecDescent
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Primitive subobjects

* To test primitiveness one can use a single hyperplane class; this also
  pins down the interpretation of the definition.
* Primitive cohomology is stable under gauges, by naturality of the
  cup product.
* So it gives a subobject.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement

open AlgebraicGeometry CategoryTheory Cell Betti PSpace Deep Groups

local notation "s" => algebraMap ℚ ℂ
local notation "pt" => Sp.pt s
local notation "Z" τ:arg => cohom ℚ (SFT.pt (rel τ (Sp ℚ)) pt) 2

variable {ι : Type} [Finite ι] {z : Z ι}

/-- Hyperplane class up to normalization. -/
def Spans (z : Z ι) : Prop := ∀ y, ∃ a : ℚ, a • z = y

lemma exists_spanning (rk : ProjectiveRanks) : ∃ z : Z ι, Spans z := by
  have := (rk pt).finite ι 2
  exact finrank_le_one_iff.mp ((rk pt).finrank ι 2 |>.trans_le (by split <;> decide))

lemma line_rank (rk : ProjectiveRanks) :
    Module.finrank ℚ (Z (Fin 2)) = 1 := by
  rw [(rk pt).finrank]
  norm_num

/-- Test spanning by restriction to any coordinate line. -/
lemma spans_line_iff (rk : ProjectiveRanks) (l : Fin 2 ↪ ι) :
    Spans z ↔ Spans (pullH ℚ ((relEmb (Sp ℚ) l).an pt) 2 z) := by
  have h := (rk pt).bijective l 2 (by simp)
  constructor
  · intro hz y
    obtain ⟨w,rfl⟩ := h.surjective y
    obtain ⟨a,rfl⟩ := hz w
    exact ⟨a, (map_smul ..).symm⟩
  · intro hp w
    obtain ⟨a,ha⟩ := hp (pullH ℚ ((relEmb (Sp ℚ) l).an pt) 2 w)
    exact ⟨a, h.injective (by rw [map_smul, ha])⟩

lemma no_line (rk : ProjectiveRanks) (hl : IsEmpty (Fin 2 ↪ ι)) :
    Subsingleton (Z ι) := by
  cases nonempty_fintype ι
  apply (rk pt).subsingleton 2
  rintro ⟨_,_,h⟩
  rw [Nat.card_eq_fintype_card] at h
  exact (Function.Embedding.nonempty_of_card_le (α := Fin 2) (β := ι)
    (by rw [Fintype.card_fin]; omega)).elim hl.false

lemma Spans.extended [HBFinite] (hz : Spans z) (rk : ProjectiveRanks)
    (w : cohom ℂ ((rel ι (Sp ℚ)).pt pt) 2) :
    ∃ a : ℂ, a • extendH ℚ ℂ _ 2 z = w := by
  obtain ⟨a,y,rfl⟩ := (rk pt).exists_rat 2 w
  obtain ⟨b,rfl⟩ := hz y
  exact ⟨a * s b,by rw [mul_smul, IsScalarTower.algebraMap_smul, map_smul]⟩

variable {A : SchFT ℚ} (e : A ⟶ rel ι (Sp ℚ)) {d : ℕ}

lemma Spans.primitive_iff (hz : Spans z) (x : cohom ℚ (A.pt pt) d) :
    Primitive e x ↔ cupH rfl (pullH ℚ (e.an pt) 2 z) x = 0 := by
  refine ⟨fun h => h z,fun h y => ?_⟩
  obtain ⟨a,rfl⟩ := hz y
  rw [map_smul,map_smul,LinearMap.smul_apply,h,smul_zero]

variable {n : Type} [Fintype n]

/-- Betti coordinates to singular cohomology. -/
def HBQ {i : ℤ} (r : (single A).Frames s i n) : (n → ℚ) →ₗ[ℚ] cohom ℚ (A.pt pt) i :=
  (singleB pt ℚ i A).toLinearMap.comp r.b.equivFun.symm.toLinearMap

def HBC {i : ℤ} (r : (single A).Frames s i n) : (n → ℂ) →ₗ[ℂ] cohom ℂ (A.pt pt) i :=
  (singleB pt ℂ i A).toLinearMap.comp r.B

lemma HBC_vecMap {i : ℤ} (r : (single A).Frames s i n) (x) :
    HBC r (vecMap s x) = extendH ℚ ℂ _ i (HBQ r x) := by
  simp only [HBC,HBQ,LinearMap.comp_apply,LinearEquiv.coe_coe,
    Frames.B_vecMap,singleB_castB]

variable (r : (single A).Frames s d n)

/-- Primitive subspaces computed over ℚ resp. ℂ. -/
def kernQ (z : Z ι) : Submodule ℚ (n → ℚ) :=
  LinearMap.ker ((cupH rfl (pullH ℚ (e.an pt) 2 z)).comp (HBQ r))

def kernC (z : Z ι) : Submodule ℂ (n → ℂ) :=
  LinearMap.ker ((cupH rfl (pullH ℂ (e.an pt) 2 (extendH ℚ ℂ _ 2 z))).comp (HBC r))

lemma mem_kernQ (hz : Spans z) (x) :
    x ∈ kernQ e r z ↔ Primitive e (HBQ r x) :=
  (hz.primitive_iff ..).symm

section
variable [HBFinite]

lemma vecSpan_kern (z : Z ι) : vecSpan s (kernQ e r z) = kernC e r z := by
  let g := (isBaseChange_extendH_pt ℚ ℂ A pt (2+d)).isBC
  apply (isBC_vecMap s).spanMap_ker (g := g.linearMap) g
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, HBC_vecMap, ← extendH_pullH, ← extendH_cupH]
  rfl

lemma mem_kernC (rk : ProjectiveRanks) (hz : Spans z) (x) :
    x ∈ kernC e r z ↔ ∀ w, cupH rfl (pullH ℂ (e.an pt) 2 w) (HBC r x) = 0 := by
  refine ⟨fun h w => ?_,fun h => h _⟩
  obtain ⟨a,rfl⟩ := hz.extended rk w
  rw [map_smul, map_smul, LinearMap.smul_apply, show cupH _ _ _ = 0 from h, smul_zero]

variable [DecidableEq n]

open Matrix

lemma B_mulVec {m : Type} [Fintype m] {C D : Cell (SchFT ℚ)} {i j : ℤ}
    (u : C.Frames s i n) (v : D.Frames s j m)
    (f : C.HB pt ℂ i →ₗ[ℂ] D.HB pt ℂ j) (x : n → ℂ) :
    v.B ((LinearMap.toMatrix u.bcBasis v.bcBasis f) *ᵥ x) = f (u.B x) := by
  obtain ⟨y,rfl⟩ := u.bcBasis.equivFun.surjective x
  rw [Frames.B_eq, Frames.B_eq,
    show _ *ᵥ u.bcBasis.equivFun y = v.bcBasis.equivFun (f y)
      from LinearMap.toMatrix_mulVec_repr u.bcBasis v.bcBasis f y,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

private lemma HBC_T (g : Gauge s) (x) :
    HBC r ((((single A).gsys s d r.b).T g).val *ᵥ x) =
      g.ordinary A d (HBC r x) := by
  change singleB _ _ _ _ (r.B (g.matrix (single A) d r.b *ᵥ x)) =
    g.ordinary A d (singleB _ _ _ _ (r.B x))
  rw [← g.matrix_actB, g.ordinary_singleB]
  exact congrArg _ (B_mulVec r r _ x)

lemma kern_is_sub (rk : ProjectiveRanks) (hz : Spans z) :
    ((single A).gsys s d r.b).IsSub (kernC e r z) where
  defined := by rw [← vecSpan_kern]; exact definedOver_vecSpan _
  defined_dR := GSys.defined_top _
  stable g := by
    intro x hx
    rw [mem_kernC e r rk hz] at hx ⊢
    intro w
    obtain ⟨w,rfl⟩ := (g.bijective_ordinary ..).surjective w
    rw [HBC_T, ← g.ordinary_pull, ← g.ordinary_cup, hx, map_zero]

end

/-- Primitive subobject in realized systems; all twists. -/
lemma primitive_sub [DecidableEq n] [RealizationKit] (pp : PP) [SysFacts pp]
    (rk : ProjectiveRanks) (hz : Spans z) :
    ∃ (m : FI) (U : Sys ⊥ m) (f : Matrix n m ℚ),
      (f.map s).mulVecLin.range = kernC e r z ∧
      ∀ t, PrimitiveMap pp (U.tateTwist tateSys t) e d r t f := by
  obtain ⟨m,U,f,hf,hi,hr⟩ :=
    ((kern_is_sub e r rk hz).of_reads (r.reads_sys pp bot_le .rat)).exists_mono
  obtain ⟨f,rfl⟩ := isRationalPoint_matrix_iff_range.mp hf.rat
  refine ⟨m,U,f,hr,fun t => ⟨hf.tateTwist _ _,hi,fun x => ?_⟩⟩
  have : f.mulVecLin.range = kernQ e r z :=
    vecSpan_injective s (by rw [vecSpan_range, hr, vecSpan_kern])
  change x ∈ f.mulVecLin.range ↔ _
  rw [this]
  exact mem_kernQ e r hz x

end OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement
