module

public import OAI.NumberTheory.Langlands.LForm.LShift
public import OAI.NumberTheory.Langlands.GenericTensor
public import OAI.NumberTheory.Langlands.TensorIsomorphisms
public import OAI.CategoryTheory.Langlands.LMap
import OAI.NumberTheory.Langlands.FBTensorStrict

/-!
# Tensor product of forms on local generic fibers
-/

@[expose] public section

noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u

variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]

variable {P P' Q Q' : FG C}

namespace LForm

variable {L : LForm P} {M : LForm Q}
variable {A A' B B' : FB C}

def tensorVia (a : L.Chart A) (b : M.Chart B) : LForm (P ⊗ₒ Q) :=
  ofIso (A ⊗ₒ B) (a.iso.tensor b.iso : IsoA (gen C A ⊗ₒ gen C B) _)

private theorem via_integral {L' : LForm P'} {M' : LForm Q'}
    (a : L.Chart A) (b : M.Chart B) (a' : L'.Chart A') (b' : M'.Chart B')
    {f : Mor P P'} {g : Mor Q Q'} (hf : L.Integral L' f) (hg : M.Integral M' g) :
    (tensorVia a b).Integral (tensorVia a' b') (f ⊗ₐ g) := by
  rw [tensorVia, tensorVia, (ofIsoChart ..).integral_iff (ofIsoChart ..)]
  refine ⟨hf.lift a a' ⊗ₐ hg.lift b b', ?_⟩
  change _ ≫ₐ (a'.iso.hom ⊗ₐ b'.iso.hom) = (a.iso.hom ⊗ₐ b.iso.hom) ≫ₐ _
  rw [gen_tensor, tMap_seq_tMap, tMap_seq_tMap, hf.gen_lift, hg.gen_lift]

private theorem via_le (a : L.Chart A) (b : M.Chart B)
    (a' : L.Chart A') (b' : M.Chart B') :
    tensorVia a b ≤ tensorVia a' b' := by
  rw [le_iff, ← tMap_aid]
  exact via_integral a b a' b' L.integral_aid M.integral_aid

def tensor (L : LForm P) (M : LForm Q) : LForm (P ⊗ₒ Q) :=
  tensorVia L.chart M.chart

def Chart.tensor (a : L.Chart A) (b : M.Chart B) : (L.tensor M).Chart (A ⊗ₒ B) :=
  ⟨(a.iso.tensor b.iso : IsoA (gen C A ⊗ₒ gen C B) _), by
    exact (via_le a b L.chart M.chart).antisymm (via_le _ _ _ _)⟩

theorem Chart.tensor_hom (a : L.Chart A) (b : M.Chart B) :
    (a.tensor b).iso.hom = a.iso.hom ⊗ₐ b.iso.hom := rfl

theorem tensor_ofIso (a : IsoA (gen C A) P) (b : IsoA (gen C B) Q) :
    (ofIso A a).tensor (ofIso B b) = ofIso (A ⊗ₒ B) (a.tensor b : IsoA (gen C A ⊗ₒ gen C B) _) :=
  ((ofIsoChart A a).tensor (ofIsoChart B b)).ok.symm

@[simp] theorem tensor_base (A B : FB C) :
    (base A).tensor (base B) = base (A ⊗ₒ B) := by
  rw [base, base, tensor_ofIso, IsoA.tensor_refl]; rfl

theorem Integral.tensor {L' : LForm P'} {M' : LForm Q'} {f : Mor P P'} {g : Mor Q Q'}
    (hf : L.Integral L' f) (hg : M.Integral M' g) :
    (L.tensor M).Integral (L'.tensor M') (f ⊗ₐ g) :=
  via_integral _ _ _ _ hf hg

theorem Integral.lift_tensor {L' : LForm P'} {M' : LForm Q'} {f : Mor P P'} {g : Mor Q Q'}
    (hf : L.Integral L' f) (hg : M.Integral M' g)
    (a : L.Chart A) (b : M.Chart B) (a' : L'.Chart A') (b' : M'.Chart B') :
    (hf.tensor hg).lift (a.tensor b) (a'.tensor b') =
      hf.lift a a' ⊗ₐ hg.lift b b' := by
  rw [Integral.lift_eq, gen_tensor, a.tensor_hom, a'.tensor_hom,
    tMap_seq_tMap, tMap_seq_tMap, hf.gen_lift, hg.gen_lift]

theorem tensor_mono {L' : LForm P} {M' : LForm Q} (h : L ≤ L') (g : M ≤ M') :
    L.tensor M ≤ L'.tensor M' := by
  rw [le_iff] at h g ⊢
  rw [← tMap_aid]
  exact h.tensor g

theorem tensor_reframe (L : LForm P) (M : LForm Q) (e : IsoA P P') (f : IsoA Q Q') :
    (L.reframe e).tensor (M.reframe f) = (L.tensor M).reframe (e.tensor f) :=
  ((reframe_eq_iff ..).mpr
    ⟨(L.integral_reframe e).tensor (M.integral_reframe f),
      (L.integral_reframe_inv e).tensor (M.integral_reframe_inv f)⟩).symm

end LForm

namespace FG

theorem tau_tensor (d : ℝ) (X Y : FG C) : tau d (X ⊗ₒ Y) = X ◁ₐ tau d Y := by
  change (gen C).map (tau d (rep X ⊗ₒ rep Y)) = _
  rw [FB.tau_tensor, gen_tensor, gen_tau, AF.map_aid]
  rfl

theorem tau_tensor_right (d : ℝ) (X Y : FG C) : tau d (X ⊗ₒ Y) = tau d X ▷ₐ Y := by
  change (gen C).map (tau d (rep X ⊗ₒ rep Y)) = _
  rw [FB.tau_tensor_right, gen_tensor, gen_tau, AF.map_aid]
  rfl

theorem tauIso_tensor (s t : ℝ) (X Y : FG C) :
    tauIso (s+t) (X ⊗ₒ Y) = (tauIso s X).tensor (tauIso t Y) := by
  apply IsoA.ext
  rw [tauIso_add, IsoA.trans_hom, IsoA.tensor_hom, ← wr_seq_wl]
  exact congrArg₂ Mor.seq
    ((tRight Y).map_tauIso (fun _ _ => (tau_tensor_right ..).symm) s).symm
    ((tLeft X).map_tauIso (fun _ _ => (tau_tensor ..).symm) t).symm

end FG

theorem LForm.tensor_shift (L : LForm P) (M : LForm Q) (s t : ℝ) :
    (L.shift s).tensor (M.shift t) = (L.tensor M).shift (s+t) := by
  rw [shift, shift, shift, tensor_reframe, FG.tauIso_tensor]
  rfl

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.LForm

open scoped Ac

universe u

variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]
variable {P Q R : FG C} (L : LForm P) (M : LForm Q) (N : LForm R)

omit [LocalCore C] [SemTensor C] [TailTensor C] in
private theorem compatible {L : LForm P} {M : LForm Q} {A B : FB C}
    (a : L.Chart A) (b : M.Chart B) (u : IsoA A B) (e : IsoA P Q)
    (h : (gen C).map u.hom ≫ₐ b.iso.hom = a.iso.hom ≫ₐ e.hom) :
    L.reframe e = M := by
  rw [reframe_eq_iff, a.integral_iff b, b.integral_iff a]
  exact ⟨⟨_,h⟩, u.inv,
    (IsoA.inv_natural (e := (gen C).iso u) (e' := e) h.symm).symm⟩

theorem tensor_assoc :
    ((L.tensor M).tensor N).reframe (tAssoc P Q R) = L.tensor (M.tensor N) :=
  compatible ((L.chart.tensor M.chart).tensor N.chart)
    (L.chart.tensor (M.chart.tensor N.chart)) (tAssoc _ _ _) _
    (tAssoc_nat L.chart.iso.hom M.chart.iso.hom N.chart.iso.hom).symm

theorem tensor_braid :
    (L.tensor M).reframe (tBraid P Q) = M.tensor L :=
  compatible (L.chart.tensor M.chart) (M.chart.tensor L.chart) (tBraid _ _) _
    (tBraid_nat L.chart.iso.hom M.chart.iso.hom).symm

theorem unit_tensor :
    ((base (tUnit (FB C))).tensor L).reframe (tLUnit P) = L :=
  compatible ((baseChart _).tensor L.chart) L.chart (tLUnit _) _
    (tLUnit_nat L.chart.iso.hom).symm

theorem tensor_unit :
    (L.tensor (base (tUnit (FB C)))).reframe (tRUnit P) = L :=
  compatible (L.chart.tensor (baseChart _)) L.chart (tRUnit _) _
    (tRUnit_nat L.chart.iso.hom).symm

end OAI.NumberTheory.Langlands.LForm

namespace OAI.NumberTheory.Langlands.LForm

open scoped Ac

universe u

variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]
variable {P Q R : FG C}

def tLeftMap (L : LForm P) : LMap (tLeft P) where
  exact := tLeft_exact P
  obj M := L.tensor M
  integral h := L.integral_aid.tensor h
  res := by
    intro _ _ M N f hf h
    refine res_of_strictMono (L.chart.tensor M.chart) (L.chart.tensor N.chart) _
      ((h.strictMono hf M.chart N.chart).tensor_left _) ?_
    change _ = _ ≫ₐ P ◁ₐ f
    rw [gen_tensor, Chart.tensor_hom, Chart.tensor_hom, tMap_seq_tMap, tMap_seq_tMap,
      h.integral.gen_lift, AF.map_aid, Mor.aid_seq, Mor.seq_aid]
  proj := by
    intro _ _ M N f hf h
    refine proj_of_strictEpi (L.chart.tensor M.chart) (L.chart.tensor N.chart) _
      ((h.strictEpi hf M.chart N.chart).tensor_left _) ?_
    change _ = _ ≫ₐ P ◁ₐ f
    rw [gen_tensor, Chart.tensor_hom, Chart.tensor_hom, tMap_seq_tMap, tMap_seq_tMap,
      h.integral.gen_lift, AF.map_aid, Mor.aid_seq, Mor.seq_aid]

def tRightMap (L : LForm P) : LMap (tRight P) where
  exact := tRight_exact P
  obj M := M.tensor L
  integral h := h.tensor L.integral_aid
  res := by
    intro _ _ M N f hf h
    refine res_of_strictMono (M.chart.tensor L.chart) (N.chart.tensor L.chart) _
      ((h.strictMono hf M.chart N.chart).tensor_right _) ?_
    change _ = _ ≫ₐ f ▷ₐ P
    rw [gen_tensor, Chart.tensor_hom, Chart.tensor_hom, tMap_seq_tMap, tMap_seq_tMap,
      h.integral.gen_lift, AF.map_aid, Mor.aid_seq, Mor.seq_aid]
  proj := by
    intro _ _ M N f hf h
    refine proj_of_strictEpi (M.chart.tensor L.chart) (N.chart.tensor L.chart) _
      ((h.strictEpi hf M.chart N.chart).tensor_right _) ?_
    change _ = _ ≫ₐ f ▷ₐ P
    rw [gen_tensor, Chart.tensor_hom, Chart.tensor_hom, tMap_seq_tMap, tMap_seq_tMap,
      h.integral.gen_lift, AF.map_aid, Mor.aid_seq, Mor.seq_aid]

theorem tensor_inf (L : LForm P) (M N : LForm Q) :
    L.tensor (M ⊓ N) = L.tensor M ⊓ L.tensor N :=
  (L.tLeftMap).inf M N

theorem tensor_sup (L : LForm P) (M N : LForm Q) :
    L.tensor (M ⊔ N) = L.tensor M ⊔ L.tensor N :=
  (L.tLeftMap).sup M N

theorem tensor_restrict (L : LForm P) (M : LForm Q) {f : Mor R Q} (hf : f.Monic) :
    L.tensor (M.restrict hf) = (L.tensor M).restrict ((tLeft_exact P).map_monic hf) :=
  (L.tLeftMap).restrict M hf

theorem tensor_project (L : LForm P) (M : LForm Q) {f : Mor Q R} (hf : f.Epic) :
    L.tensor (M.project hf) = (L.tensor M).project ((tLeft_exact P).map_epic hf) :=
  (L.tLeftMap).project M hf

theorem inf_tensor (L : LForm P) (M N : LForm Q) :
    (M ⊓ N).tensor L = M.tensor L ⊓ N.tensor L :=
  (L.tRightMap).inf M N

theorem sup_tensor (L : LForm P) (M N : LForm Q) :
    (M ⊔ N).tensor L = M.tensor L ⊔ N.tensor L :=
  (L.tRightMap).sup M N

theorem restrict_tensor (L : LForm P) (M : LForm Q) {f : Mor R Q} (hf : f.Monic) :
    (M.restrict hf).tensor L = (M.tensor L).restrict ((tRight_exact P).map_monic hf) :=
  (L.tRightMap).restrict M hf

theorem project_tensor (L : LForm P) (M : LForm Q) {f : Mor Q R} (hf : f.Epic) :
    (M.project hf).tensor L = (M.tensor L).project ((tRight_exact P).map_epic hf) :=
  (L.tRightMap).project M hf

end OAI.NumberTheory.Langlands.LForm
