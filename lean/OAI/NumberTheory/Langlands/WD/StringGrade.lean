module

public import OAI.NumberTheory.Langlands.WD.GradeOps
public import OAI.NumberTheory.Langlands.WD.StringOp
public import OAI.NumberTheory.Langlands.WD.ScaleN

/-!
# Grades of strings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (X : FRep k W) (hx : X.OpenKer) (m : ℕ)

open Function

theorem gen_mem_fil {j : ℤ} {i : ℕ} (hi : (m : ℤ) - 2*i ≤ j) (x : X) :
    gen X hx m i x ∈ (string X hx m).fil j := by
  rw [gen_eq]
  exact (string X hx m).mem_fil hi (by rw [N_string_pow]; rfl)

theorem string_mem_fil {j : ℤ} {x : string X hx m} :
    x ∈ (string X hx m).fil j ↔
      ∀ i : Fin (m+1), j < m - 2 * i.val → x i = 0 := by
  constructor
  · intro h i hi
    suffices (string X hx m).fil j ≤ LinearMap.ker (coord X hx m i).toLinearMap
      from this h
    refine (string X hx m).fil_le_iff.mpr fun a b hab y hy => ?_
    change ((string X hx m).N ^ b) y i = 0
    rcases lt_or_ge i.val b with hib | hib
    · exact N_pow_string_lt _ _ _ _ _ _ hib
    · let s : Fin (m+1) := ⟨i.val - b, by omega⟩
      rw [N_pow_string_at _ _ _ _ _ _ s (by dsimp [s]; omega)]
      exact (N_pow_string_eq_zero ..).mp hy s (by dsimp [s]; omega)
  · intro h
    rw [← sum_gen X hx m x]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : j < m - 2 * i.val
    · rw [h _ hi, map_zero]; exact zero_mem _
    · exact gen_mem_fil X hx m (le_of_not_gt hi) _

def grCoord (i : Fin (m+1)) :
    ((string X hx m).gr (m - 2 * i.val)).Hom (X.tateWeil i.val) :=
  (string X hx m).liftGr
    ((coord X hx m i).comp ((string X hx m).r.subtype _))
    fun _ h => (string_mem_fil ..).mp h i (by omega)

theorem grCoord_mk (i : Fin (m+1)) (x : (string X hx m).filRep (m - 2 * i.val)) :
    grCoord X hx m i ((string X hx m).mkGr _ x) = x.val i := rfl

theorem grCoord_bijective (i : Fin (m+1)) : Bijective (grCoord X hx m i) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x, rfl⟩ := (string X hx m).mkGr_surjective _ x
    rw [grCoord_mk, mkGr_eq_zero, string_mem_fil]
    intro h j hj
    by_cases he : j.val = i.val
    · exact Fin.ext he ▸ h
    · exact (string_mem_fil ..).mp x.property _ (by omega)
  · intro x
    refine ⟨(string X hx m).mkGr _ ⟨_, gen_mem_fil X hx m le_rfl x⟩, ?_⟩
    rw [grCoord_mk]
    exact (gen_apply X hx ..).trans (ite_eq_left rfl)

theorem gr_string (i : Fin (m+1)) :
    ((string X hx m).gr (m - 2 * i.val)).Iso (X.tateWeil i.val) :=
  ⟨(grCoord X hx m i).ofBijective (grCoord_bijective X hx m i)⟩

theorem gr_string_of_not {j : ℤ} (hj : ¬HasGrade m j) :
    ((string X hx m).gr j).Iso 0 := by
  rw [FRep.iso_zero_iff, dim_gr_eq_zero]
  apply le_antisymm _ ((string X hx m).filSub_mono (by omega))
  intro x h
  rw [mem_filSub, string_mem_fil] at h ⊢
  intro i hi
  exact h i (lt_of_le_of_ne (by omega) fun e => hj (hasGrade_iff.mpr ⟨i,e⟩))

theorem gr_string_ite (j : ℤ) :
    ((string X hx m).gr j).Iso (if HasGrade m j then X.tateWeil ((m-j)/2) else 0) := by
  split
  · rename_i hj
    obtain ⟨i, rfl⟩ := hasGrade_iff.mp hj
    rw [show ((m:ℤ) - (m - 2*i.val))/2 = i.val by omega]
    exact gr_string ..
  · exact gr_string_of_not _ _ _ ‹_›

theorem coinvFil_string_low {n : ℕ} (hn : n ≤ m) :
    (string X hx m).coinvFil n = ⊥ := by
  apply bot_unique
  rintro _ ⟨x, h, rfl⟩
  change (string X hx m).coinvProjection x = 0
  apply EquivLike.injective (coinvString X hx m)
  rw [coinvString_apply, map_zero]
  exact (N_pow_string_eq_zero ..).mp h 0 (by simpa)

theorem coinvFil_string_high {n : ℕ} (hn : m < n) :
    (string X hx m).coinvFil n = ⊤ :=
  coinvFil_eq_top _ (pow_eq_zero_of_le hn (N_string_pow ..))

def headKer : X.Hom ((string X hx m).kerPowRep (m+1)) :=
  (head X hx m).codRestrict _ (fun x => (mem_kerPow _).mpr (by rw [N_string_pow]; rfl))

@[simp] theorem headKer_val (x : X) :
    (headKer X hx m x).val = gen X hx m 0 x := rfl

def headTop : X.Hom ((string X hx m).top m) :=
  ((string X hx m).mkTop m).comp (headKer X hx m)

theorem dim_top_string : ((string X hx m).top m).dim = X.dim := by
  have h := ((string X hx m).ses_top m).dim
  unfold coinvFilRep at h
  rw [coinvFil_string_high _ _ _ (by omega), coinvFil_string_low _ _ _ le_rfl,
    (FRep.sub_top _).dim, (FRep.sub_bot _).dim, FRep.dim_zero, zero_add,
    (coinv_string X hx m).dim] at h
  exact h.symm

theorem headTop_bijective : Bijective (headTop X hx m) := by
  refine (headTop X hx m).bijective_of_injective_of_dim ?_ (dim_top_string ..).symm
  rw [injective_iff_map_eq_zero]
  intro x
  change (string X hx m).mkTop m (headKer X hx m x) = 0 → _
  rw [mkTop_eq_zero, headKer_val, string_mem_fil]
  intro h
  simpa only [gen_apply, Fin.val_zero, ite_eq_left] using h 0 (by simp)

theorem top_string : ((string X hx m).top m).Iso X :=
  FRep.Iso.symm ⟨(headTop X hx m).ofBijective (headTop_bijective ..)⟩

theorem top_string_of_ne {n : ℕ} (hn : n ≠ m) : ((string X hx m).top n).Iso 0 := by
  rw [FRep.iso_zero_iff, dim_top_eq_zero]
  rcases lt_or_gt_of_ne hn with h | h
  · rw [coinvFil_string_low _ _ _ h, coinvFil_string_low _ _ _ h.le]
  · rw [coinvFil_string_high _ _ _ h, coinvFil_string_high _ _ _ (by omega)]

theorem top_string_ite (n : ℕ) : ((string X hx m).top n).Iso (if n = m then X else 0) := by
  split
  · subst n; exact top_string ..
  · exact top_string_of_ne _ _ _ ‹_›


variable (D : WD k W)

theorem iso_string_zero (h : D.N = 0) : D.Iso (string D.r D.openKer 0) :=
  (show D.Iso (ofZero D.r D.openKer) from by
    rw [← D.eq_ofZero_of_N_eq_zero h]).trans (string_zero ..).symm

theorem top_of_N_eq_zero (h : D.N = 0) (n : ℕ) :
    (D.top n).Iso (if n = 0 then D.r else 0) :=
  ((D.iso_string_zero h).top n).trans (top_string_ite ..)

@[simp] theorem hasGrade_zero {j : ℤ} : HasGrade 0 j ↔ j = 0 := by unfold HasGrade; omega

theorem gr_of_N_eq_zero (h : D.N = 0) (j : ℤ) :
    (D.gr j).Iso (if j = 0 then D.r else 0) := by
  refine ((D.iso_string_zero h).gr j).trans ((gr_string_ite ..).trans ?_)
  by_cases hj : j = 0 <;> simp [hj]

section Model

theorem cl_model (n : ℕ) :
    (D.model n).cl = ∑ m ∈ Finset.range n, (string (D.top m) (D.openKer_top m) m).cl := by
  rw [model, cl_pi, ← Fin.sum_univ_eq_sum_range]

theorem top_model_ite (n m : ℕ) :
    ((D.model n).top m).Iso (if m < n then D.top m else 0) := by
  rw [← FRep.cl_eq_iff, ← Class.top_cl, cl_model, Class.top_sum]
  simp only [Class.top_cl]
  simp_rw [fun a => (top_string_ite (D.top a) (D.openKer_top a) a m).cl]
  simp only [apply_ite FRep.cl, FRep.cl_zero, Finset.sum_ite_eq, Finset.mem_range]

theorem top_model {n : ℕ} (hn : D.N ^ n = 0) (m : ℕ) :
    ((D.model n).top m).Iso (D.top m) := by
  refine (D.top_model_ite n m).trans ?_
  split
  · rfl
  · symm
    exact (D.top m).iso_zero_iff.mpr (D.N_pow_eq_zero_iff.mp hn m (by omega))

theorem gr_model {n : ℕ} (hn : D.N ^ n = 0) (j : ℤ) :
    ((D.model n).gr j).Iso (D.gr j) :=
  (iso_top_iff_iso_gr ..).mp (D.top_model hn) j

theorem dim_model {n : ℕ} (hn : D.N ^ n = 0) :
    (D.model n).r.dim = D.r.dim :=
  dim_of_top fun m => (D.top_model hn m).dim

private theorem model_grow {n b : ℕ} (hn : D.N ^ n = 0) (hb : n ≤ b) :
    (D.model n).Iso (D.model b) := by
  rw [← cl_eq_iff, cl_model, cl_model]
  refine Finset.sum_subset (Finset.range_mono hb) fun m _ hm => ?_
  rw [Finset.mem_range, not_lt] at hm
  rw [← cl_zero, cl_eq_iff, iso_zero_iff, dim_string, D.N_pow_eq_zero_iff.mp hn m hm, mul_zero]

theorem iso_model {n b : ℕ} (hn : D.N ^ n = 0) (hb : D.N ^ b = 0) :
    (D.model n).Iso (D.model b) := by
  rcases le_total n b with h | h
  · exact D.model_grow hn h
  · exact (D.model_grow hb h).symm

variable {D} {E : WD k W}

theorem iso_model_of_top (h : ∀ m, (D.top m).Iso (E.top m)) (n : ℕ) :
    (D.model n).Iso (E.model n) :=
  Iso.pi fun i => (h i.val).string ..

theorem Iso.model (h : D.Iso E) (n : ℕ) : (D.model n).Iso (E.model n) :=
  iso_model_of_top h.top _

end Model

end OAI.NumberTheory.Langlands.WD
