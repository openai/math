module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Operations on slots
-/

public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Side

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  (s : Side)

@[simp] theorem mass_zero : s.mass (0 : Profile G) = 0 := by
  cases s <;> simp

@[simp] theorem mass_add (f g : Profile G) :
    s.mass (f + g) = s.mass f + s.mass g := by
  cases s <;> simp

@[simp] theorem mass_smul (c : ℝ≥0) (f : Profile G) :
    s.mass (c • f) = c * s.mass f := by
  cases s <;> simp

@[simp] theorem mass_sum {ι : Type*} (t : Finset ι) (f : ι → Profile G) :
    s.mass (∑ i ∈ t, f i) = ∑ i ∈ t, s.mass (f i) := by
  classical
  induction t using Finset.induction_on <;> simp [*]

open TimeGroup

theorem mass_mono {f g : Profile G} (h : f.toFun ≤ᵐ[kappa G] g.toFun) :
    s.mass f ≤ s.mass g := by
  cases s
  · exact integral_mono_ae f.integrable g.integrable h
  · simp only [mass_high, Profile.moment_eq_mass_weight]
    apply integral_mono_ae (Profile.integrable _) (Profile.integrable _)
    filter_upwards [h] with z hz
    simp only [Profile.weight_apply]
    exact mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le

theorem mass_congr {f g : Profile G} (h : f.toFun =ᵐ[kappa G] g.toFun) :
    s.mass f = s.mass g :=
  le_antisymm (s.mass_mono h.le) (s.mass_mono h.ge)

theorem mass_eq_zero_iff (f : Profile G) :
    s.mass f = 0 ↔ f.toFun =ᵐ[kappa G] 0 := by
  cases s
  · exact f.mass_eq_zero_iff
  · rw [mass_high, Profile.moment_eq_mass_weight, Profile.mass_eq_zero_iff]
    simp [EventuallyEq]

end Side

variable {K : Sky}

namespace Shape
variable {X Y : Shape K}

theorem Starts.mass (h : Y.Starts X) (e : Y.side = X.side) : Y.mass ≤ X.mass := by
  rw [Shape.mass, Shape.mass, e]; exact X.side.mass_mono h

theorem Starts.otherMass (h : Y.Starts X) (e : Y.side = X.side) :
    Y.otherMass ≤ X.otherMass := by
  rw [Shape.otherMass, Shape.otherMass, e]; exact X.side.flip.mass_mono h

theorem InBand.starts {a b : ℝ} (h : X.InBand a b) (m : Y.Starts X) :
    Y.InBand a b :=
  (h.and m).mono fun z ⟨h, m⟩ hy => h (((Y.thick.nonneg z).lt_of_ne hy.symm).trans_le m).ne'

theorem Short.starts (h : X.Short) (m : Y.Starts X) : Y.Short := by
  obtain ⟨a, ha⟩ := h; exact ⟨a, ha.starts m⟩

namespace Partition
variable {ι : Type*} [Fintype ι] {U : ι → Shape K} (m : X.Partition U)
include m

theorem thick_sum : X.thick.toFun =ᵐ[K.κ] (∑ i, (U i).thick).toFun := by
  filter_upwards [m.ae] with z hz
  simpa

theorem mass_eq : X.mass = ∑ i, (U i).mass := by
  unfold Shape.mass
  rw [X.side.mass_congr m.thick_sum, Side.mass_sum]
  simp only [m.side]

theorem otherMass_eq : X.otherMass = ∑ i, (U i).otherMass := by
  unfold Shape.otherMass
  rw [X.side.flip.mass_congr m.thick_sum, Side.mass_sum]
  simp only [m.side]

theorem weights_sum (h : 0 < X.mass) : ∑ i, X.weights U i = 1 := by
  unfold weights
  rw [← Finset.sum_div, ← m.mass_eq, div_self h.ne']

theorem mass_mul_weight (i : ι) : X.mass * X.weights U i = (U i).mass := by
  unfold weights
  rcases X.mass_nonneg.eq_or_lt with h|h
  · rw [← h, zero_mul]
    exact le_antisymm (U i).mass_nonneg (((m.mask i).starts.mass (m.side i)).trans h.ge)
  · exact mul_div_cancel₀ _ h.ne'

theorem apart : Pairwise fun i j => (U i).Apart (U j) := by
  classical
  intro i j hij
  filter_upwards [m.mask i, m.ae] with z hi he
  refine or_iff_not_imp_left.mpr fun h => ?_
  have le : (U i).thick z + (U j).thick z ≤ ∑ k, (U k).thick z := by
    simpa [hij] using Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i,j} : Finset ι))
      (fun k _ _ => (U k).thick.nonneg z)
  rw [hi h, ← he] at le
  exact le_antisymm (by linarith) ((U j).thick.nonneg z)

end Partition

theorem partition_of_apart {ι : Type*} [Fintype ι] {U : ι → Shape K}
    (hs : ∀ i, (U i).side = X.side) (ha : Pairwise fun i j => (U i).Apart (U j))
    (he : ∀ᵐ z ∂K.κ, X.thick z = ∑ i, (U i).thick z) :
    X.Partition U := by
  refine ⟨hs, fun i => ?_, he⟩
  have hh (j) : ∀ᵐ z ∂K.κ, j ≠ i → (U j).thick z = 0 ∨ (U i).thick z = 0 :=
    ae_all_iff.mpr fun h => ha h
  filter_upwards [ae_all_iff.mpr hh, he] with z hz he hi
  rw [he, Finset.sum_eq_single i (fun j _ hj => (hz j hj).resolve_right hi) (by simp)]

end Shape

@[simp] theorem Side.side_join (s : Side) {ι : Type*} [Fintype ι] (U : ι → Shape K) :
    (s.join U).side = s := rfl

@[simp] theorem Side.thick_join (s : Side) {ι : Type*} [Fintype ι] (U : ι → Shape K) :
    (s.join U).thick = ∑ i, (U i).thick := rfl

theorem Side.partition_join (s : Side) {ι : Type*} [Fintype ι] {U : ι → Shape K}
    (hs : ∀ i, (U i).side = s) (ha : Pairwise fun i j => (U i).Apart (U j)) :
    (s.join U).Partition U :=
  Shape.partition_of_apart hs ha (ae_of_all _ (by simp))

namespace Surface

variable {S : Static} (F : Surface K S)
  {X Y Z : Shape K} {A : Alphabet}

theorem len_nonneg (w : (F.slot X).Cut A) : 0 ≤ F.len w :=
  mul_nonneg X.mass_nonneg (rk_nonneg _)

theorem len_mono {u v : (F.slot X).Cut A} (h : u ≤ v) : F.len u ≤ F.len v :=
  mul_le_mul_of_nonneg_left (rk_mono h) X.mass_nonneg

@[simp] theorem len_bot : F.len (⊥ : (F.slot X).Cut A) = 0 := by simp [len]

theorem len_mod (u v : (F.slot X).Cut A) :
    F.len (u ⊔ v) + F.len (u ⊓ v) = F.len u + F.len v := by
  simp only [len, ← mul_add, rk_sup_add_rk_inf]

namespace SlotLaw

variable {F} (hf : F.SlotLaw)
include hf

theorem mul_slot_rank (X : Shape K) : X.mass * (F.slot X).rank = X.mass := by
  rcases X.mass_nonneg.eq_or_lt with h|h
  · rw [← h, zero_mul]
  · rw [(hf.slot_rank X).mpr h, mul_one]

theorem len_top : F.len (⊤ : (F.slot X).Cut A) = X.mass := by
  simpa [len] using hf.mul_slot_rank X

theorem len_reduce (X) (x : F.board.Cut A) :
    F.len ((F.reduce X).cut x) = X.mass * rk x := by
  rw [len, hf.rk_reduce, ← mul_assoc, hf.mul_slot_rank]

theorem len_into (m : Y.Starts X) (e : Y.side = X.side) (w : (F.slot Y).Cut A) :
    F.len (F.into m w) = F.len w := by
  rw [hf.len_eq, hf.len_eq, e]
  exact X.side.mass_congr (hf.occ_into m w)

theorem mod_reduce (X) : (F.reduce X).Mod := by
  intro A u v
  simp only [Beam.lip_apply, hf.rk_reduce, ← mul_add, rk_sup_add_rk_inf]

theorem eq_of_len {u v : (F.slot X).Cut A} (h : u ≤ v) (e : F.len v ≤ F.len u) :
    u = v := by
  rcases (F.slot X).rank_spec with h0|h1
  · rw [(F.slot X).trivial_cut h0 u, (F.slot X).trivial_cut h0 v]
  · exact eq_of_le_of_rk_ge h ((mul_le_mul_iff_right₀ ((hf.slot_rank _).mp h1)).mp e)

theorem occ_bot : ∀ᵐ z ∂K.κ, F.occ (⊥ : (F.slot X).Cut A) z = 0 := by
  simpa using hf.occ_reduce X (⊥ : F.board.Cut A)

theorem occ_top : ∀ᵐ z ∂K.κ, F.occ (⊤ : (F.slot X).Cut A) z = X.thick z := by
  simpa [hf.board_rank] using hf.occ_reduce X (⊤ : F.board.Cut A)

theorem occ_le (w : (F.slot X).Cut A) : ∀ᵐ z ∂K.κ, F.occ w z ≤ X.thick z := by
  filter_upwards [hf.occ_mono (le_top (a := w)), hf.occ_top (A := A) (X := X)]
    with z hi he using hi.trans he.le

theorem into_bot (m : Y.Starts X) : F.into m (⊥ : (F.slot Y).Cut A) = ⊥ :=
  bot_unique ((hf.into_le ..).mpr bot_le)

theorem into_le_into (m : Y.Starts X) (u v : (F.slot Y).Cut A) :
    F.into m u ≤ F.into m v ↔ u ≤ v := by rw [hf.into_le, hf.crop_into]

theorem into_mono (m : Y.Starts X) : Monotone (F.into m (A := A)) :=
  fun _ _ h => (hf.into_le_into m ..).mpr h

theorem into_inj (m : Y.Starts X) : Function.Injective (F.into m (A := A)) :=
  Function.LeftInverse.injective (hf.crop_into m)

theorem into_refl (w : (F.slot X).Cut A) : F.into (.refl X) w = w := by
  simpa [hf.crop_refl] using hf.crop_into (.refl X) w

theorem into_trans (m : Z.Starts Y) (n : Y.Starts X) (w : (F.slot Z).Cut A) :
    F.into (m.trans n) w = F.into n (F.into m w) := by
  apply eq_of_forall_ge_iff
  intro v
  rw [hf.into_le, hf.into_le, hf.into_le, hf.crop_trans m n, Beam.cut_comp]

theorem crop_inf (m : Y.Starts X) (u v : (F.slot X).Cut A) :
    (F.crop m).cut (u ⊓ v) = (F.crop m).cut u ⊓ (F.crop m).cut v :=
  GaloisConnection.u_inf (hf.into_le m)

theorem into_sup (m : Y.Starts X) (u v : (F.slot Y).Cut A) :
    F.into m (u ⊔ v) = F.into m u ⊔ F.into m v :=
  GaloisConnection.l_sup (hf.into_le m)

theorem inf_into (m : Y.Starts X) (w : (F.slot X).Cut A) (u : (F.slot Y).Cut A) :
    w ⊓ F.into m u = F.into m ((F.crop m).cut w ⊓ u) := by
  calc
    _ = F.into m ((F.crop m).cut (w ⊓ F.into m u)) := by
      rw [hf.into_crop, inf_of_le_right (inf_le_right.trans (hf.into_mono m le_top))]
    _ = _ := by rw [hf.crop_inf, hf.crop_into]

theorem into_inf (m : Y.Starts X) (u v : (F.slot Y).Cut A) :
    F.into m (u ⊓ v) = F.into m u ⊓ F.into m v := by
  rw [hf.inf_into, hf.crop_into]

theorem len_crop (m : Y.Starts X) (e : Y.side = X.side) (w : (F.slot X).Cut A) :
    F.len ((F.crop m).cut w) = F.len (F.into m ⊤ ⊓ w) := by
  rw [← hf.into_crop, hf.len_into m e]

theorem len_crop_sub_le (m : Y.Starts X) (e : Y.side = X.side)
    {u v : (F.slot X).Cut A} (h : u ≤ v) :
    F.len ((F.crop m).cut v) - F.len ((F.crop m).cut u) ≤ F.len v - F.len u := by
  rw [hf.len_crop m e, hf.len_crop m e]
  let t : (F.slot X).Cut A := F.into m ⊤
  have := F.len_mono (show t ⊔ u ≤ t ⊔ v from sup_le_sup_left h _)
  linarith [F.len_mod t u, F.len_mod t v]

theorem crop_into_of_apart (m : Y.Starts X) (n : Z.Starts X) (ha : Y.Apart Z)
    (w : (F.slot Z).Cut A) : (F.crop m).cut (F.into n w) = ⊥ := by
  apply Eq.symm
  apply hf.eq_of_len bot_le
  rw [len_bot, hf.len_eq]
  apply le_of_eq
  apply (Y.side.mass_eq_zero_iff _).mpr
  let u := (F.crop m).cut (F.into n w)
  have le : F.into m u ≤ F.into n w := (hf.into_le ..).mpr le_rfl
  filter_upwards [hf.occ_le u, hf.occ_le w, hf.occ_into m u, hf.occ_into n w,
    hf.occ_mono le, ha] with z hy hz e f h ha
  refine le_antisymm (show F.occ u z ≤ 0 from ?_) ((F.occ u).nonneg z)
  rcases ha with h₀|h₀
  · exact hy.trans h₀.le
  · exact ((e.ge.trans h).trans f.le).trans (hz.trans h₀.le)

theorem res_refl (X : Shape K) : F.res (.refl X) = .id _ := hf.crop_refl _

theorem res_trans (m : Z.Mask Y) (n : Y.Mask X) :
    F.res (m.trans n) = (F.res m).comp (F.res n) := hf.crop_trans _ _

theorem res_reduce (m : Y.Mask X) :
    (F.res m).comp (F.reduce X) = F.reduce Y := hf.crop_reduce _

end SlotLaw
end Surface
end OAI.NumberTheory.Langlands.GaloisReciprocity
