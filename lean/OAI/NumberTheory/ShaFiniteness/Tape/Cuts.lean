module

public import OAI.NumberTheory.ShaFiniteness.Tape.Motion
public import OAI.NumberTheory.ShaFiniteness.Flags.Basis

/-!
# Lattices of cuts in the register

The finite height lattice (`Small`), admissible closure (`Adm`), height zero lattice (`Cheap`),
and spectator invariant lattice (`Sp`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Tape
open OAI.NumberTheory.HeckeWeil.AR Stage.Obj
variable {D : Script} {S : Square D} (t : Tape S)
variable {X Y : t.Cut} {f g : D.R}

@[simp] theorem lat_nil (v) : t.lat [] v = 0 := rfl

@[simp] theorem loss_nil (v X) : t.loss [] v X = 0 := (t.red v X).idx_self _

@[simp] theorem deg_nil (X) : t.deg [] X = -t.ht X := by simp [deg]

variable {t}

theorem Small.adm (h : t.Small X) : t.Adm X := subset_closure h

theorem Cheap.small (h : t.Cheap X) : t.Small X := h.1

theorem Cheap.adm (h : t.Cheap X) : t.Adm X := h.small.adm

theorem Cheap.ht (h : t.Cheap X) : t.ht X = 0 := h.2

theorem Small.defect_le (h : t.Small X) (w) : w * len X - len (t.sat X w) ≤ t.ht X := by
  obtain ⟨r,hr⟩ := h
  apply le_ciSup (f := fun v => v * len X - len (t.sat X v)) _ w
  exact ⟨r,by rintro _ ⟨v,rfl⟩; linarith [hr v]⟩

theorem Small.ht_nonneg (h : t.Small X) : 0 ≤ t.ht X := by
  simpa [S.zero_len_V le_rfl] using h.defect_le 0

/-! ## Spectators -/

theorem Stable.hom (h : t.Stable f X) : (t.act f).Stable X := h

theorem Stable.inf (h : t.Stable f X) (k : t.Stable f Y) : t.Stable f (X ⊓ Y) := h.hom.inf k

theorem Stable.sup (h : t.Stable f X) (k : t.Stable f Y) : t.Stable f (X ⊔ Y) := h.hom.sup k

theorem Sp.inf (h : t.Sp X) (k : t.Sp Y) : t.Sp (X ⊓ Y) :=
  fun _ hf hp => (h hf hp).inf (k hf hp)

theorem Sp.sup (h : t.Sp X) (k : t.Sp Y) : t.Sp (X ⊔ Y) :=
  fun _ hf hp => (h hf hp).sup (k hf hp)

theorem Sp.iSup {ι : Sort*} {F : ι → t.Cut} (h : ∀ i, t.Sp (F i)) : t.Sp (⨆ i, F i) :=
  fun _ hf hp => Hom.Stable.iSup fun i => h i hf hp

theorem Sp.iInf {ι : Sort*} {F : ι → t.Cut} (h : ∀ i, t.Sp (F i)) : t.Sp (⨅ i, F i) :=
  fun _ hf hp => Hom.Stable.iInf fun i => h i hf hp

variable (t)

@[simp] theorem stable_top (f) : t.Stable f ⊤ := Hom.Stable.top

@[simp] theorem stable_bot (f) : t.Stable f ⊥ := Hom.Stable.bot

@[simp] theorem sp_top : t.Sp ⊤ := fun _ _ _ => Hom.Stable.top

@[simp] theorem sp_bot : t.Sp ⊥ := fun _ _ _ => Hom.Stable.bot

theorem isClosed_stable (f) : IsClosed {X | t.Stable f X} := Hom.isClosed_stable _

theorem isClosed_sp : IsClosed {X | t.Sp X} := by
  simp only [Sp,Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    t.isClosed_stable _

theorem basis_sp : IsBasisLattice {X | t.Sp X} where
  supClosed _ h _ k := Sp.sup h k
  infClosed _ h _ k := Sp.inf h k
  bot_mem := t.sp_bot
  top_mem := t.sp_top

/-! ## Register algebra -/

section Ring
variable [t.Register]

@[simp] theorem stable_one (X) : t.Stable 1 X := by simp [Stable,t.act_one]

@[simp] theorem act_zero : t.act 0 = 0 := by
  simpa using (t.act_add Op.rat_zero Op.rat_zero).symm

theorem act_neg (hf : f.Rat D.n) : t.act (-f) = -t.act f := by
  rw [eq_neg_iff_add_eq_zero, ← t.act_add hf.neg hf, neg_add_cancel, t.act_zero]

theorem act_sub (hf : f.Rat D.n) (hg : g.Rat D.n) : t.act (f-g) = t.act f - t.act g := by
  rw [sub_eq_add_neg, t.act_add hf hg.neg, t.act_neg hg, sub_eq_add_neg]

theorem act_sum {ι : Type*} (s : Finset ι) {F : ι → D.R} (h : ∀ i ∈ s, (F i).Rat D.n) :
    t.act (∑ i ∈ s, F i) = ∑ i ∈ s, t.act (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, t.act_add h.1 (Op.rat_sum h.2), ih h.2, Finset.sum_insert hi]

theorem act_commute (hf : f.Rat D.n) (hg : g.Rat D.n) (hc : Commute f g) :
    Commute (t.act f) (t.act g) := by rw [Commute,SemiconjBy,← t.act_mul hf hg, hc.eq,t.act_mul hg hf]

theorem act_scalar_bijective (hf : f.Rat D.n) (hsc : f.Scalar) (hne : f ≠ 0) :
    Function.Bijective (t.act f) := by
  obtain ⟨g,hg,-,l,r⟩ := D.inverse_scalar hf hsc hne
  refine Hom.bijective_of_comp (g := t.act g) ?_ ?_
  · change _ * _ = (1 : t.Reg ⟶ₒ t.Reg)
    rw [← t.act_mul hg hf,l,t.act_one]
  · change _ * _ = (1 : t.Reg ⟶ₒ t.Reg)
    rw [← t.act_mul hf hg,r,t.act_one]

theorem len_top : len (⊤ : t.Cut) = 1 := t.total_cut

theorem len_le_one (X : t.Cut) : len X ≤ 1 := (len_mono le_top).trans_eq t.len_top

variable {t}

theorem Sp.motion (h : t.Sp X) (g : Gate) : t.Sp (t.motion g X) :=
  fun _ hf hp => (h hf hp).hom.map (t.act_commute hf.rat (Op.rat_gate _) (hp.commute g)).eq

end Ring

/-! ## Bounded lattice of small cuts -/

theorem isClosed_adm : IsClosed {X | t.Adm X} := isClosed_closure

variable [t.Valid]

@[simp] theorem small_top : t.Small ⊤ := t.cheap_top.small

@[simp] theorem small_bot : t.Small ⊥ := t.cheap_bot.small

@[simp] theorem adm_top : t.Adm ⊤ := t.small_top.adm

@[simp] theorem adm_bot : t.Adm ⊥ := t.small_bot.adm

@[simp] theorem ht_top : t.ht ⊤ = 0 := t.cheap_top.ht

@[simp] theorem ht_bot : t.ht ⊥ = 0 := t.cheap_bot.ht

variable {t}

theorem Small.inf (h : t.Small X) (k : t.Small Y) : t.Small (X ⊓ Y) :=
  (t.delay_good []).inf h k

theorem Small.sup (h : t.Small X) (k : t.Small Y) : t.Small (X ⊔ Y) :=
  (t.delay_good []).sup h k

theorem Small.map (h : t.Small X) (hf : f.Good D.n) : t.Small ((t.act f).map X) :=
  t.small_map hf h

theorem Small.comap (h : t.Small X) (hf : f.Good D.n) : t.Small ((t.act f).comap X) :=
  t.small_comap hf h

theorem Small.motion (h : t.Small X) (g : Gate) : t.Small (t.motion g X) :=
  h.map (Op.good_gate g)

variable (t)

theorem basis_small : IsBasisLattice {X | t.Small X} where
  supClosed _ h _ k := Small.sup h k
  infClosed _ h _ k := Small.inf h k
  bot_mem := t.small_bot
  top_mem := t.small_top

theorem basis_adm : IsBasisLattice {X | t.Adm X} := t.basis_small.ofClosure

variable {t}

theorem Adm.inf (h : t.Adm X) (k : t.Adm Y) : t.Adm (X ⊓ Y) :=
  t.basis_adm.inf_mem h k

theorem Adm.sup (h : t.Adm X) (k : t.Adm Y) : t.Adm (X ⊔ Y) :=
  t.basis_adm.sup_mem h k

theorem Adm.iSup {ι : Sort*} {F : ι → t.Cut} (h : ∀ i, t.Adm (F i)) : t.Adm (⨆ i, F i) :=
  t.basis_small.complete.iSup_mem h

theorem Adm.iInf {ι : Sort*} {F : ι → t.Cut} (h : ∀ i, t.Adm (F i)) : t.Adm (⨅ i, F i) :=
  t.basis_small.complete.iInf_mem h

theorem Adm.map (h : t.Adm X) (hf : f.Good D.n) : t.Adm ((t.act f).map X) :=
  Set.MapsTo.closure
    (show Set.MapsTo (t.act f).map {X | t.Small X} {X | t.Small X} from fun _ hx => t.small_map hf hx)
    (t.act f).continuous_map h

theorem Adm.comap (h : t.Adm X) (hf : f.Good D.n) : t.Adm ((t.act f).comap X) :=
  Set.MapsTo.closure
    (show Set.MapsTo (t.act f).comap {X | t.Small X} {X | t.Small X} from fun _ hx => t.small_comap hf hx)
    (t.act f).continuous_comap h

theorem Adm.motion (h : t.Adm X) (g : Gate) : t.Adm (t.motion g X) :=
  h.map (Op.good_gate g)

/-! ## Unmodified grade inequality and cheap cuts -/

variable (t)

theorem ht_grade (hf : f.Good D.n) (h : t.Small X) (k : t.Small Y) :
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    t.ht K + t.ht I ≤ t.ht X + t.ht Y + f.cost D.n * (len I - len Y) := by
  have H := t.deg_grade (B := []) hf (by simp) h k
  simp only [deg_nil] at H
  dsimp only
  linarith

theorem ht_submodular (h : t.Small X) (k : t.Small Y) :
    t.ht (X ⊓ Y) + t.ht (X ⊔ Y) ≤ t.ht X + t.ht Y := by
  simpa [t.act_one] using t.ht_grade Op.good_one h k

theorem ht_map_le (hf : f.Good D.n) (h : t.Small X) :
    t.ht ((t.act f).map X) ≤ t.ht X + f.cost D.n * len ((t.act f).map X) := by
  have H := t.ht_grade hf h t.small_bot
  simp only [ht_bot, sup_bot_eq, Cut.len_bot] at H
  linarith [(h.inf (t.small_bot.comap hf)).ht_nonneg]

theorem ht_comap_le (hf : f.Good D.n) (k : t.Small Y) :
    t.ht ((t.act f).comap Y) ≤ t.ht Y + f.cost D.n * (1 - len ((t.act f).comap Y)) := by
  have e := (t.act f).gap_map ⊤ Y
  rw [gap_eq_sup,gap_eq,t.len_top,top_inf_eq] at e
  have H := t.ht_grade hf t.small_top k
  simp only [ht_top, top_inf_eq,e] at H
  linarith [((t.small_top.map hf).sup k).ht_nonneg]

variable {t}

theorem Cheap.inf (h : t.Cheap X) (k : t.Cheap Y) : t.Cheap (X ⊓ Y) := by
  have s := h.small.inf k.small
  exact ⟨s, le_antisymm (by
    linarith [t.ht_submodular h.small k.small,h.ht,k.ht,(h.small.sup k.small).ht_nonneg]) s.ht_nonneg⟩

theorem Cheap.sup (h : t.Cheap X) (k : t.Cheap Y) : t.Cheap (X ⊔ Y) := by
  have s := h.small.sup k.small
  exact ⟨s, le_antisymm (by
    linarith [t.ht_submodular h.small k.small,h.ht,k.ht,(h.inf k).ht]) s.ht_nonneg⟩

theorem Cheap.map (h : t.Cheap X) (hf : f.Good D.n) (hc : f.cost D.n ≤ 0) :
    t.Cheap ((t.act f).map X) := by
  have s := h.small.map hf
  refine ⟨s, le_antisymm ((t.ht_map_le hf h.small).trans ?_) s.ht_nonneg⟩
  rw [h.ht,zero_add]
  exact mul_nonpos_of_nonpos_of_nonneg hc (Cut.len_nonneg _)

theorem Cheap.comap (h : t.Cheap X) (hf : f.Good D.n) (hc : f.cost D.n ≤ 0) :
    t.Cheap ((t.act f).comap X) := by
  have s := h.small.comap hf
  refine ⟨s, le_antisymm ((t.ht_comap_le hf h.small).trans ?_) s.ht_nonneg⟩
  rw [h.ht,zero_add]
  exact mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr (t.len_le_one _))

theorem Cheap.motion (h : t.Cheap X) (g : Gate) : t.Cheap (t.motion g X) :=
  h.map (Op.good_gate g) (by simp)

variable (t)

theorem basis_cheap : IsBasisLattice {X | t.Cheap X} where
  supClosed _ h _ k := Cheap.sup h k
  infClosed _ h _ k := Cheap.inf h k
  bot_mem := t.cheap_bot
  top_mem := t.cheap_top

theorem isClosed_ht_le (r : ℝ) : IsClosed {X | t.Small X ∧ t.ht X ≤ r} := by
  have H : IsClosed {X | t.Small X ∧ -r ≤ t.deg [] X} :=
    (t.delay_good []).closed.preimage (f := fun X => (X,-r)) (by fun_prop)
  simpa only [deg_nil,neg_le_neg_iff] using H

theorem isClosed_cheap : IsClosed {X | t.Cheap X} :=
  (show {X | t.Cheap X} = {X | t.Small X ∧ t.ht X ≤ 0} from Set.ext fun _ =>
    ⟨fun h => ⟨h.1,h.2.le⟩,fun h => ⟨h.1,h.2.antisymm h.1.ht_nonneg⟩⟩) ▸ t.isClosed_ht_le 0

private def cheapSub : CompleteSublattice t.Cut :=
  .ofClosed _ t.cheap_bot t.cheap_top t.basis_cheap.sup_mem t.basis_cheap.inf_mem t.isClosed_cheap

variable {t}

theorem Cheap.iSup {ι : Sort*} {F : ι → t.Cut} (h : ∀ i, t.Cheap (F i)) :
    t.Cheap (⨆ i, F i) := t.cheapSub.iSup_mem h

theorem Cheap.iInf {ι : Sort*} {F : ι → t.Cut} (h : ∀ i, t.Cheap (F i)) :
    t.Cheap (⨅ i, F i) := t.cheapSub.iInf_mem h

end OAI.NumberTheory.ShaFiniteness.Tape
