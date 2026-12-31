module

public import OAI.NumberTheory.Langlands.LWindow
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Gaps of forms

At each window width a directed gap. Increasing limit is additive on intervals.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open scoped Ac

universe u
private theorem Length.ker_cross {C : Ac} [Abel C] {A B X Y Z : C} (ℓ : Length C ℝ)
    {i : Mor A X} {j : Mor B X} {p : Mor X Y} {q : Mor X Z}
    (h : ShortExactA i p) (k : ShortExactA j q) :
    ℓ.sb (i ≫ₐ q).ker = ℓ.sb (j ≫ₐ p).ker := by
  have hip : p.ker = i.range := Sb.ext h.exact
  have hjq : q.ker = j.range := Sb.ext k.exact
  have a := ℓ.rk_seq_add i q
  have b := ℓ.rk_seq_add j p
  rw [hjq, ℓ.rk_monic h.monic] at a
  rw [hip, ℓ.rk_monic k.monic, inf_comm] at b
  linarith only [a,b,ℓ.ker_add_rk (i ≫ₐ q),ℓ.ker_add_rk (j ≫ₐ p)]

namespace LForm

variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C} {A B D : FB C}

open bip
section
variable (L : LForm P) (M : LForm Q)

theorem lift_inl (a : L.Chart A) (b : M.Chart B) :
    (L.integral_inl M).lift a (a.sum b) = inl := by
  rw [Integral.lift_eq]; exact inl_map a.iso.hom b.iso.hom

theorem lift_snd (a : L.Chart A) (b : M.Chart B) :
    (L.integral_snd M).lift (a.sum b) b = snd := by
  rw [Integral.lift_eq]; exact (map_snd a.iso.hom b.iso.hom).symm

end


theorem short_graph (f : Mor P Q) :
    ShortExactA (lift f (aid P)) (desc (aid Q) (-f)) where
  monic := Mor.Monic.of_seq (g := snd) (by rw [bip.lift_snd]; exact (IsoA.refl _).hom_monic)
  epic := Mor.Epic.of_seq (f := inl) (by rw [inl_desc]; exact (IsoA.refl _).hom_epic)
  exact x := by
    rw [← pair_eta x]
    generalize fst.act x = a; generalize snd.act x = b
    simp only [desc_apply, Mor.aid_apply, Mor.neg_apply, ← sub_eq_add_neg, sub_eq_zero,
      lift_apply, fst_pair, snd_pair]
    refine ⟨by rintro rfl; exact ⟨b,rfl⟩, ?_⟩
    rintro ⟨y,h⟩
    have : y = b := by simpa using congrArg snd.act h
    subst y
    symm
    simpa using congrArg fst.act h

def push (f : Mor P Q) (L : LForm P) (M : LForm Q) : LForm Q :=
  (M.sum L).project (short_graph f).epic

def pull (f : Mor P Q) (L : LForm P) (M : LForm Q) : LForm P :=
  (M.sum L).restrict (short_graph f).monic

section
variable (f : Mor P Q) (L : LForm P) (M : LForm Q)

theorem integral_from_push (N : LForm R) (g : Mor Q R) :
    (push f L M).Integral N g ↔ L.Integral N (f ≫ₐ g) ∧ M.Integral N g := by
  simp only [push, integral_project_iff, integral_from_sum_iff, inl_desc_seq,
    inr_desc_seq, Mor.aid_seq, Mor.neg_seq]
  rw [and_comm]
  exact and_congr ⟨fun h => by simpa using h.neg, Integral.neg⟩ Iff.rfl

theorem integral_to_pull (N : LForm R) (g : Mor R P) :
    N.Integral (pull f L M) g ↔ N.Integral L g ∧ N.Integral M (g ≫ₐ f) := by
  simp [pull, integral_restrict_iff, integral_to_sum_iff, and_comm]

theorem push_le {M' : LForm Q} :
    push f L M ≤ M' ↔ L.Integral M' f ∧ M ≤ M' := by
  rw [le_iff, integral_from_push, Mor.seq_aid, ← le_iff]

theorem le_pull {L' : LForm P} :
    L' ≤ pull f L M ↔ L' ≤ L ∧ L'.Integral M f := by
  rw [le_iff, integral_to_pull, Mor.aid_seq, ← le_iff]

theorem integral_push : L.Integral (push f L M) f := ((push_le ..).mp le_rfl).1

theorem le_push : M ≤ push f L M := ((push_le ..).mp le_rfl).2

theorem pull_le : pull f L M ≤ L := ((le_pull ..).mp le_rfl).1

theorem integral_pull : (pull f L M).Integral M f := ((le_pull ..).mp le_rfl).2

theorem defect_push_pull (d : ℝ) : defect (pull_le f L M) d = defect (le_push f L M) d := by
  let a := (pull f L M).chart
  let b := M.chart.sum L.chart
  let c := (push f L M).chart
  have hr : Res (pull f L M) (M.sum L) (lift f (aid P)) := restrict_res _ _
  have hp : Proj (M.sum L) (push f L M) (desc (aid Q) (-f)) := project_proj _ _
  have h := lift_short (short_graph f) hr hp a b c d
  have k : ShortExactA ((win d).map ((M.integral_inl L).lift M.chart b))
      ((win d).map ((M.integral_snd L).lift b L.chart)) := by
    unfold b
    rw [lift_inl, lift_snd]
    exact short_inl (win d M.model) (win d L.model)
  have hi := (le_iff ..).mp (pull_le f L M)
  have hj := (le_iff ..).mp (le_push f L M)
  change hi.loss d = hj.loss d
  rw [hi.loss_eq a L.chart, hj.loss_eq M.chart c,
    ← hr.integral.lift_seq_of (integral_snd M L) hi _ b _ (by simp),
    ← (M.integral_inl L).lift_seq_of hp.integral hj _ b _ (by simp),
    AF.map_seq, AF.map_seq]
  exact (len C).ker_cross h k
end

theorem defect_cross (L M : LForm P) (d : ℝ) :
    defect (show L ⊓ M ≤ M from inf_le_right) d =
      defect (show L ≤ L ⊔ M from le_sup_left) d :=
  defect_push_pull (aid P) M L d

def wgap (d : ℝ) (L M : LForm P) : ℝ :=
  defect (show M ⊓ L ≤ L from inf_le_right) d

theorem wgap_sup_def (d : ℝ) (L M : LForm P) :
    wgap d L M = defect (show M ≤ M ⊔ L from le_sup_left) d :=
  defect_cross M L d

variable {L M N : LForm P}

theorem defect_congr {L' M' : LForm P} {h : L ≤ M} {k : L' ≤ M'}
    (hL : L = L') (hM : M = M') (d : ℝ) :
    defect h d = defect k d := by subst_vars; rfl

theorem wgap_nonneg (d : ℝ) (L M : LForm P) : 0 ≤ wgap d L M := defect_nonneg ..

theorem wgap_defect (h : M ≤ L) (d : ℝ) :
    wgap d L M = defect h d :=
  defect_congr (inf_eq_left.mpr h) rfl _

theorem wgap_mono_d (L M : LForm P) {d d' : ℝ} (h : d ≤ d') :
    wgap d L M ≤ wgap d' L M := defect_mono _ h

theorem wgap_of_le (h : L ≤ M) (d : ℝ) : wgap d L M = 0 :=
  (defect_congr (inf_eq_right.mpr h) rfl d).trans (defect_refl L _)

@[simp] theorem wgap_inf (d : ℝ) (L M : LForm P) :
    wgap d L (L ⊓ M) = wgap d L M := by
  rw [inf_comm, wgap_defect inf_le_right]; rfl

@[simp] theorem wgap_sup (d : ℝ) (L M : LForm P) :
    wgap d (L ⊔ M) M = wgap d L M := by
  rw [sup_comm, wgap_defect le_sup_left, wgap_sup_def]

theorem wgap_mono {L' M' : LForm P} (h : L ≤ L') (k : M' ≤ M) (d : ℝ) :
    wgap d L M ≤ wgap d L' M' := by
  apply le_trans (b := wgap d L' M)
  · rw [wgap_sup_def, wgap_sup_def]
    exact (defect_trans _ (sup_le_sup le_rfl h) d).1
  · exact (defect_trans (inf_le_inf k le_rfl) _ d).2.1

theorem wgap_sup_le (d : ℝ) (L M N : LForm P) :
    wgap d (L ⊔ N) (M ⊔ N) ≤ wgap d L M := by
  calc
    _ ≤ wgap d (L ⊔ (M ⊔ N)) (M ⊔ N) :=
      wgap_mono (sup_le_sup le_rfl le_sup_right) le_rfl _
    _ = wgap d L (M ⊔ N) := wgap_sup ..
    _ ≤ _ := wgap_mono le_rfl le_sup_left _

theorem wgap_inf_le (d : ℝ) (L M N : LForm P) :
    wgap d (L ⊓ N) (M ⊓ N) ≤ wgap d L M := by
  calc
    _ ≤ wgap d (L ⊓ N) (L ⊓ N ⊓ M) :=
      wgap_mono le_rfl (le_inf inf_le_right (inf_le_left.trans inf_le_right)) _
    _ = wgap d (L ⊓ N) M := wgap_inf ..
    _ ≤ _ := wgap_mono inf_le_left le_rfl _

theorem wgap_triangle (d : ℝ) (L M N : LForm P) :
    wgap d L N ≤ wgap d L M + wgap d M N := by
  rw [add_comm]
  apply (wgap_mono (show L ≤ L ⊔ (M ⊔ N) from le_sup_left) le_rfl d).trans
  rw [wgap_defect (le_sup_right.trans le_sup_right)]
  apply (defect_trans le_sup_right le_sup_right d).2.2.trans
  rw [← wgap_defect, ← wgap_defect, wgap_sup, wgap_sup]
  exact add_le_add le_rfl (wgap_mono le_rfl le_sup_left _)

open scoped ENNReal
open Filter Topology

def egap (L M : LForm P) : ℝ≥0∞ :=
  ⨆ d : ℝ, ENNReal.ofReal (wgap d L M)

theorem wgap_le (d : ℝ) (L M : LForm P) : ENNReal.ofReal (wgap d L M) ≤ egap L M :=
  le_iSup (fun d => ENNReal.ofReal (wgap d L M)) d

theorem tendsto_wgap (L M : LForm P) :
    Tendsto (fun d => ENNReal.ofReal (wgap d L M)) atTop (𝓝 (egap L M)) :=
  tendsto_atTop_iSup (fun _ _ h => ENNReal.ofReal_le_ofReal (wgap_mono_d L M h))

theorem egap_eq_zero : egap L M = 0 ↔ L ≤ M := by
  constructor
  · intro h
    have he : M ⊓ L = L :=
      eq_of_defect_zero inf_le_right fun d => by
        change wgap d L M = 0
        refine le_antisymm ?_ (wgap_nonneg ..)
        exact ENNReal.ofReal_eq_zero.mp (le_bot_iff.mp ((wgap_le d L M).trans h.le))
    exact inf_eq_right.mp he
  · intro h
    simp [egap, wgap_of_le h]

@[simp] theorem egap_self (L : LForm P) : egap L L = 0 := egap_eq_zero.mpr le_rfl

@[simp] theorem egap_inf (L M : LForm P) : egap L (L ⊓ M) = egap L M := by simp [egap]
@[simp] theorem egap_sup (L M : LForm P) : egap (L ⊔ M) M = egap L M := by simp [egap]

theorem egap_mono {L' M' : LForm P} (h : L ≤ L') (k : M' ≤ M) :
    egap L M ≤ egap L' M' :=
  iSup_mono fun d => ENNReal.ofReal_le_ofReal (wgap_mono h k d)

theorem egap_sup_le (L M N : LForm P) : egap (L ⊔ N) (M ⊔ N) ≤ egap L M :=
  iSup_mono fun _ => ENNReal.ofReal_le_ofReal (wgap_sup_le ..)

theorem egap_inf_le (L M N : LForm P) : egap (L ⊓ N) (M ⊓ N) ≤ egap L M :=
  iSup_mono fun _ => ENNReal.ofReal_le_ofReal (wgap_inf_le ..)

theorem egap_triangle (L M N : LForm P) :
    egap L N ≤ egap L M + egap M N :=
  iSup_le fun d => (ENNReal.ofReal_le_ofReal (wgap_triangle d L M N)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (wgap_le ..) (wgap_le ..)))

theorem egap_add (h : L ≤ M) (k : M ≤ N) : egap N L = egap N M + egap M L := by
  refine le_antisymm (egap_triangle ..) ?_
  rw [add_comm]
  apply le_of_tendsto ((tendsto_wgap M L).add (tendsto_wgap N M))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with d hd
  rw [← ENNReal.ofReal_add (wgap_nonneg ..) (wgap_nonneg ..)]
  apply le_trans _ (wgap_le (d+d) N L)
  rw [wgap_defect h, wgap_defect k, wgap_defect (h.trans k)]
  exact ENNReal.ofReal_le_ofReal (defect_trans_ge _ _ hd hd)

theorem wgap_reframe (L M : LForm P) (e : IsoA P Q) (d : ℝ) :
    wgap d (L.reframe e) (M.reframe e) = wgap d L M :=
  (defect_congr (map_inf (reframeIso e) M L).symm rfl d).trans (defect_reframe _ _ _)

@[simp] theorem egap_reframe (L M : LForm P) (e : IsoA P Q) :
    egap (L.reframe e) (M.reframe e) = egap L M := by simp [egap,wgap_reframe]

@[simp] theorem egap_shift (L M : LForm P) (t : ℝ) :
    egap (L.shift t) (M.shift t) = egap L M := egap_reframe ..

instance : EMetricSpace (LForm P) where
  edist L M := egap L M + egap M L
  edist_self := by simp
  edist_comm := by intros; exact add_comm ..
  edist_triangle L M N := (add_le_add (egap_triangle L M N) (egap_triangle N M L)).trans_eq
    (by ac_rfl)
  eq_of_edist_eq_zero h := by
    rw [add_eq_zero, egap_eq_zero, egap_eq_zero] at h
    exact le_antisymm h.1 h.2

theorem edist_eq (L M : LForm P) : edist L M = egap L M + egap M L := rfl

theorem egap_le_edist (L M : LForm P) : egap L M ≤ edist L M := le_self_add

theorem edist_of_le (h : L ≤ M) : edist M L = egap M L := by simp [edist_eq, egap_eq_zero.mpr h]

end LForm
end OAI.NumberTheory.Langlands
