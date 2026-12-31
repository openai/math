module

public import OAI.NumberTheory.Langlands.LatticeModifications.FilmAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Fence
public import OAI.NumberTheory.Langlands.LatticeModifications.Resolves.Resolution

/-! # Window kernels -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open BL
open scoped Ac

variable {C : Ac} [Abel C] [Tau C] {B D E : FB C}

namespace Film

open CategoryTheory.Langlands
open Pane
variable [Measured C] [LengthComplete C]
variable {A : Type*} (p : Film A B)
variable {j w : ℝ}

theorem low (j w) (a) : p.M.move (-w) ≤ p.ker j w a :=
  Reach.le_slit.mpr fun _ _ => le_sup_right

theorem obs {x} (hx : x ∈ p.M) (j w) (a) :
    p.M.classAt w x ∈ p.cut j w a ↔ x ∈ p.ker j w a :=
  (Sash.window p.M w).cl_mem_cut (inf_le_right.trans (p.low ..)) hx

theorem short {a} (h : Reach p.M (p.L a)) (hj : 0 ≤ j) (hw : 0 ≤ w) {e} (he : w ≤ e) :
    p.ker j e a ⊔ p.M.move (-w) = p.ker j w a :=
  (h.isSlit hj).short hw he

theorem down_cut {a} (h : Reach p.M (p.L a)) (hj : 0 ≤ j) {e} (he : w ≤ e) :
    (down p.M.model he).push (p.cut j e a) = p.cut j w a := by
  rcases le_total w 0 with hw|hw
  · refine Sb.ext fun x => ?_
    rw [el_win_of_nonpos _ hw x]
    simp
  refine le_antisymm ?_ ?_
  · rw [Mor.push_le_iff]
    intro y
    obtain ⟨x,hx,rfl⟩ := exists_classAt y
    rw [Mor.mem_pull,down_classAt he hx,p.obs hx,p.obs hx,← p.short h hj hw he]
    exact fun hy => mem_sup.mpr ⟨_,hy,_,zero_mem _,add_zero _⟩
  · intro y
    obtain ⟨x,hx,rfl⟩ := exists_classAt y
    rw [p.obs hx, ← p.short h hj hw he]
    rintro ⟨z,hz,v,hv,rfl⟩
    have hz' := (h.isSlit hj).le (hw.trans he) hz
    refine ⟨_, (p.obs hz' j e a).mpr hz, ?_⟩
    rw [down_classAt he hz']
    apply Eq.symm
    exact ((Sash.window p.M w).cl_eq hx hz').mpr (by rwa [add_sub_cancel_left])

theorem gap_cut {a} (h : Reach p.M (p.L a)) (hj : 0 ≤ j) (w : ℝ) :
    gap ⊤ (p.cut j w a) = max w 0 * size p.M (slit p.M (p.L a) j) := by
  rcases le_total w 0 with hw | hw
  · have e : p.cut j w a = ⊤ := Sb.ext fun x => by rw [el_win_of_nonpos _ hw x]; simp
    simp [e,max_eq_right hw]
  rw [max_eq_left hw]
  exact ((Sash.window p.M w).colength (inf_le_right.trans (p.low j w a))
    ((h.isSlit hj).le hw)).trans ((h.isSlit hj).linear hw)

/-- Endpoint shadow subobject. -/
def shade (j t w : ℝ) (a : A) : Sb (win w p.M.model) :=
  (Sash.window p.M w).cut (p.L a j t)

variable {t : ℝ}

omit [LengthComplete C] in
theorem obs_shade {a} (h : Reach p.M (p.L a)) (hj : 0 ≤ j) (ht : 0 ≤ t)
    (hw : j*t ≤ w) {x} (hx : x ∈ p.M) :
    p.M.classAt w x ∈ p.shade j t w a ↔ x ∈ p.L a j t :=
  (Sash.window p.M w).cl_mem_cut
    (inf_le_right.trans ((shift_mono le_rfl (neg_le_neg hw)).trans (h.lower hj ht))) hx

theorem pull_shade {a} (h : Reach p.M (p.L a)) (hj : 0 ≤ j) (ht : 0 ≤ t)
    (hw : j*t ≤ w) :
    (tau (w-j*t) _).pull (p.cut j w a) ≤ p.shade j t w a := by
  intro y
  obtain ⟨x,hx,rfl⟩ := exists_classAt y
  have hc := sub_nonneg.mpr hw
  rw [p.obs_shade h hj ht hw hx, Mor.mem_pull, tau_classAt _ hc hx,
    p.obs (mem_move_nonpos (neg_nonpos.mpr hc) hx)]
  intro hy
  have e := (h.isSlit hj).delay' (mul_nonneg hj ht) hc
  rw [add_sub_cancel] at e
  exact h.slit_end hj ht le_rfl (e.le ⟨hx,hy⟩)

omit [LengthComplete C] in
theorem shift_lift {a} (h : Reach p.M (p.L a)) (hj : 0 ≤ j) (ht : 0 ≤ t)
    (hw : j*t ≤ w)
    {S : Sb (win w p.M.model)} (hs : (tau (w-j*t) _).pull S ≤ p.shade j t w a) :
    p.M ⊓ shift ((Sash.window p.M w).lift S) (w-j*t) ≤ p.L a j t := by
  rintro x ⟨hx,hx'⟩
  refine (p.obs_shade h hj ht hw hx).mp (hs ?_)
  rw [Mor.mem_pull, tau_classAt _ (sub_nonneg.mpr hw) hx]
  exact hx'.2

variable [GeneralizedBooleanAlgebra A] {μ : A → ℝ} (h : Lens p.M p.L μ)
include h

theorem anti (hj : 0 ≤ j) (w : ℝ) : Antitone (p.ker j w) :=
  fun _ _ hab => Reach.le_slit.mpr fun _ ht =>
    (Reach.slit_le _ _ _ _ ht).trans (sup_le_sup (h.anti hj ht hab) le_rfl)

theorem cut_anti (hj : 0 ≤ j) (w : ℝ) : Antitone (p.cut j w) :=
  fun _ _ hab => (Sash.window p.M w).cut_mono (p.anti h hj w hab)

omit [LengthComplete C] in
theorem resolves (hj : 0 ≤ j) (ht : 0 ≤ t) (hw : j*t ≤ w) :
    Resolves (p.shade j t w) where
  bot := by
    refine top_unique fun y _ => ?_
    obtain ⟨x,hx,rfl⟩ := exists_classAt y
    rw [p.obs_shade (h.reach _) hj ht hw hx, h.bot hj ht]
    exact hx
  sup _ _ := Sb.ext fun y => by
    obtain ⟨x,hx,rfl⟩ := exists_classAt y
    simp only [Sb.mem_inf, p.obs_shade (h.reach _) hj ht hw hx, h.join hj ht,mem_inf]

end Film
end OAI.NumberTheory.Langlands.LatticeModifications
