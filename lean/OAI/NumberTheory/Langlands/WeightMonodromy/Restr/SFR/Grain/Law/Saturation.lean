module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Site
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
At wide width the sheet rule forces all caps saturated.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

namespace Grain.Law

variable {A Y : Type} {s : Site A Y} {C : Ac} [Abel C] [Measured C]
  {X : Win C} {g : Grain Y X} {H w : ℝ} {J K : Band Y}
  (hg : g.Law s H)
include hg

theorem split (hw : 0 ≤ w) (h : s.Fits (J ⊔ K)) (a b) :
    g w (J ⊔ K) a b = g w J a b ⊔ g w K a b := by
  rw [← hg.cover hw h (fun i : Bool => cond i J K)] <;> simp

variable [Finite Y] [Nonempty Y] (r : s.Regular)
include r

theorem exact_period (hw : 0 ≤ w) (wide : w*s.L ≤ H) (c)
    {a b} (ab : a ≤ b) :
    (len C).sb (g w (s.period c) a b) = (b-a) * (s.n * mass w (s.period c)) := by
  have e := hg.sheet hw _ (fun _ => r.fits _) (r.one c) ab
  rw [Fintype.sum_unique, Finset.univ_unique, Finset.sup_singleton,
    min_eq_right (by rwa [r.mass_period])] at e
  rw [e]
  ring

theorem exact (hw : 0 ≤ w) (wide : w*s.L ≤ H) (hJ : s.Fits J)
    {a b} (ab : a ≤ b) :
    (len C).sb (g w J a b) = (b-a) * (s.n * mass w J) := by
  let K := s.period J.left \ J
  have e : J ⊔ K = s.period J.left := sup_sdiff_cancel_right hJ.le_period
  have f : s.Fits (J ⊔ K) := e.symm ▸ r.fits _
  have v := hg.exact_period r hw wide J.left ab
  rw [← e, hg.split hw f, mass_sup disjoint_sdiff_self_right, mul_add, mul_add] at v
  refine (hg.cap hw hJ ab).antisymm ?_
  exact le_of_add_le_add_right ((v.ge.trans ((len C).sb_sup_le ..)).trans
    (add_le_add le_rfl (hg.cap hw (f.down le_sup_right) ab)))

theorem disjoint (hw : 0 ≤ w) (wide : w*s.L ≤ H) (h : s.Fits (J ⊔ K))
    (dj : Disjoint J K) {a b} (ab : a ≤ b) :
    Disjoint (g w J a b) (g w K a b) := by
  have v := (len C).modular (g w J a b) (g w K a b)
  rw [← hg.split hw h, hg.exact r hw wide h ab, mass_sup dj, mul_add, mul_add,
    hg.exact r hw wide (h.down le_sup_left) ab, hg.exact r hw wide (h.down le_sup_right) ab] at v
  exact disjoint_iff.mpr (Measured.faithful.sb_eq_zero.mp (add_eq_left.mp v))

end Grain.Law
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
