module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.PrincipalizeLaw.Principalize
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TieFine

/-!
# The till handles clips
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal

open _root_.CategoryTheory AG Space Wall Crewed Filter
variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
    {Y : Model O T} {d : ℕ} {u : ℝ}

lemma later_fits {i j : Station Y} {f} {v}
    (hv : (till Y u).Fits i f v)
    {a : j.X.Hoist i.X} (ha : a.trans i.down = j.down) :
    (till Y u).Fits j f (a.farmMap.transplant.fee v) := by
  intro z
  calc
    _ = (drops a z).eval v := VDivR.eval_pull z.A z.hx a.farmMap.gdMap a.farmMap.away v
    _ = u * f (drops i.down (drops a z)) := hv _
    _ = u * f (drops j.down z) := by rw [← ha]; rfl

lemma later_resolved {i j : Station Y} {f}
    (hf : (till Y u).Resolved i f) (ij : i ≤ j) :
    (till Y u).Resolved j f := by
  obtain ⟨v, hr, hv⟩ := hf
  obtain ⟨a, ha⟩ := ij
  exact ⟨_, hr.map _, later_fits hv ha⟩

lemma fine [SeasonAPI S] (h : Y.Season d) (i : Station Y) :
    (till Y u).Fine i :=
  Till.fine_of_day (i.season h).day

variable [LiftAPI R.toGround] [SeasonAPI S] [PrincipalizeLaw S]

lemma good (h : Y.Season d) (pos : 0 < u) (cash : Till.Cash u) :
    (till Y u).Good where
  one := trivial
  cash := by
    obtain ⟨q, e⟩ := cash
    exact ⟨q, by exact_mod_cast pos.trans_eq e.symm, e.symm⟩
  fine := .of_forall (fine h)
  clip := by
    intro f g hf hg
    refine ⟨trivial, eventually_iff.mpr fun i => ?_⟩
    obtain ⟨j, ij, ⟨v, vr, hv⟩, w, wr, hw⟩ := later (hf.ev.and hg.ev) i
    obtain ⟨X, a, ha, c, cr, hc⟩ := PrincipalizeLaw.fee h.layer j.clean vr wr
    let k := j.extend h a ha
    refine ⟨k, ij.trans ⟨a, rfl⟩, fun _ kl => later_resolved (i := k) ⟨c, cr, ?_⟩ kl⟩
    intro z
    have hk : a.trans j.down = k.down := rfl
    exact (hc z).trans ((congrArg₂ min (later_fits (j := k) hv hk z)
      (later_fits (j := k) hw hk z)).trans (mul_min_of_nonneg _ _ pos.le).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal
