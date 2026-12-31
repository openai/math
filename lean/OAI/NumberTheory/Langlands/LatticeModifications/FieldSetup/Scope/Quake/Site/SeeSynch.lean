module

public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site.PostBox
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-! From synchronized input strings to agreement of trajectories up to an arch move. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site

open Tags.String MGL

variable [HaveTrajectory] [HaveLocale]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool} {x y : q.Site s}

lemma see_synch {w : l.Window} (hl : y.label = l.view x.label w)
    {D : ℝ} (hs : Synch D x.string (q.shift w.2.1 y.string))
    (hD : 0 < D) {d : S.Dial} (hd : d.Sorted p q.shape s)
    {t j : ℝ} (ht : 0 < t) (hw : ∀ i, t * Real.exp j * S.clock.speed d.color i ≤ D)
    (a b : Offset S.n F) (k) :
    ((x.offset a).path d k j).See ((y.offset b).path d k j)
      (S.move k (a⁻¹ * w.1 * b))⁻¹ t := by
  have h₀ : (y.window w⁻¹).label = x.label := by
    let := l.action
    change l.view _ _ = _
    rw [hl]
    apply (l.geometry_OK.act ..).trans
    rw [mul_inv_cancel]
    simp [Plaque.Geo.view, l.geometry_OK.blur_one, l.geometry_OK.shift_one]
  have hb : Box (Fr.ideal p) (fun _ => D) (x.offset a).string (y.window w⁻¹).string := by
    change Box _ _ _ (q.shift w.2.1⁻¹⁻¹ _)
    rw [inv_inv]
    exact ⟨hs.lat, hs.aux⟩
  have he : (x.offset a).label = ((y.window w⁻¹).offset a).label := by
    simp only [offset, h₀]
  simpa [mul_assoc] using
    ((see_box hb hD he hd ht (fun _ => hw _) k).trans
      (l.detection.window _ _ _ _ _ t).symm).trans
      (l.kinematics.offset _ b _ _ _ t)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site
