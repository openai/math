module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Recentering
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.QuotientShift

/-!
# SeedPreparation geometry with probe
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena

variable [Digit] {P : SeedTable} {Y : Type} [Alphabet Y] [AddCommGroup Y]
variable (d : SeedPreparation P Y) (q : Probe Y) {A : Arena} (G : Glow A)
variable [Arena.Facts] {J T : ℝ}

lemma Probe.dist_topper (hJ : 0 ≤ J) {x : A Y} (hx : Caps 0 T x) {t : ℝ} (ht : 0 ≤ t) :
    dist (thaw G J x) ((q.topper J t).eval G) = dist x (q.reading A t) := by
  simp only [topper, SeedExpr.eval, max_eq_left hJ, max_eq_left (add_nonneg ht hJ)]
  exact
    G.dist_record_read q.e (fun a b => q.good.proj.map_add a b) hJ ht
      (hx.mono (neg_nonpos.mpr hJ) le_rfl)

lemma SeedPreparation.dist_serves (hJ : 0 ≤ J) {x : A Y} (hx : Caps 0 T x)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (d.serves G J x) (((q.topper J t).tensor d.anc).eval G) =
      dist x (q.reading A t) :=
  ((isometry_pack_right (d.anc.eval G)).dist_eq _ _).trans (q.dist_topper G hJ hx ht)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
