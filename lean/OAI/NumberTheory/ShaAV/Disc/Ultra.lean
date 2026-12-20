module

public import OAI.NumberTheory.ShaAV.Disc.Add
public import OAI.NumberTheory.ShaAV.Analytic.Lipschitz
public import OAI.NumberTheory.ShaAV.Metric.Aff

/-!
# Recentered series in an ultrametric disc
-/

public section

open OAI.NumberTheory.RankCircuits.EC (World)

namespace SAV.AV.Params.Disc

variable {X : AV} {p : X.Params} {w : World} [OAI.NumberTheory.RankCircuits.Mist.Ultra w.v]
  {r : ℝ} (h : p.Disc w r) {t : Fin X.g → ℂ}
include h

lemma gaussAt (ht : w.sup t < r) (j) :
    w.Gauss (fun _ => r) ((p.arc (p.disc w t)).aff X.den j) r⁻¹ := by
  have ht' : t ∈ w.disc (fun _ => r) := fun i => (w.le_sup t i).trans_lt ht
  rw [← h.seriesAt ht]
  exact (h.analytic j).gaussAt (fun _ hu => h.aff_bound (w.sup_lt h.pos hu) j)
    (fun _ hu => w.add_disc_ultra ht' hu)

lemma add_gaussAt [X.Standard] [X.Algebraic] {x i} (hi : X.Peak w x i)
    (ht : w.sup t < r) (j) :
    w.Gauss (fun _ => r) ((X.lift x + p.arc (p.disc w t)).aff i j) 1 := by
  have ht' : t ∈ w.disc (fun _ => r) := fun i => (w.le_sup t i).trans_lt ht
  rw [← h.add_seriesAt hi ht]
  exact (h.add_analytic hi j).gaussAt
    (fun _ hu => (h.add_peak hi (w.sup_lt h.pos hu)).aff_le j)
    (fun _ hu => w.add_disc_ultra ht' hu)

end SAV.AV.Params.Disc
