module

public import OAI.NumberTheory.Langlands.LatticeModifications.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.GaugeNear
import OAI.NumberTheory.Langlands.LatticeModifications.JetW
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPoints
import OAI.NumberTheory.Langlands.LatticeModifications.JetFil
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedFil

/-! # Existence, bounds and ambiguity of lifted frames -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {w : List (Step n E)} {l u : ℕ∞}
    {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {A B : CommAlgCat.{0} k}

namespace Orbits
open uAtlas isoJet Gauge

variable [PerfectRing A p]

omit [PerfectRing A p] in
lemma path_within (x : std p k σ w l A) :
    Within w.length x.val.1.path.tgt (latSpace.std p n E A) :=
  std_src x ▸ (chain.near x.val.1.path).symm

variable {x : std p k σ w l A} {b : Gauge n E (Laurent p A)}

lemma Represents.bounded (h : Represents x b) : b.Bounded w.length := by
  have d := path_within x
  rw [h.tgt, ← Lats.pt_std, Lats.within_pt] at d
  exact (Lats.within_ghost_iff ..).mp d

lemma exists_represents [Finite E] (hl : 0 < l) (x : std p k σ w l A) :
    ∃ b, Represents x b := by
  have e : (src ..).app x.val.1.clutch = (Lats.std p n E A).pt :=
    x.val.1.start.trans ((std_base x).trans Lats.pt_std.symm)
  obtain ⟨g,hg⟩ := exists_pt_of_src hl _ e
  have d := path_within x
  rw [← x.val.1.finish, ← hg, tgt_pt, ← Lats.pt_std, Lats.within_pt] at d
  obtain ⟨b,rfl⟩ := (Lats.commens_gauge_std_iff ..).mp ⟨_,d⟩
  exact ⟨b,hg.symm⟩

omit [PerfectRing A p] [ZeroCast k p] [PerfectRing k p] in
lemma inGhost_laurent (g : Gauge n E (WittVector p A)) :
    inGhost (laurent g) = Gauge.map (algebraMap _ _) g :=
  funext fun _ => Units.ext (Matrix.ext fun _ _ =>
    (IsScalarTower.algebraMap_apply _ (Laurent p A) (Ghost p A) _).symm)

lemma pt_eq_of_integral {a : Gauge n E (Laurent p A)} (ha : a.Bounded 0) (l : ℕ) :
    isoJet.pt (l : ℕ∞) (Lats.std p n E A) (inGhost (b*a)) =
        isoJet.pt (l : ℕ∞) (Lats.std p n E A) (inGhost b) ↔ a.Near l := by
  obtain ⟨g,rfl⟩ := bounded_zero_iff.mp ha
  rw [map_mul, inGhost_laurent]
  simpa only [map_one, mul_one, trunc_eq_one_iff, Gauge.Near] using
    (pt_mul_witt_eq (l := l) (g := g) (h := 1) (inGhost b))

lemma pt_eq {b b' : Gauge n E (Laurent p A)} {l : ℕ} (hl : 0 < l) :
    isoJet.pt (l : ℕ∞) (Lats.std p n E A) (inGhost b') =
        isoJet.pt (l : ℕ∞) (Lats.std p n E A) (inGhost b) ↔ (b⁻¹*b').Near l := by
  constructor
  · intro h
    have ht := tgt_eq h
    have ht' :
        (Lats.std p n E A).gauge (inGhost (b⁻¹*b')) = Lats.std p n E A := by
      rw [map_mul, Lats.gauge_mul, ht, ← Lats.gauge_mul, map_inv, inv_mul_cancel,
        Lats.gauge_one]
    have hb := (Lats.within_ghost_iff (b⁻¹*b') 0).mp (by
      change Within 0 ((Lats.std p n E A).gauge (inGhost _)) _
      rw [ht'])
    rw [← pt_eq_of_integral (b := b) hb, mul_inv_cancel_left]
    exact h
  · intro h
    simpa using (pt_eq_of_integral (b := b) (h.bounded (by omega)) l).mpr h

lemma Represents.iff {l : ℕ} (hl : 0 < l) {x : std p k σ w l A}
    (h : Represents x b) (b' : Gauge n E (Laurent p A)) :
    Represents x b' ↔ (b⁻¹*b').Near l := by
  rw [Represents, h, eq_comm, pt_eq hl]

lemma Represents.lower {x : std p k σ w u A} (h : Represents x b) (le : l ≤ u) :
    Represents ((lowerStd le).app x) b := by
  change (isoJet.lower le).app x.val.1.clutch = _
  rw [h, lower_pt]

lemma Represents.lift (h : Represents x b) (le : l ≤ u) :
    ∃ y, (lowerStd le).app y = x ∧ Represents y b := by
  let z : uAtlas p k σ w u A :=
    ⟨x.val.1.base, x.val.1.path, isoJet.pt _ (Lats.std p n E A) (inGhost b),
      x.val.1.src, by rw [src_pt,Lats.pt_std]; exact (std_base x).symm,
      by rw [tgt_pt]; exact h.tgt.symm⟩
  exact ⟨ofBase z (std_base x),
    std_ext (returnLeg.ext rfl rfl ((lower_pt le _ _).trans (Eq.symm h))), rfl⟩

end Orbits
end OAI.NumberTheory.Langlands.LatticeModifications
