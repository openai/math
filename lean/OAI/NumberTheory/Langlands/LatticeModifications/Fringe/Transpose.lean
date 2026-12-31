module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Team
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.GhostGauge
import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.RelPicGauge

/-!
# Team after gauge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space CategoryTheory
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {n d : ℕ} {X Y Z : Space k} {G : GD X} {H : GD Z} {s : GhostSystem p G n}
  {L M N : s.Lat} {f : Y ⟶ X}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

variable {t : GhostSystem p G n} (g : s.ReGauge t)

private def back : t.ReGauge s where
  mat x := (g.mat x)⁻¹
  map φ x := by rw [map_inv,g.map]
  comm a := by rw [mul_inv_eq_iff_eq_mul, mul_assoc, g.comm, inv_mul_cancel_left]

private lemma back_eq (L : s.Lat) : (L.gauge g).gauge (back g) = L := by
  apply GhostSystem.Lat.ext
  intro A _ x
  change Lat.gauge (g.mat x)⁻¹ (Lat.gauge _ _) = _
  rw [← Lat.gauge_mul, inv_mul_cancel, Lat.gauge_one]

lemma Bond.gauge (b : Bond L M) : Bond (L.gauge g) (M.gauge g) :=
  ⟨b.near.gauge g, fun _ _ x => (Lat.shrinkHom_gauge _).mono (b.le x)⟩

variable [PerfectRing k p]

section
variable [PerfectLocal p X] [PerfectLocal p G.arr] {a : EPic G}

lemma Wage.gauge (w : Wage L M a) : Wage (L.gauge g) (M.gauge g) a := by
  refine Wage.induction (P := fun l m c => Wage (l.gauge g) (m.gauge g) c)
    (fun _ => Wage.empty _) ?_ w
  · intro _ _ _ _ h _ ih
    have e : fee h = fee (h.gauge g) := EQC.det_congr (h.quot_gauge g).some _ _
    rw [e]
    exact ih.cons (h.gauge g)

lemma wage_iff : Wage (L.gauge g) (M.gauge g) a ↔ Wage L M a :=
  ⟨fun w => by simpa only [back_eq] using w.gauge (back g), Wage.gauge g⟩

end

lemma transpose (h : Team (L.gauge g) (M.gauge g)) : Team L M where
  coin := by
    obtain ⟨a,ha⟩ := h.coin
    exact ⟨a,fun _ _ _ _ _ u _ w => ha u (w.gauge (g.pull u))⟩
  solves := fun _ _ he =>
    h.solves (fun u _ w => he u ((wage_iff (g.pull u)).mp w))
  solvesQ := fun _ _ he =>
    h.solvesQ (fun u _ w => he u ((wage_iff (g.pull u)).mp w))

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
