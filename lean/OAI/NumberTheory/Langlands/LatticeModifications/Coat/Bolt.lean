module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power
public import OAI.NumberTheory.Langlands.LatticeModifications.CoatMat
public import OAI.NumberTheory.Langlands.AFSq

/-!
# Wrapping an annual housing with power
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat
open scoped Ac

variable {b : Bench} {G : Type} [AddCommGroup G]
variable {H : Heart} {e : b.Eye H}
variable {R : Graded b.N G} {c : Coat R} (d : c.Ink b.A)
variable (w : e.Power) (Z : b.N)

namespace Mount

local notation "W" => w.T.right Z

@[instance_reducible]
def bolt (m : Mount e) : Mount e where
  wire := m.wire ⊗ₒ Z
  obj := W m.obj
  q := (Sq.epi _ (w.move _ Z).inv_epic).seq ((w.scales Z).exact.sq m.q)

theorem bolt_has (m : Mount e) {x y} :
    (bolt w Z m).q.has x y ↔
      ((w.scales Z).exact.sq m.q).has ((w.move _ Z).inv x) y := by
  simp [bolt,Sq.seq_has]

theorem bolt_hi (m : Mount e) :
    (bolt w Z m).q.hi = w.cyl Z m.q.hi := by
  simp [bolt,Sq.seq_hi,Sq.epi_pull,w.cyl_def,IsoA.push_eq_pull]

theorem bolt_lo (m : Mount e) :
    (bolt w Z m).q.lo = w.cyl Z m.q.lo := by
  simp [bolt,Sq.seq_lo,Sq.epi_pull,w.cyl_def,IsoA.push_eq_pull]

theorem Fits.bolt {m n : Mount e} {a f} (h : m.Fits n a f) :
    (Mount.bolt w Z m).Fits (Mount.bolt w Z n) (b.A.wr a Z) ((W).map f) := by
  have k : (w.move _ Z).inv ≫ₐ (W).map (e.map a) =
      e.map (b.A.wr a Z) ≫ₐ (w.move _ Z).inv := by
    apply (w.move _ Z).hom_isIso.cancel_right.mp
    rw [Mor.seq_assoc,Mor.seq_assoc,IsoA.inv_hom, Mor.seq_aid,
      w.wr_eq,e.map_wr,IsoA.inv_hom_seq]
  intro x y hxy
  rw [bolt_has, ← Mor.seq_apply, ← k, Mor.seq_apply]
  exact (w.scales Z).exact.square h ((bolt_has ..).mp hxy)

end Mount

theorem Ink.Visible.bolt {d : c.Ink b.A} {m n : Mount e} {f} (h : d.Visible m n f) :
    d.Visible (Mount.bolt w Z m) (Mount.bolt w Z n) ((w.T.right Z).map f) := by
  obtain ⟨_, k, h⟩ := h
  exact ⟨_, d.wr k Z, h.bolt ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Coat
