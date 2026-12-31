module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Margin
import OAI.NumberTheory.Langlands.AG.Wing.Stoop

/-! # Cutters on a clip -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch

open AG _root_.CategoryTheory Witt.Peel
open _root_.WittVector (teichmuller)

variable {R : Roster} {S : Shape R} {c : S.Center} {T : Trait S} {n : ℕ+}

def Tells (L : c.Latch T n) : Prop :=
  R.p^(n : ℕ) + 1 ≤ L.level ∧
  L.cloak.e.ideal = (c.pen T n L.level).ideal.pull L.M.map

variable {L : c.Latch T n} {A : R.Alg} [PerfectRing A R.p]


lemma Tells.lift (h : L.Tells)
    (x : L.M.space A) (t : R.Coord A) (m : S.Matrices (WittVector R.p (R.Coord A)))
    (hx : L.M.map.app x = (t,Matrices.map JetRing.of m))
    (r : R.Coord A) (hr : L.cloak.e.ideal.val x ≤ Ideal.span {core.proj R.p A r}) :
    r ∣ t ^ (n : ℕ) ∧ ∀ i, ∃ q v,
      c.chisel m i = gap (c.tau T t) R.p * q + teichmuller R.p r * v := by
  rw [h.2] at hr
  change (c.pen T n L.level).ideal.val (L.M.map.app x) ≤ _ at hr
  rw [hx] at hr
  have d (j) : r ∣ c.ink T n L.level t (Matrices.map JetRing.of m) j := by
    have e : core.proj R.p A r ∣ core.proj R.p A (c.ink T n L.level t _ j) :=
      Ideal.mem_span_singleton.mp (hr ((c.pen T n L.level).mem_eval _ j))
    have u := map_dvd (inv (core.proj R.p A)).hom e
    have s (z) : (inv (core.proj R.p A)).hom (core.proj R.p A z) = z :=
      congrArg (fun g => g.hom z) (IsIso.hom_inv_id (core.proj R.p A))
    simpa only [s] using u
  refine ⟨d none, fun i => ?_⟩
  have z : r ∣ t ^ (n : ℕ) := d none
  specialize d (some i)
  erw [ink,← map_chisel,JetRing.nib_of] at d
  · obtain ⟨q,v,e,_⟩ := split_of_dvd (z.trans (c.shot_tau T n t)) d
    exact ⟨q,v,e⟩
  · exact_mod_cast h.1
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch
