module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Scale

/-!
Witnesses run local scripts and pass through level-changing interfaces.
-/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {a : Anchor p} {S : Finset Primes}
variable {b : Gauges a S} {e : ℕ}
variable {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {tr : GQ → End ℤ_[p] H} {x : H}

/-- Data needed to move between levels. -/
structure Echo (b : Gauges a S) (tr : GQ → End ℤ_[p] H) (y : Site a S) (x : H) : Prop where
  eigen : ∃ v, Eigen tr v x
  test (q : S) : (y.here q).St → (y.here q).Ur → Test tr q.val x
  marked (d : Bed b) (s : Finset (Packet a)) :
    ∃ f, (∀ Z ∈ s, page Z f = d.marker Z) ∧ play tr f x = unink (d.mark y) • x

namespace Plot

theorem Exact.mat {P : Plot b e} (h : P.Exact) {f : P.s → Mat (QL p)}
    (hf : MatIn (Pages P.s) f) :
    ∃ m, MatIn P.ring m ∧ ∀ Z, m (P.packet Z) = f Z := by
  choose r hr using show ∀ i j, ∃ r, P.proj r = fun Z => f Z i j from fun i j => h.ge (hf i j)
  exact ⟨fun k => Matrix.of fun i j => (r i j).val k, fun i j => (r i j).property,
    fun Z => Matrix.ext fun i j => congrFun (hr i j) Z⟩

namespace Witness
variable {P : Plot b e} (w : P.Witness tr x)
include w

theorem run' {r} (hr : r ∈ P.ring) (f)
    (hf : ∀ Z : P.s, page Z.val f = r (P.packet Z)) :
    play tr f x = unink (r P.root) • x :=
  w.run ⟨r, hr⟩ f (funext hf)

theorem trace {r} (hr : r ∈ P.ring) (g)
    (hf : ∀ Z : P.s, r (P.packet Z) = Z.val.tr g) :
    tr g x = unink (r P.root) • x := by
  rw [← play_atom (tr := tr)]
  exact w.run' hr _ (fun Z => (congrFun (pages_atom _ g) Z).trans (hf Z).symm)

private theorem tracks (g) :
    ∃ r ∈ P.ring, ∀ Z : P.s, r (P.packet Z) = Z.val.tr g := by
  obtain ⟨r, hr⟩ := w.proj.ge ((Pages_le _).mp le_rfl g)
  exact ⟨_, r.property, congrFun hr⟩

theorem eigen : ∃ v, Eigen tr v x := by
  choose r hr hf using w.tracks
  exact ⟨_, fun g => w.trace (hr g) g (hf g)⟩

theorem actual_eigen {Y : Packet a} (hy : Y ∈ P.s) (he : P.y = actual S Y) :
    Eigen tr (ownTr Y) x := by
  intro g
  obtain ⟨r, hr, hf⟩ := w.tracks g
  have e : P.root = P.packet ⟨Y, hy⟩ := Subtype.ext he
  rw [w.trace hr g hf, e, hf]; rfl

theorem local_trace (q : S) (g) :
    tr (loc q.val g) x = unink ((P.y.here q).tr g) • x :=
  w.trace ((b q).traces_of_slice (P.slice_mem q) g) _ (fun _ => rfl)

variable [Loom]

/-- The mixed trace test. Lift spin and back and global packet entries,
while keeping exact local slice inertia. -/
theorem mixed (q : S) (g : GQ) {i}
    (hi : (P.y.here q).rho i = 1) :
    tr (loc q.val i * g) x = tr g x := by
  obtain ⟨hspin, hback⟩ := (b q).generate (pages_here P.s q.val)
  obtain ⟨s, hs, es⟩ := w.proj.mat hspin
  obtain ⟨d, hd, ed⟩ := w.proj.mat hback
  obtain ⟨r, hr, er⟩ := w.proj.mat (pages_packets P.s g)
  have aux (i) :
      tr (loc q.val i * g) x = unink
        ((d P.root * (P.slice q P.root).rho i * s P.root * r P.root).trace) • x := by
    refine w.trace (((hd.mul (P.slice_mem q i)).mul hs).mul hr).trace _ ?_
    intro Z
    rw [ed, es, er, Lifting.tr, map_mul]
    exact congrArg (fun m => (m * Z.val.rho g).trace)
      ((b q).unslice_rho (Z.val.here q.val) i)
  have he : (P.slice q P.root).rho i = 1 := ((b q).slice_rho_eq_one _ _).mpr hi
  rw [aux i, he]
  simpa only [map_one, one_mul] using (aux 1).symm

theorem echo : Echo b tr P.y x := by
  classical
  refine ⟨w.eigen, ?_, ?_⟩
  · rintro q ⟨s, _, hs⟩ hu
    refine ⟨⟨s, ?_⟩, fun i hi g => w.mixed q g (hu i hi)⟩
    rw [w.local_trace]
    let z : ℤ := s.val * ((q.val.val : ℤ) + 1)
    have he : ink p (z : ℤ_[p]) = (P.y.here q).tr (frob q.val) := by simp [z, hs]
    rw [← he, unink_ink, Int.cast_smul_eq_zsmul]
  · intro d s
    obtain ⟨f, hf⟩ := d.script (s ∪ P.s)
    refine ⟨f, fun Z h => hf Z (Finset.mem_union_left _ h), ?_⟩
    have hm := d.gen (z := Subtype.val) P.slice_mem
    exact w.run' hm f (fun Z => hf _ (Finset.mem_union_right _ Z.property))

end Witness
end Plot
end
end OAI.NumberTheory.RankCircuits.XL.Patch
