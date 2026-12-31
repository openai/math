module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Strips
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Cell

/-!
# Tightening the bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n d : ℕ} {X Y : Space k} {A : CommAlgCat.{0} k} [PerfectRing A p]

omit [PerfectRing k p] in
lemma Ribbon.floor (w : Strip p n d A) (i) :
    shrinkBy (i.val:ℤ) (w.v 0) ≤ w.v i := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [Fin.val_succ,Nat.cast_add,Nat.cast_one,add_comm,shrinkBy_add]
    exact (shrinkBy_mono 1 ih).trans (w.step i).shrink_le

omit [PerfectRing k p] in
lemma Lat_floor {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
    {L M : Lat p n (CommAlgCat.of k K)} (h : M ≤ L) (hg : L.mass - M.mass = d) :
    shrinkBy (d:ℤ) L ≤ M := by
  obtain ⟨w,rfl,rfl⟩ := strip_exists h hg
  exact w.floor (Fin.last d)

variable {a : ℕ} {f : X ⟶ lat p k n}

lemma Window.close (h : Window a f) : lat.Close f (upper p k n X) := by
  intro A _ x
  have c : Commens (lat.lattice (f.app x)) (Lat.std ..) :=
    ⟨a,(Within.refl a _).forward.trans (h.below x),h.above x⟩
  simpa only [lat.pt_lattice,Lat.pt_std] using! Lat.pt_commens.mpr c

lemma Window.close_lower (h : Window a f) (d : ℕ) : lat.Close (lower p k n d X) f :=
  fun _ _ x => (Commens.shrink_self _ _).trans (h.close x).symm

lemma floor_iff (d : ℕ) (f : X ⟶ lat p k n) (x : X A) :
    (lower p k n d X).app x ≤ f.app x ↔
    shrinkBy (d:ℤ) (Lat.std ..) ≤ lat.lattice (f.app x) := by
  rw [← Lat.pt_le, Lat.shrinkHom_pt.shrink,Lat.pt_std,lat.pt_lattice]
  rfl

lemma Window.tight (h : Window a f) (hw : Weight d f) : lat.Box d f := by
  refine ⟨h.below, fun x => ?_,hw⟩
  obtain ⟨S,-,e⟩ := (h.close_lower d).closed_le
  rw [← floor_iff, e]
  intro t
  obtain ⟨K,_,_,_,_,y,r⟩ := pointPerfect p (point x t)
  rw [← r]
  exact (e y).mp ((floor_iff ..).mpr (Lat_floor (h.below y) (by simp [hw K y]))) ⊥

namespace Cell

variable (p k n a d)

lemma emb : ∃ i : Cell p k n a d ⟶ Tube p k n d, ClosedImm i := by
  obtain ⟨i,e⟩ := tube_lift (window.tight weight : lat.Box d (ι p k n a d))
  have : Mono (i ≫ tube p k n d) := by rw [e]; infer_instance
  have := mono_of_mono i (tube p k n d)
  let S := lat.le (lower p k n a _) (tube p k n d)
  have hs : ClosedImm S.ι := (window.close_lower _).closedImm
  refine ⟨i,closed_swap hs ?_ ?_⟩
  · refine ⟨S.lift i (fun x => ?_),rfl⟩
    change shrinkBy (a:ℤ) (lat.std ..) ≤ (i ≫ tube p k n d).app x
    rw [e]
    exact Crate.above x.val
  · have w : Window a (S.ι ≫ tube p k n d) :=
      ⟨(window.comp S.ι).below, fun x => (floor_iff ..).mp x.property⟩
    obtain ⟨j,ej⟩ := lift w (weight.comp S.ι)
    refine ⟨j,?_⟩
    rw [← cancel_mono (tube p k n d),Category.assoc,e,ej]

end Cell

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
