module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Crate
public import OAI.NumberTheory.Langlands.AG.OpenImm.PerfectionOpenSlice
public import OAI.NumberTheory.Langlands.LatticeModifications.DropAPI

/-!
# Clopen length strata
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {X Y : Space k} {A : CommAlgCat.{0} k} [PerfectRing A p]

variable {a d : ℕ} {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]

namespace Crate

variable (p k n a)

def gap (t : (Crate p k n a).Pt) : ℤ :=
  lat.mass p k n (ptMap (upper p k n _) t) - lat.mass p k n (ptMap (ι p k n a) t)

lemma constant : IsLocallyConstant (gap p k n a) :=
  lat.Close.mass_lc (fun _ _ x => (near x).symm)

variable {p k n a}

lemma gap_dot (x : Crate p k n a (CommAlgCat.of k K)) :
    gap p k n a (point x ⊥) = - (lat.lattice ((ι p k n a).app x)).mass := by
  unfold gap
  rw [ptMap_point,ptMap_point,show (upper p k n _).app x = lat.std .. from rfl, ← Lat.pt_std,
    lat.mass_field,Lat.mass_std,← lat.mass_field,lat.pt_lattice,zero_sub]

lemma bound (t : (Crate p k n a).Pt) :
    ∃ i : Fin (a*n+1), gap p k n a t = i.val := by
  obtain ⟨K,_,_,_,_,x,rfl⟩ := pointPerfect p t
  have hi := Lat.mass_mono (window.above x)
  have lo := Lat.mass_mono (window.below x)
  rw [Lat.mass_shrink,Lat.mass_std,← Nat.cast_mul] at hi
  rw [Lat.mass_std] at lo
  refine ⟨⟨(gap p k n a (point x ⊥)).toNat,by rw [gap_dot]; omega⟩,?_⟩
  simp only
  rw [gap_dot]
  omega

variable (p k n a d)
abbrev slice := (Crate p k n a).onSet {t | gap p k n a t = (d:ℤ)}

end Crate

variable (p k n a d)

def Cell := (Crate.slice p k n a d).space

namespace Cell

def inclusion : Cell p k n a d ⟶ Crate p k n a := (Crate.slice p k n a d).ι
def ι := inclusion p k n a d ≫ Crate.ι p k n a

lemma openImm : OpenImm (inclusion p k n a d) :=
  openImm_onSet ((Crate.constant p k n a) {(d:ℤ)})

lemma range : Set.range (ptMap (inclusion p k n a d)) =
    {t | Crate.gap p k n a t = d} := range_ptMap_onSet _

instance : Mono (inclusion p k n a d) := (openImm ..).mono
instance : Mono (ι p k n a d) := by unfold ι; infer_instance
instance : PerfectLocal p (Cell p k n a d) := (openImm ..).perfectLocal p
lemma sep : Separated (Cell p k n a d).toPt := (openImm ..).separated.comp (Crate.sep _)

end Cell

variable {p k n a d}

def Weight (d : ℕ) (f : X ⟶ lat p k n) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
    (x : X (CommAlgCat.of k K)), (lat.lattice (f.app x)).mass = -(d:ℤ)

lemma Weight.comp {f : X ⟶ lat p k n} (h : Weight d f) (g : Y ⟶ X) :
    Weight d (g ≫ f) := fun K _ _ _ _ x => h K (g.app x)

namespace Cell

lemma window : Window a (ι p k n a d) := Crate.window.comp _

lemma weight : Weight d (ι p k n a d) := by
  intro K _ _ _ _ x
  have h : Crate.gap p k n a (point x.val ⊥) = d := x.property ⊥
  rw [Crate.gap_dot] at h
  exact neg_eq_iff_eq_neg.mp h

lemma lift [PerfectLocal p X] {f : X ⟶ lat p k n} (h : Window a f) (hw : Weight d f) :
    ∃ g, g ≫ ι p k n a d = f := by
  obtain ⟨g,rfl⟩ := h.lift
  have : ∃ e, e ≫ inclusion p k n a d = g := by
    apply (openImm ..).exists_lift
    rw [range]
    rintro _ ⟨t,rfl⟩
    obtain ⟨K,_,_,_,_,x,rfl⟩ := pointPerfect p t
    change Crate.gap _ _ _ _ _ = _
    rw [ptMap_point,Crate.gap_dot]
    exact neg_eq_iff_eq_neg.mpr (hw K x)
  obtain ⟨e,rfl⟩ := this
  exact ⟨e,rfl⟩

end Cell

lemma box_iff {f : X ⟶ lat p k n} : lat.Box d f ↔ Window d f ∧ Weight d f :=
  ⟨fun h => ⟨⟨h.below,h.above⟩,h.colength⟩,
    fun h => ⟨h.1.below,h.1.above,h.2⟩⟩

variable (p k n d) in
abbrev Tube := Cell p k n d d

variable (p k n d) in
abbrev tube := Cell.ι p k n d d

lemma tube_box : lat.Box d (tube p k n d) := box_iff.mpr ⟨Cell.window, Cell.weight⟩

lemma tube_lift [PerfectLocal p X] {f : X ⟶ lat p k n} (h : lat.Box d f) :
    ∃ g, g ≫ tube p k n d = f :=
  Cell.lift (box_iff.mp h).1 (box_iff.mp h).2

variable (p k n d)

def tipped (x : Tube p k n d A) : Lat p n A := lat.lattice ((tube p k n d).app x)

variable {p k n d}

lemma tipped_inj : Function.Injective (tipped p k n d (A := A)) := by
  intro x y h
  have e : (tube p k n d).app x = (tube p k n d).app y := by
    rw [← lat.pt_lattice ((tube p k n d).app x), ← lat.pt_lattice ((tube p k n d).app y)]
    exact congrArg Lat.pt h
  exact Subtype.ext (Subtype.ext (Subtype.ext e))

lemma tipped_map {B : CommAlgCat.{0} k} [PerfectRing B p] (φ : A ⟶ B) (x : Tube p k n d A) :
    (tipped p k n d x).map φ.hom.toRingHom = tipped p k n d ((Tube p k n d).map φ x) := by
  unfold tipped
  rw [lat.map_lattice,Hom.naturality]

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
