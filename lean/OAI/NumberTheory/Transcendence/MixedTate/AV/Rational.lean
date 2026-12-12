module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import OAI.NumberTheory.Transcendence.MixedTate.AV.CommonAffine
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart

/-!
# Open image implies surjective
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {k : Type} [Field k]

variable {S : Scheme.{0}}

section
variable {G H : AGp S}

lemma Hom.ac_mem_range [IsAlgClosed k] (f : G ⟶ H) {s : S.pt k} (y : H.pt s) :
    y ∈ (f.pt _).range ↔ y.val.support ∈ Set.range f.alg.hom := by
  change (∃ x, f.pt _ x = y) ↔ (H.rawEquiv _ y).val.support ∈ _
  rw [← f.alg.ac_mem_range, Set.mem_range, ← (G.rawEquiv _).exists_congr_right]
  simp

lemma Hom.ac_surjective [IsAlgClosed k] (f : G ⟶ H) [Surjective f.alg.hom] (s : S.pt k) :
    Function.Surjective (f.pt s) :=
  fun y => (f.ac_mem_range y).mpr (f.alg.hom.surjective _)

lemma Hom.surjective_of_ac (f : G ⟶ H)
    (h : ∀ {k : Type} [Field k] [IsAlgClosed k] (s : S.pt k), Function.Surjective (f.pt s)) :
    Surjective f.alg.hom := by
  refine ⟨fun y => ?_⟩
  let y' := H.mkPt ((H.alg.X.ptRes y).map (algebraMap _ (AlgebraicClosure (H.alg.X.residueField y)))) rfl
  have : y'.val.support = y := by simp [y', Scheme.pt.support_map]
  exact this ▸ (f.ac_mem_range y').mp (h _ _)

end

section
variable [IsAlgClosed k] {G H : AGp (Sp k)}

/-- An image open in the Zariski topology is clopen. -/
lemma Hom.isClosed_range_of_open (f : G ⟶ H) (h : IsOpen (Set.range f.alg.hom)) :
    IsClosed (Set.range f.alg.hom) := by
  rw [← closure_subset_iff_isClosed]
  by_contra hne
  obtain ⟨y,hy,hn⟩ := H.exists_rat_mem (Set.sdiff_nonempty.mpr hne)
    (isClosed_closure.sdiff h).isLocallyClosed
  let U := (H.ratTranslation (-y)).hom ⁻¹' Set.range f.alg.hom
  have hU : IsOpen U := h.preimage (H.ratTranslation (-y)).hom.continuous
  have mem (z : H.ratPt) : z.val.support ∈ U ↔ z - y ∈ (f.pt _).range := by
    rw [Set.mem_preimage, ratTranslation_support, ratMap_id, ← sub_eq_add_neg, f.ac_mem_range]
  obtain ⟨z,hz,hz'⟩ := H.exists_rat_mem
    (mem_closure_iff.mp hy U hU ((mem _).mpr (by simp))) (hU.inter h).isLocallyClosed
  rw [← f.ac_mem_range] at hz' hn
  rw [mem] at hz
  exact hn (by simpa using (f.pt _).range.sub_mem hz' hz)

lemma Hom.surjective_of_isOpen_range [PreconnectedSpace H.alg.X] (f : G ⟶ H)
    (h : IsOpen (Set.range f.alg.hom)) : Surjective f.alg.hom :=
  ⟨Set.range_eq_univ.mp (IsClopen.eq_univ ⟨f.isClosed_range_of_open h,h⟩
    ⟨_, (0 : G.ratPt).val.support, rfl⟩)⟩

end

lemma Hom.surjective_of_open {G H : AGp S} (f : G ⟶ H)
    [GeometricallyConnected H.alg.π] [UniversallyOpen f.alg.hom] :
    Surjective f.alg.hom := by
  apply f.surjective_of_ac
  intro k _ _ s
  let g := f.baseChange s.hom
  let c := comm_baseChange f s.hom
  have : UniversallyOpen g.alg.hom := MorphismProperty.of_isPullback c.alg.pb (by infer_instance)
  have : ConnectedSpace (H.baseChange s.hom).alg.X :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (H.cart s.hom).alg.pb
  have : Surjective g.alg.hom := g.surjective_of_isOpen_range g.alg.hom.isOpenMap.isOpen_range
  intro y
  obtain ⟨y,rfl⟩ := ((H.cart s.hom).pt s.pt_hom_id).surjective y
  obtain ⟨x,rfl⟩ := g.ac_surjective _ y
  exact ⟨_, (c.pt _ x).symm⟩

end OAI.NumberTheory.Transcendence.AGp
