module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsColumns
public import OAI.NumberTheory.Langlands.WittVector.LocalRing

import OAI.NumberTheory.Langlands.After

/-!
# Lattices from frames

`Lat.ofFrame` is column span = gauge applied to standard.
`Coset.lats` embeds tuples of classes (over W(A) → Ghost p A) into
`Lats`. Over local rings it is bijective; steps correspond to `Edge`.

`MatUnit.aut` agrees with the generic `Columns.lin`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type}
  {A B : Type} [CommRing A] [CommRing B] [ZeroCast A p] [PerfectRing A p]
  [ZeroCast B p] [PerfectRing B p]

namespace Lat

/-- Column lattice of a frame. -/
def ofFrame (g : MatUnit n (Ghost p A)) : Lat p n A where
  sub := Columns.span (WittVector p A) g
  rank := by simpa using Columns.rank (Ghost.witt_injective p A) g
  isBC := Columns.isBC (Ghost.witt_injective p A) g

lemma ofFrame_surjective [IsLocalRing A] :
    Function.Surjective (ofFrame : MatUnit n (Ghost p A) → Lat p n A) := by
  have := WittVector.isLocalRing p A
  intro L
  obtain ⟨g,hg⟩ := Columns.exists_span (L := L.sub) L.isBC (by simpa using L.rank)
  exact ⟨g, sub_injective hg⟩
lemma ofFrame_eq (g : MatUnit n (Ghost p A)) :
    ofFrame g = gauge g (std p n A) := by
  apply sub_injective
  ext x
  rw [gauge, mem_transport]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_, (stdEquiv p n A v).property, rfl⟩
  · rintro ⟨y,⟨v,rfl⟩,rfl⟩
    exact ⟨v,rfl⟩

@[simp] lemma ofFrame_one : ofFrame 1 = std p n A := by simp [ofFrame_eq]

lemma ofFrame_mul (g h : MatUnit n (Ghost p A)) :
    ofFrame (g*h) = gauge g (ofFrame h) := by rw [ofFrame_eq,gauge_mul,ofFrame_eq]

lemma map_ofFrame (f : A →+* B) (g : MatUnit n (Ghost p A)) :
    (ofFrame g).map f = ofFrame (MatUnit.map (Ghost.map f) g) := by
  rw [ofFrame_eq,map_gauge,map_std,ofFrame_eq]

lemma ofFrame_eq_iff (g h : MatUnit n (Ghost p A)) :
    ofFrame g = ofFrame h ↔
      ∃ a : MatUnit n (WittVector p A), g * MatUnit.map (algebraMap _ _) a = h := by
  rw [← sub_injective.eq_iff]
  exact Columns.span_eq_iff (Ghost.witt_injective ..)
section Coordinates

variable {L : Lat p n A} {g : MatUnit n (Ghost p A)} (e : ofFrame g = L)

/-- Coordinates in a frame. -/
def coords (e : ofFrame g = L) : L.sub ≃ₗ[WittVector p A] (Fin n → WittVector p A) :=
  Columns.coords (Ghost.witt_injective p A) (g := g) (congrArg sub e)

@[simp] lemma build_coords (x : L.sub) :
    Columns.build _ g (coords e x) = x.val :=
  Columns.build_coords ..

@[simp] lemma coords_symm (x : Fin n → WittVector p A) :
    ((coords e).symm x).val = Columns.build _ g x := rfl

lemma coords_change {g' : MatUnit n (Ghost p A)} (e' : ofFrame g' = L)
    {a : MatUnit n (WittVector p A)} (ha : g * MatUnit.map (algebraMap _ _) a = g')
    (x : L.sub) :
    coords e x = MatUnit.aut a (coords e' x) := by
  apply Columns.build_injective _ g (Ghost.witt_injective p A)
  change _ = Columns.build _ g (Columns.lin a _)
  subst g'
  exact (build_coords _ _).trans
    (((build_coords e' x).symm.trans (Columns.build_mul_map g a _)))

/-- Reduced coordinates. -/
def coordsRed (e : ofFrame g = L) : L.Red ≃ₗ[A] (Fin n → A) :=
  L.isBC_red.compare ((isBC_latEntry _ _).comp (IsBC.equiv (coords e)))

@[simp]
lemma coordsRed_red (x : L.sub) :
    coordsRed e (L.red x) = WittVector.constantCoeff ∘ coords e x :=
  L.isBC_red.compare_apply ((isBC_latEntry _ _).comp (IsBC.equiv (coords e))) x
lemma coordsRed_change {g' : MatUnit n (Ghost p A)} (e' : ofFrame g' = L)
    {a : MatUnit n (WittVector p A)} (ha : g * MatUnit.map (algebraMap _ _) a = g')
    (x : L.Red) :
    coordsRed e x =
      MatUnit.aut (MatUnit.map WittVector.constantCoeff a) (coordsRed e' x) := by
  obtain ⟨x,rfl⟩ := L.surjective_red x
  rw [coordsRed_red,coordsRed_red,coords_change e e' ha,MatUnit.aut_map]

end Coordinates

end Lat
namespace Lats

/-- Lattices from frames, componentwise. -/
def ofFrame (g : Gauge n E (Ghost p A)) : Lats p n E A := fun e => Lat.ofFrame (g e)

lemma ofFrame_eq (g : Gauge n E (Ghost p A)) :
    ofFrame g = gauge g (std p n E A) := funext fun _ => Lat.ofFrame_eq _

@[simp] lemma ofFrame_one : ofFrame 1 = std p n E A := funext fun _ => Lat.ofFrame_one

lemma ofFrame_mul (g h : Gauge n E (Ghost p A)) :
    ofFrame (g*h) = gauge g (ofFrame h) := funext fun _ => Lat.ofFrame_mul ..

lemma map_ofFrame (f : A →+* B) (g : Gauge n E (Ghost p A)) :
    (ofFrame g).map f = ofFrame (Gauge.map (Ghost.map f) g) :=
  funext fun _ => Lat.map_ofFrame ..

lemma ofFrame_surjective [IsLocalRing A] :
    Function.Surjective (ofFrame : Gauge n E (Ghost p A) → Lats p n E A) := by
  intro L
  choose g hg using fun e => Lat.ofFrame_surjective (L e)
  exact ⟨_,funext hg⟩

end Lats

namespace Coset

/-- Map of frame classes into tuples of lattices. -/
def lats (L : Coset n E (WittVector p A) (Ghost p A)) : Lats p n E A :=
  fun e => ⟨L.sub e, L.rank (Ghost.witt_injective p A) e, L.isBC (Ghost.witt_injective p A) e⟩

@[simp]
lemma lats_mk (g : Gauge n E (Ghost p A)) :
    (mk (WittVector p A) g).lats = Lats.ofFrame g := rfl
lemma lats_injective :
    Function.Injective (lats (p := p) (A := A) (n := n) (E := E)) :=
  fun _ _ h => sub_injective (Ghost.witt_injective p A)
    (funext fun e => congrArg Lat.sub (congrFun h e))

lemma lats_bijective [IsLocalRing A] :
    Function.Bijective (lats (p := p) (A := A) (n := n) (E := E)) :=
  ⟨lats_injective, fun L => by
    obtain ⟨g,rfl⟩ := Lats.ofFrame_surjective L
    exact ⟨mk _ g,rfl⟩⟩

lemma lats_smul (g : Gauge n E (Ghost p A))
    (L : Coset n E (WittVector p A) (Ghost p A)) :
    (g • L).lats = Lats.gauge g L.lats := by
  cases L
  exact Lats.ofFrame_mul ..

lemma map_lats (f : A →+* B) (L : Coset n E (WittVector p A) (Ghost p A)) :
    L.lats.map f = (L.map (WittVector.map f) (Ghost.map f) (Ghost.map_witt f)).lats := by
  cases L
  exact Lats.map_ofFrame ..

end Coset

namespace Lats

lemma ofFrame_eq_iff (g h : Gauge n E (Ghost p A)) :
    ofFrame g = ofFrame h ↔
      ∃ a : Gauge n E (WittVector p A), g * Gauge.map (algebraMap _ _) a = h :=
  Coset.lats_injective.eq_iff.trans Coset.mk_eq_mk

variable {s : Step n E} {L M : Coset n E (WittVector p A) (Ghost p A)}

omit [ZeroCast A p] [PerfectRing A p] in
private lemma ht :
    (Lat.power p A 1).val = algebraMap (WittVector p A) _ p := by simp
lemma edge_lats (h : s.Modifies (Lat.power p A 1) L M) : Edge s L.lats M.lats := by
  refine ⟨?_, fun _ he => Lat.sub_injective (h.off he)⟩
  split
  · exact h.down (Ghost.witt_injective p A) (leg_p p A) ht ‹_›
  · rename_i hs
    exact h.rev.down (Ghost.witt_injective p A) (leg_p p A) ht (by simp [hs])

lemma edge_lats_iff [IsLocalRing A] :
    Edge s L.lats M.lats ↔ s.Modifies (Lat.power p A 1) L M := by
  refine ⟨fun h => ?_, edge_lats⟩
  have := WittVector.isLocalRing p A
  rw [Step.modifies_iff (Ghost.witt_injective p A) (leg_p p A) ht]
  exact ⟨h.active, fun e he => congrArg Lat.sub (h.inactive e he)⟩

lemma edge_ofFrame (s : Step n E) (g : Gauge n E (Ghost p A)) :
    Edge s (ofFrame g) (ofFrame (g * s.diag (Lat.power p A 1))) :=
  edge_lats (L := Coset.mk _ g) (M := Coset.mk _ _) ⟨_,rfl,rfl⟩

lemma edge_iff_exists_frame [IsLocalRing A] (x y : Lats p n E A) :
    Edge s x y ↔ ∃ g, ofFrame g = x ∧ ofFrame (g * s.diag (Lat.power p A 1)) = y := by
  constructor
  · obtain ⟨c,rfl⟩ := Coset.lats_bijective.2 x
    obtain ⟨d,rfl⟩ := Coset.lats_bijective.2 y
    rw [edge_lats_iff]
    rintro ⟨g,rfl,rfl⟩
    exact ⟨g,rfl,rfl⟩
  · rintro ⟨g,rfl,rfl⟩
    exact edge_ofFrame ..

end Lats

end OAI.NumberTheory.Langlands.LatticeModifications
