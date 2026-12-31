module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.Column
public import OAI.NumberTheory.Langlands.LatticeModifications.ToriString
public import OAI.NumberTheory.Langlands.LatticeModifications.Quake

@[expose] public section
noncomputable section

/-! # Diagonal pose of a quake

Given coordinates and displacement, one pair of strings on both sides of a
wall, labelled by an arbitrary point of the automorphic space.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori

lemma mem_passed_iff {n : ℕ} {Leg E : Type} [Fintype Leg] (a : Arrangement n E Leg)
    (j : a.profile.Vertex) (i : Leg) :
    i ∈ passed a j ↔ i ∈ a.order.take j.val := by
  rw [mem_passed,List.mem_iff_getElem]
  simp only [List.getElem_take]
  constructor
  · intro h
    have he := a.legEquiv.apply_symm_apply i
    rw [a.legEquiv_apply] at he
    exact ⟨_, by simpa [h] using (Fin.cast a.length_profile (a.legEquiv.symm i)).isLt, he⟩
  · rintro ⟨k,h,rfl⟩
    simp only [List.length_take,lt_min_iff] at h
    change (a.legEquiv.symm (a.legEquiv ⟨k, by rw [a.length_profile];exact h.2⟩)).val < j.val
    simpa using h.1

open _root_.OAI.NumberTheory.Langlands.Witt
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

lemma red_z (t : Tag p K) : red t.z = Laurent.pu p (resField K) := by
  obtain ⟨s,hs,e⟩ := t.deep
  rw [← Tags.comap_depth, Ideal.mem_comap, map_sub, map_natCast] at e
  have hp : 0 < Real.log p :=
    Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out))
  have he := Frame.red_eq_zero (div_pos hs hp) e
  rw [map_sub, map_natCast, sub_eq_zero] at he
  exact Units.ext he

def castStave {a : PanelData} (B : Stave a ℤ) (R : Type) [CommRing R] : Stave a R :=
  fun i => Gauge.map (Int.castRingHom R) (B i)

end OAI.NumberTheory.Langlands.LatticeModifications.Tori

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
open Tori _root_.OAI.NumberTheory.Langlands.Witt MGL
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  (l : S.Scope p) (a : S.QuakeShape)

/-- Coordinate compatibility requirement for the existence of a diagonal pose. -/
structure Fits (c : S.Leg → Cochar S.n S.Emb) (D : Cochar S.n S.Emb) : Prop where
  steps : ∀ i, (a.step i).Matches (c i)
  degree : GoodD l.perm c D

namespace Quake

variable {l} (q : l.Quake) (c : S.Leg → Cochar S.n S.Emb) (D : Cochar S.n S.Emb)
  (B : Stave S.aux ℤ) (d : AutoSpace S.n F)

def z (i : S.Leg) := (q.tag (.inl i)).z

lemma clean : Clean q.z := fun _ => red_z _

def diagFrame (t : Finset S.Leg) := dg (column l.perm c q.z D t)

def diagAux (i : S.clock.Aux) : Gauge (S.aux.dim i + 1) Unit (Frame p (Tilt p (Cp p))) :=
  let A := WittVector p (unitBall (Tilt p (Cp p)))
  let m : Step (S.aux.dim i + 1) Unit := (q.profile false).step (.inr i)
  Gauge.map (algebraMap A _) (castStave B A i) * m.diag (q.tag (.inr i)).z

/-- Specification of a diagonal pose. -/
structure IsPose (x : q.Pair) : Prop where
  lat : ∀ s j, (x.string s).lat j = Coset.mk _ (q.diagFrame c D (passed (q.arr s) j))
  aux : ∀ s i, (x.string s).aux i = Coset.mk _ (q.diagAux B i)
  label : x.label = d

variable {c D}

lemma IsPose.unique {q : l.Quake} {B : Stave S.aux ℤ} {d} {x y : q.Pair}
    (hx : q.IsPose c D B d x) (hy : q.IsPose c D B d y) : x = y := by
  apply Pair.ext _ (hx.label.trans hy.label.symm)
  funext s
  exact Tags.String.ext (funext fun j => (hx.lat s j).trans (hy.lat s j).symm)
    (funext fun i => (hx.aux s i).trans (hy.aux s i).symm)

variable [DiagLaw]

lemma fit_string (h : l.Fits q.shape c D) (s : Bool) :
    Tori.Fits (q.arr s) (q.tags s) c q.z (endpoint l.perm c q.z D) where
  steps := h.steps
  tags _ := rfl
  start := fit_start _ _ _ _ _ Frame.frob rfl (isEnd q.clean h.degree).closed

/-- Torus observation at given coordinates, auxiliary frame, and label. -/
def pose (h : l.Fits q.shape c D) (B : Stave S.aux ℤ) (d : AutoSpace S.n F) :
    q.Pair where
  string s := Tori.string _ _ _ _ _ (q.fit_string h s) (castStave B _)
  label := d
  compat := by
    refine ⟨fun i => rfl, fun i j e => ?_⟩
    have he : passed (q.arr false) i = passed (q.arr true) j := by
      ext
      rw [mem_passed_iff,mem_passed_iff]
      exact e.mem_iff
    exact congrArg (fun t => Coset.mk _ (q.diagFrame c D t)) he

theorem isPose (h : l.Fits q.shape c D) (B : Stave S.aux ℤ) (d : AutoSpace S.n F) :
    q.IsPose c D B d (q.pose h B d) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩

end Quake
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
