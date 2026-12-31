module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatFr.Jet
public import OAI.NumberTheory.Langlands.IsBC.LiftEquiv
public import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-! # Lifting isomorphisms and frames -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {l m : ℕ∞}
variable {R : Type} [CommRing R] {L M : Lat p n R}

lemma Lat.exists_equiv_jet [ZeroCast R p] (hl : 0 < l) (e : L.Jet l ≃ₗ[JetRing p l R] M.Jet l) :
    ∃ d : L.sub ≃ₗ[WittVector p R] M.sub, ∀ x, M.jet l (d x) = e (L.jet l x) :=
  (L.isBC_jet l).exists_equiv_of_quotient (M.isBC_jet l) L.rank M.rank
    JetRing.of_surjective (fun a ↦ (JetRing.isUnit_of_iff hl a).mp) e

lemma Lat.exists_equiv_lowerJet [ZeroCast R p] (hl : 0 < l) (h : l ≤ m)
    (e : L.Jet l ≃ₗ[JetRing p l R] M.Jet l) :
    ∃ d : L.Jet m ≃ₗ[JetRing p m R] M.Jet m,
      ∀ x, M.lowerJet h (d x) = e (L.lowerJet h x) := by
  apply (L.isBC_lowerJet h).exists_equiv_of_quotient (M.isBC_lowerJet h) (L.rank_jet m)
    (M.rank_jet m) _ _ e
  · intro a
    obtain ⟨a,rfl⟩ := JetRing.of_surjective a
    exact ⟨_, JetRing.lower_of h a⟩
  · intro a
    rw [JetRing.isUnit_iff hl, JetRing.residue_lower, ← JetRing.isUnit_iff]
    exact id

namespace LatFr

abbrev Coord (L : Lat p n R) :=
  L.sub ≃ₗ[WittVector p R] (Fin n → WittVector p R)

/-- A full frame gives a frame of any precision. -/
def ofCoord (l : ℕ∞) (d : Coord L) : LatFr p n l R :=
  ⟨L, _, (isBC_latEntry _ _).comp (IsBC.equiv d)⟩

@[simp] lemma ofCoord_lat (d : Coord L) : (ofCoord l d).lat = L := rfl

lemma ofCoord_coord (d : Coord L) (v : L.sub) :
    (ofCoord l d).coord v = JetRing.of ∘ d v := rfl

@[simp] lemma lower_ofCoord (d : Coord L) (h : l ≤ m) :
    lower h (ofCoord m d) = ofCoord l d :=
  ext rfl (fun _ _ _ ↦ funext fun _ ↦ JetRing.lower_of h _)

variable [ZeroCast R p]

lemma exists_ofCoord (hl : 0 < l) (x : LatFr p n l R) (h : x.lat = L) :
    ∃ d : Coord L, ofCoord l d = x := by
  subst L
  obtain ⟨d,hd⟩ := (x.lat.isBC_jet l).exists_equiv_of_quotient (isBC_latEntry (Fin n) _)
    x.lat.rank (by simpa using HasRank.pi _ (Fin n))
    JetRing.of_surjective (fun a ↦ (JetRing.isUnit_of_iff hl a).mp) (x.jetEquiv rfl)
  exact ⟨d,ext rfl (fun _ _ _ ↦ (hd _).trans (jetEquiv_jet' x _))⟩

lemma lower_surjective (hl : 0 < l) (h : l ≤ m) :
    Function.Surjective (lower h : LatFr p n m R → _) := by
  intro x
  obtain ⟨d,e⟩ := x.exists_ofCoord hl rfl
  exact ⟨_,(lower_ofCoord d h).trans e⟩

def topCoord (x : LatFr p n ⊤ R) : Coord x.lat :=
  (x.exists_ofCoord (by simp) rfl).choose

@[simp] lemma ofCoord_topCoord (x : LatFr p n ⊤ R) : ofCoord ⊤ x.topCoord = x :=
  (x.exists_ofCoord (by simp) rfl).choose_spec

@[simp] lemma topCoord_ofCoord (d : Coord L) : (ofCoord ⊤ d).topCoord = d := by
  apply LinearEquiv.ext
  intro v
  funext i
  apply JetRing.topEquiv.injective
  have e := ofCoord_topCoord (ofCoord ⊤ d)
  change mk L _ _ = mk L _ _ at e
  exact congrArg (fun c ↦ c v i) (eq_of_heq (mk.inj e).2)

end LatFr

lemma Frames.lower_surjective {E : Type} [ZeroCast R p] (hl : 0 < l) (h : l ≤ m) :
    Function.Surjective (Frames.lower h : Frames p n E m R → _) := by
  intro x
  choose y hy using fun i ↦ LatFr.lower_surjective hl h (x i)
  exact ⟨y,funext hy⟩

end OAI.NumberTheory.Langlands.LatticeModifications
