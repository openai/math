module

public import OAI.NumberTheory.Langlands.LatticeModifications.RelPic
import OAI.NumberTheory.Langlands.HasRankExact

/-! # Tools for comparing relative Picard classes -/

@[expose] public section
noncomputable section
open CategoryTheory
open scoped TensorProduct

namespace OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
variable {X : Space k} {G : GD X} {n n' : ℕ} {s : GhostSystem p G n} {t : GhostSystem p G n'}
variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]
variable {L M : s.Lat}

/-- Identify a lattice quotient with any bundle given a quotient rule. -/
lemma Down.iso_of_rule {r} (h : L.Down r M) {E : EQC G} (rank : E.val.HasRank r)
    (f : L.Rule E)
    (hf : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (v : (L.atPt x).sub),
      v.val ∈ (M.atPt x).sub → f.app x v = 0)
    (sur : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A), Function.Surjective (f.app x)) :
    Nonempty (L.quot M h.le ≅ E) := by
  obtain ⟨g,hg⟩ := exists_desc _ _ h.le f (fun _ _ => hf)
  have : IsIso g := by
    refine EQC.isIso_of_perfect p _ fun A _ x => ?_
    have hp : Function.Surjective (g.hom.appL x) := fun y => by
      obtain ⟨v,rfl⟩ := sur x y
      exact ⟨_, hg A x v⟩
    exact ⟨(h.hasRank x).injective_of_surjective (rank x) hp,hp⟩
  exact ⟨asIso g⟩

variable [RelPicAPI p k]

lemma Down.relPic_congr {r} (h : L.Down r M) {L' M' : t.Lat} (h' : L'.Down r M')
    (e : L.quot M h.le ≅ L'.quot M' h'.le) :
    L.relPic M = L'.relPic M' := by
  rw [h.relPic, h'.relPic, EQC.det_congr e _ h'.hasRank]

lemma UnitWalk.relPic_map (w : UnitWalk L M) (f : s.Lat → t.Lat)
    (g : (ℚ ⊗[ℤ] EPic G) →ₗ[ℚ] ℚ ⊗[ℤ] EPic G)
    (near : ∀ {L M}, Near L M → Near (f L) (f M))
    (base : ∀ {L M}, Down 1 L M → relPic (f L) (f M) = g (relPic L M)) :
    relPic (f L) (f M) = g (relPic L M) := by
  induction w with
  | down h => exact base h
  | refl => rw [relPic_self,relPic_self,map_zero]
  | symm w ih => rw [← (near w.near).relPic_neg, ih, ← map_neg, w.near.relPic_neg]
  | trans w v ih kh =>
    rw [← (near w.near).relPic_add (near v.near), ih, kh, ← map_add, w.near.relPic_add v.near]

lemma UnitWalk.relPic_eq (w : UnitWalk L M) (f : s.Lat → t.Lat)
    (near : ∀ {L M}, Near L M → Near (f L) (f M))
    (base : ∀ {L M}, Down 1 L M → relPic (f L) (f M) = relPic L M) :
    relPic (f L) (f M) = relPic L M :=
  w.relPic_map f LinearMap.id near base

end OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat
