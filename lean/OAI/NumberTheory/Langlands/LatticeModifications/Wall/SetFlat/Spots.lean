module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SetFlat.Beams
import OAI.NumberTheory.Langlands.AG.RedCore

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape MulOpposite Rain
variable {R : Roster} {S : Shape R} {D : Setting R} {r : Reed S} {A B : R.Alg}

namespace SetFlat

def Spots {G : Ground} (X : Space G.k) : Prop :=
  ∀ ⦃A : G.Alg⦄ [PerfectRing A G.p] (x y : X A),
    (∀ p : PrimeSpectrum A, ∃ (P : Prism G.k) (φ : A ⟶ P.R),
      primeMap φ P.star = p ∧ X.map φ x = X.map φ y) → x = y

section
variable {G : Ground} {X Y : Space G.k}

lemma Spots.beam (h : Spots X) (P Q : Prism G.k) (φ : P.R ⟶ Q.R) :
    Function.Injective (X.map φ) :=
  fun _ _ e => h _ _ (fun _ => ⟨Q,φ,(P.star_eq _).trans (P.star_eq _).symm,e⟩)

lemma spots_affine (h : IsAffine X) : Spots X := by
  obtain ⟨B,⟨e⟩⟩ := h
  intro A _ x y hp
  have := isReduced_of_pfrob_bij G.p A
  apply app_injective e.inv
  change @Eq (B ⟶ A) _ _
  ext t
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  rw [← mem_nilradical, PrimeSpectrum.nilradical_eq_iInf, Ideal.mem_iInf]
  intro p
  obtain ⟨P,φ,rfl,k⟩ := hp p
  have z := congrArg e.inv.app k
  rw [e.inv.naturality,e.inv.naturality] at z
  change φ.hom (_ - _) = 0
  rw [map_sub,sub_eq_zero]
  exact congrArg (fun g : B ⟶ P.R => g.hom t) z

lemma spots_of_diag (h : Spots Y) {f : X ⟶ Y} (g : OpenImm (diagonal f)) :
    Spots X := by
  intro A _ x y hp
  let z : pb f f A := ⟨(x,y), h _ _ fun p => by
    obtain ⟨P,φ,rfl,k⟩ := hp p
    exact ⟨P,φ,rfl,by rw [← f.naturality,← f.naturality,k]⟩⟩
  have inside (p) : point z p ∈ Set.range (ptMap (diagonal f)) := by
    obtain ⟨P,φ,rfl,k⟩ := hp p
    have eq : (diagonal f).app (X.map φ x) = (pb f f).map φ z :=
      Subtype.ext (Prod.ext rfl k)
    rw [← point_map,← eq]
    exact ⟨point _ _, rfl⟩
  obtain ⟨u,e⟩ := g.exists_lift_point z inside
  obtain ⟨ex,ey⟩ := Prod.mk.inj (congrArg Subtype.val e)
  exact ex.symm.trans ey

end

lemma Spots.detect (b : SetFlat S) {X : Space R.k} (h : Spots X)
    [PerfectRing A R.p] (x : Inspector S A) (u v : X A)
    (eq : ∀ (P : Prism R.k) (φ : A ⟶ P.R) (f : b.H ⟶ P.R) (j : R.JAll),
      x.map φ = j • b.inspector.map f → X.map φ u = X.map φ v) : u = v := by
  apply h
  intro p
  obtain ⟨P,φ,rfl⟩ := Prism.of_prime p
  obtain ⟨Q,ψ,f,j,k⟩ := b.beam P (x.map φ)
  rw [← Inspector.map_comp] at k
  exact ⟨Q,_,by rw [primeMap_comp,P.star_eq (primeMap ψ Q.star)],eq Q _ f j k⟩

end SetFlat
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
