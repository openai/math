module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SetFlat.Lives
import OAI.NumberTheory.Langlands.AG.SchemeFpqc
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape MulOpposite Rain
variable {R : Roster} {S : Shape R} {D : Setting R} {r : Reed S} {A B : R.Alg}

namespace SetFlat.Ink
open Limits

variable [PerfectRing A R.p] {b : SetFlat S}
  (c : Ink b D r) [FpqcSheaf r.Y]
  (h : Spots r.Y) (x : Inspector S A)

include h
private lemma glue (t : FlatCover A) [∀ i, PerfectRing (t.B i) R.p]
    (ok : ∀ i, ∃ z, c.Lives (x.map (t.f i)) z) :
    ∃ z, c.Lives x z := by
  choose w l using ok
  have sectionEx d : ∃ y, ∀ i, r.Y.map (t.f i) y = w i d := by
    refine Exists.imp ?_ (FpqcSheaf.exists_point (X := r.Y)
      (fun φ u => ∃ i g, t.f i ≫ g = φ ∧ r.Y.map g (w i d) = u)
      ?_ ?_ ⟨t,fun i _ g => ⟨_,i,g,rfl,rfl⟩⟩)
    · exact fun {_} e i => e _ _ ⟨i,𝟙 _,Category.comp_id _,r.Y.map_id _⟩
    · rintro _ _ ψ _ _ ⟨i,g,rfl,rfl⟩
      exact ⟨i,g ≫ ψ,(Category.assoc ..).symm,r.Y.map_comp ..⟩
    · rintro _ _ _ _ ⟨i,f,rfl,rfl⟩ ⟨j,g,e,rfl⟩
      rw [← pushout.inl_desc _ _ e.symm]
      conv_rhs => rw [← pushout.inr_desc _ _ e.symm]
      rw [Space.map_comp,Space.map_comp]
      have li := (l i).map (pushout.inl (t.f i) (t.f j))
      rw [← Inspector.map_comp,pushout.condition,Inspector.map_comp] at li
      have := poPerfect (t.f i) (t.f j)
      exact congrArg _ (li.unique ((l j).map _) h d)
  choose z e using sectionEx
  refine ⟨z,?_,?_⟩
  · refine IsLocallyConstant.iff_isOpen_fiber.mpr fun y => ?_
    convert isOpen_iInter_of_finite (fun i => (l i).lc {r.Y.map (t.f i) y}) using 1
    ext d
    simp only [Set.mem_iInter,Set.mem_preimage,Set.mem_singleton_iff,← e]
    refine ⟨by intro; subst y; simp, fun eq => FpqcSheaf.eq ⟨t,?_⟩⟩
    intro i _ g
    rw [Space.map_comp,Space.map_comp,eq]
  · intro P φ f j m d
    obtain ⟨i,p,k⟩ := t.cover (primeMap φ P.star)
    obtain ⟨Q,ψ,g,s,-⟩ := P.extends_prime φ _ p k.symm
    apply h.beam P Q ψ
    rw [← Space.map_comp,s,Space.map_comp,e,← Space.map_comp]
    refine (l i).on Q _ _ _ ?_ d
    rw [← Inspector.map_comp,← s,Inspector.map_comp,m,
      Inspector.map_smul,Inspector.map_comp]

lemma of_open (ok : ∀ p : PrimeSpectrum A, ∃ s ∉ p.asIdeal, ∃ z,
    c.Lives (x.map (toAway s)) z) : ∃ z, c.Lives x z := by
  have : Ideal.span {s | ∃ z, c.Lives (x.map (toAway s)) z} = ⊤ :=
    span_top_iff.mpr fun p => (ok p).imp fun _ => And.symm
  obtain ⟨U,sub,eq⟩ := (Ideal.span_eq_top_iff_finite _).mp this
  let t : FlatCover A := {
    I := U
    B := fun s => AwayAlg s.val
    f := fun s => toAway s.val
    flat := fun s => flat_toAway s.val
    cover := fun p => by
      obtain ⟨s,hs,hp⟩ := span_top_iff.mp eq p
      exact ⟨⟨s,hs⟩,exists_primeMap_toAway hp⟩
  }
  have : ∀ i, PerfectRing (t.B i) R.p := fun _ => perfectRing_away _ _
  exact c.glue h x t (fun i => sub i.property)

lemma of_pull (ok : ∀ {B : R.Alg} [PerfectRing B R.p]
    (y : Inspector S B) (f : b.H ⟶ B), y.x = (S.atlas ⊤).map f b.x → ∃ z, c.Lives y z) :
    ∃ z, c.Lives x z := by
  obtain ⟨B,_,g,f,k,s,e⟩ := b.pull x.x
  let t : FlatCover A := {
    I := Unit
    B := fun _ => B
    f := fun _ => g
    flat := fun _ => k
    cover := fun p => ⟨(),s p⟩
  }
  have : ∀ i, PerfectRing (t.B i) R.p := fun _ => inferInstanceAs (PerfectRing B R.p)
  exact c.glue h x t (fun _ => ok _ f e)

end SetFlat.Ink
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
