module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pitched
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Model

/-!
# Solve over a chart around a special prime

If all hot centers are principal on a pitched chart, there is a
principal neighborhood of each special point admitting a joined
partner, in a form allowing any base change preserving regularity.
This statement is for the full atlas (all digits).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle

open AG CategoryTheory JetRing Exchange Profile
open _root_.WittVector (teichmuller constantCoeff)

section
variable {n p : ℕ} {E C : Type} [CommRing C] [Fact p.Prime]
  [ZeroCast C p] [PerfectRing C p] {l r t : C}

private lemma local_gauge (hp : Pitch l r t) (a : TipData n E)
    (g : Gauge n E (JetRing p ⊤ C))
    (cen : ∃ u, center a.x a.y t (Gauge.map (residue (by simp)) g) = Ideal.span {u})
    (I : Ideal C) (hi : I.IsPrime) (ht : t ∈ I) :
    ∃ s ∉ I, ∀ {D : Type} [CommRing D] [ZeroCast D p] [PerfectRing D p]
      (f : C →+* D), IsUnit (f s) → IsRegular (f t) →
      ∃ d : Square n E (JetRing p ⊤ D),
        d.Valid a.x a.y (of (p - teichmuller p (f l))) (of (p - teichmuller p (f r))) ∧
        d.g = Gauge.map (JetRing.map f) g := by
  obtain ⟨T,rfl,good,gl,gr⟩ := hp.tile p
  obtain ⟨w,rfl⟩ : ∃ w, Gauge.map of w = g :=
    ⟨Gauge.map topEquiv.symm.toRingHom g, congrArg (fun φ => Gauge.map φ g)
      (show of.comp topEquiv.symm.toRingHom = RingHom.id _ from
        RingHom.ext topEquiv.apply_symm_apply)⟩

  obtain ⟨u,e⟩ := cen
  have rw0 : Gauge.map (residue (show (0 : ℕ∞) < ⊤ by simp)) (Gauge.map of w) =
      Gauge.map constantCoeff w :=
    congrArg (fun φ => Gauge.map φ w)
      (show (residue (show (0 : ℕ∞) < ⊤ by simp)).comp of = constantCoeff
       from RingHom.ext (residue_of (by simp)))
  rw [rw0] at e
  obtain ⟨v,hv⟩ : u ∣ T.t := by
    rw [← Ideal.mem_span_singleton,← e]
    exact Ideal.subset_span (Set.mem_insert ..)
  obtain ⟨s,hs,h⟩ := modelKit.solve a.rx a.ry good ⟨hv,e⟩ I hi ht
  refine ⟨s,hs,?_⟩
  intro D _ _ _ f fs ft
  have g1 : (T.map f).γ = p - teichmuller p (f l) := by simp [Tile.map_γ,gl]
  have g2 : (T.map f).α = p - teichmuller p (f r) := by simp [Tile.map_α,gr]
  have un := good.unit.map (WittVector.map f)
  rw [map_sub] at un
  obtain ⟨d,j⟩ := h f fs ⟨ft,un,g1.symm ▸ modelKit.standard _,g2.symm ▸ modelKit.standard _⟩
  rw [← g1,← g2]
  refine ⟨_,j.valid.map of,?_⟩
  change Gauge.map of d.g = _
  rw [j.left]
  exact congrArg (fun φ => Gauge.map φ w)
    (show of.comp (WittVector.map f) = (JetRing.map f).comp of from
      RingHom.ext fun z => (map_of ..).symm)
end

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : R.Alg} {q : S.inputs A} {x : S.atlas ⊤ A}
  {t : R.I → R.Coord A} {I : Ideal (R.Coord A)}

theorem joins_local (hi : I.IsPrime)
    (hyp : ∀ i a (h : (r.tip i).info = some a),
      r.Pitched h q (t i) ∧ t i ∈ I ∧
      ∃ u, r.coreIdeal h (by simp) (t i) x = Ideal.span {u}) :
    ∃ s ∉ I, ∀ {B : R.Alg} (f : A ⟶ B), IsUnit (core.map R.p f s) →
      (∀ i a, (r.tip i).info = some a → IsRegular (core.map R.p f (t i))) →
      ∃ y, r.Joins (S.inputs.map f q) ((S.atlas ⊤).map f x) y := by
  have slot (i : R.I) :
      ∃ s ∉ I, ∀ {B : R.Alg} (f : A ⟶ B), IsUnit (core.map R.p f s) →
        (∀ a, (r.tip i).info = some a → IsRegular (core.map R.p f (t i))) →
        ∃ y, (r.tip i).Joins (fun j => S.tags ⊤ (S.inputs.map f q) ⟨i,j⟩)
          (((S.atlas ⊤).map f x) i) y := by
    obtain ⟨_|a,h⟩ : ∃ z, (r.tip i).info = z := ⟨_,rfl⟩
    · exact ⟨1,(Ideal.ne_top_iff_one _).mp hi.ne_top,fun _ _ _ => Tip.joins_none h ..⟩
    obtain ⟨hp,ht,c⟩ := hyp i a h

    obtain ⟨s,hs,k⟩ := local_gauge hp a (r.hotG h x) c I hi ht
    refine ⟨s,hs,?_⟩
    intro B f fs reg
    obtain ⟨d,v,g⟩ := k (core.map R.p f).hom.toRingHom fs (reg a h)
    obtain ⟨y,j,-⟩ := Tip.joins_some h (tag := fun j => S.tags ⊤ (S.inputs.map f q) ⟨i,j⟩)
      (((S.atlas ⊤).map f x) i) d v g
    exact ⟨y,j⟩
  choose s hs k using slot
  refine ⟨∏ i, s i, ?_, ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨i,-,e⟩
    exact hs i e
  intro B f fs reg
  choose y j using fun i => k i f
    (isUnit_of_dvd_unit
      (map_dvd (core.map R.p f).hom (Finset.dvd_prod_of_mem s (Finset.mem_univ i))) fs)
    (reg i)
  exact ⟨y,j⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
