module

public import OAI.NumberTheory.Langlands.DG.Strictify
public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Cuts
public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Built

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

section Stock

open SealCell

variable {B : SealBase} {s : Seal B} {m : Seal.Mode}
  {D E : DGCat.{0}}

/-- Inputs to both parts of the universal property. -/
structure Stock (s : Seal B) (m : Seal.Mode) : Prop where
  complete (i) : m.Complete (s.price i)
  built : (site B m).Built (key s.gen) (key s.test)
  reflect (t : Tile B.I m) (x : Diag t.cell s.S) :
    Allow B.price t (s.test.comp x) → Allow s.price t x

lemma Stock.allow (h : Stock s m) (t : Tile B.I m) (x : Diag t.cell s.S)
    (w : (site B m).ok t (key x ≫ key s.test)) : Allow s.price t x := by
  apply h.reflect
  rw [← key_comp] at w
  rw [← run_key (s.test.comp x)]
  exact w.1

lemma all_run {K : Shape} (r : K ⟶ D.bar) :
    ∃ x : Diag K D, key x = r :=
  ⟨_,key_run r⟩

end Stock

section Fuel

open SealCell

variable {K L : Shape} {C D S : DGCat.{0}}

lemma Free.triv {r : K ⟶ L} (h : Free r) (C : DGCat.{0}) [Stable C] :
    (r.pull C).TrivFib :=
  ⟨r.pull_fib h.1 _,h.2 C⟩

lemma universal {x : Diag K D} (h : Free (key x)) : Compact.Universal x where
  extend d := (h.triv _).obj_surjective d
  compare {S} _ F G e := by
    let R := (x.pre S).h
    have : R.IsEquivalence := (h.triv S).2.isEquivalence
    exact ⟨R.preimageIso (eqToIso e)⟩

lemma Free.universal {r : K ⟶ D.bar} (h : Free r) : Compact.Universal (run r) :=
  SealRig.universal ((key_run r).symm ▸ h)

/-- Lift a diagram through a strict quasi-equivalence. -/
lemma diagram_either {p : Strict C D} (h : p.QEquiv) (x : Diag K D) :
    ∃ y : Diag K C, Nonempty (p.enh.comp y ≅ x) := by
  obtain ⟨y,e⟩ := (h.post K).2.mem_essImage x
  exact ⟨y,by rw [Strict.enh_comp]; exact e⟩

lemma strict_img {p : Strict C D} (h : p.Fib) {x : Diag K C} {y : Diag K D}
    (e : p.enh.comp x ≅ y) : ∃ x', (p.post K).obj x' = y := by
  rw [Strict.enh_comp] at e
  obtain ⟨x',_,_,h',_⟩ := (h.post K).lift_h e.hom (by infer_instance)
  exact ⟨_,h'⟩

lemma fuel [StrictifyLaw] : Site.Fuel where
  diags {C} _ K := by
    obtain ⟨z,_⟩ := (inferInstance : Stable (K ⤇ C)).zero
    exact ⟨z⟩
  witness {D S} _ _ {K} F x := by
    obtain ⟨R,p,q,_,hp,hq,⟨e⟩⟩ := StrictifyLaw.strictify F
    obtain ⟨y,⟨i⟩⟩ := diagram_either hp x
    let j : q.enh.comp y ≅ F.comp x :=
      (y.pre S).h.mapIso e.symm ≪≫ eqToIso (F.comp_assoc _ _) ≪≫ (F.post K).h.mapIso i
    obtain ⟨z,hz⟩ := strict_img hq j
    exact ⟨{
      R := R
      p := q
      q := p.enh.h
      comm := (eqToIso (F.comp_h p.enh)).symm ≪≫ isoH e ≪≫ eqToIso q.enh_h
      lift := z
      eqn := hz
    }⟩

end Fuel

section Rich

open SealCell

attribute [local instance] DG.hasColimits_shape

variable {B : SealBase} {m : Seal.Mode} {S : DGCat.{0}} [Stable S]
  {x : Diag B.K S} {p : Enh S B.T}

theorem Recipe.rich [StrictifyLaw] (r : Recipe B m x p) : (site B m).Rich p := by
  let J := Over.forget B.T.bar
  exact Site.rich_of fuel p (J.mapCocone r.final) (isColimitOfPreserves J r.colim)
    (run r.unit.left) r.free.universal r.functor _ r.restrict r.sat

namespace Tile

private lemma light_graph (G : Graph) (h : ∀ i j, Subsingleton (G.edge i j))
    [Countable G.Obj] : Light G.shape :=
  ⟨G,rfl,inferInstance,by unfold Compact.Edges; infer_instance⟩

lemma light {I : Type} (t : Tile I m) : Light t.start := by
  cases t
  · exact light_graph arrowGraph fun i j => ⟨by rintro ⟨⟩ ⟨⟩; rfl⟩
  · exact light_graph Shape.oneGraph fun i j => ⟨by rintro ⟨⟩⟩
  · exact light_graph seqGraph fun i j => ⟨by rintro ⟨_⟩ ⟨_⟩; rfl⟩
  · exact light_graph twrGraph fun i j => ⟨by rintro ⟨_⟩ ⟨_⟩; rfl⟩

end Tile

theorem Recipe.furnish [StrictifyLaw] (r : Recipe B m x p) : Furnish B m p := by
  intro t a
  obtain ⟨z,e,u⟩ := r.rich t t.light a
  refine ⟨z,e,?_⟩
  intro y hy k
  obtain ⟨w,⟨b,h⟩,_⟩ := Preferred.unique (f := (t.incl.pull B.T).obj)
    (q := Allow B.price t) (p.comp z) ⟨y,k,hy⟩
  have ok : (site B m).ok t (key w) := by
    change Preferred _ _ (run (key w))
    rw [run_key]
    exact h
  obtain ⟨v,i,j⟩ := u w ok b
  exact ⟨v,i,by rw [j]; exact h.1⟩

end Rich

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig
