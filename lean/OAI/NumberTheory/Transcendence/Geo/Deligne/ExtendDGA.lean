module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.ExtendPair
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodAction

/-!
# Units of extensions
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace Site

variable (S : Site) {P : S.Objᵒᵖ ⥤ Cx}

lemma exists_assocElt {i : ℤ} (e : ∀ U, (P.obj (op U)).E i)
    (he : ∀ {U V} (f : U ⟶ V), (P.map f.op).f i (e V) = e U) :
    ∃ g : (S.assocCx P).globalCx.E i, ∀ p U (x : S.ptOver U p),
      g.1 p () = (S.cxGerm P x).f i (e U) := by
  have helper (p : S.pt) : ∃ y, ∀ U (x : S.ptOver U p),
      y = (S.cxGerm P x).f i (e U) := by
    obtain ⟨V,⟨z⟩⟩ := S.inhabited p
    refine ⟨(S.cxGerm P z).f i (e V), fun U x => ?_⟩
    obtain ⟨_,_,_,_,rfl,rfl⟩ := S.refine_pair z x
    rw [← S.cxGerm_map, ← S.cxGerm_map, he, he]
  choose y hy using helper
  exact ⟨⟨fun p _ => y p, fun U _ _ =>
    (S.cxGerm_good P i (e U)).congr (fun p x => (hy p U x).symm)⟩, hy⟩


lemma dga_assocPairing {q : Cx.PairingF P P P} {e : ∀ U, (P.obj (op U)).E 0}
    (h : ∀ U, (q.app (op U)).DGA (e U))
    {g : (S.assocCx P).globalCx.E 0}
    (hg : ∀ p U (x : S.ptOver U p), g.1 p () = (S.cxGerm P x).f 0 (e U)) :
    (S.assocPairing q).DGA g := by
  intro p
  change ((S.assocPairing q).app p).DGA (g.1 p ())
  refine ⟨S.assoc_assocPairing q q q q (fun U => (h U.unop).assoc) p, ?_, ?_, ?_⟩
  · obtain ⟨U,⟨x⟩⟩ := S.inhabited p
    rw [hg p U x]
    exact (h U).cycle_one.map _
  · intro i s
    obtain ⟨U,x,_,rfl⟩ := S.cxGerm_surj P i s
    rw [hg p U x, assocPairing_germ, (h U).one_mul]
  · intro i s
    obtain ⟨U,x,_,rfl⟩ := S.cxGerm_surj P i s
    rw [hg p U x, assocPairing_germ, (h U).mul_one]

end Site

namespace Deligne

attribute [local implicit_reducible] SnPair.openF

variable {K : Type} [Field K] {P : (SNC K)ᵒᵖ ⥤ Cx}

lemma extendPair_dga {p : Cx.PairingF P P P} {e : ∀ W, (P.obj (op W)).E 0}
    (h : ∀ W, (p.app (op W)).DGA (e W))
    (he : ∀ {W W'} (f : W ⟶ W'), (P.map f.op).f 0 (e W') = e W) :
    ∃ g : ∀ X, ((extend P).obj (op X)).E 0,
      (∀ W : SNC K, ((unit P).app (op W)).f 0 (e W) = g W.U) ∧
      (∀ {X Y} (f : X ⟶ Y), ((extend P).map f.op).f 0 (g Y) = g X) ∧
      ∀ X, ((extendPair p).app (op X)).DGA (g X) := by
  obtain ⟨g,hg⟩ := (valSite K).exists_assocElt (P := P) e he
  have dga : (assocPair p).DGA g := (valSite K).dga_assocPairing h hg
  refine ⟨fun X => ((associated P).intoCochains (valRep X)).f 0
    (((associated P).globalRes _).f 0 g),
    fun W => ?_, fun _ => rfl, fun X => dga.onCochains (valRep X)⟩
  have eq : ((germSections P).app (op W)).f 0 (e W) =
      ((associated P).globalRes (valRep W.U)).f 0 g :=
    atPt_ext (fun v x => (hg v W x).symm)
  exact congrArg (((associated P).intoCochains _).f 0) eq

lemma extendPair_dga_full {F : (SchFT K)ᵒᵖ ⥤ Cx}
    {p : Cx.PairingF F F F} {e : ∀ X, (F.obj (op X)).E 0}
    (h : ∀ X, (p.app (op X)).DGA (e X))
    (he : ∀ {X Y} (f : X ⟶ Y), (F.map f.op).f 0 (e Y) = e X)
    (X : SchFT K) :
    ((extendPair (restrictPair p)).app (op X)).DGA
      (((fullUnit F).app (op X)).f 0 (e X)) := by
  obtain ⟨g,u,n,dga⟩ := extendPair_dga (p := restrictPair p) (fun W => h W.U) (fun f => he f.U)
  have eq : ((fullUnit F).app (op X)).f 0 (e X) = g X := by
    refine extend_ext fun W f => ?_
    rw [Cx.NatX.naturality_apply, he, n, fullUnit_app]
    exact u W
  rw [eq]; exact dga X

end Deligne

end OAI.NumberTheory.Transcendence
