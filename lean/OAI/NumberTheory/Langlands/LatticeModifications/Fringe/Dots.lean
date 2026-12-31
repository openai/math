module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.DotRule
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.StillRigid
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.ClosedReduced
public import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
import OAI.NumberTheory.Langlands.AG.PerfectionPoint

/-!
# Detection on dots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory TopologicalSpace

variable {k : Type} [Field k] {X Y : Space k}

/-- Dots meet every nonempty locally closed set. -/
def Dotted (X : Space k) : Prop :=
  ∀ ⦃S : Set X.Pt⦄, IsLocallyClosed S → S.Nonempty → ∃ x, spot x ∈ S

lemma dotted [IsAlgClosed k] (h : PerfectQP X) : Dotted X :=
  fun {_} hs hn => h.exists_ratPt hs hn

lemma Dotted.bright (h : Dotted X) : Bright X := by
  intro S hs hx t
  by_contra hn
  obtain ⟨x,ex⟩ := h hs.isClosed_compl.isLocallyClosed ⟨_,hn⟩
  exact ex (hx x)

lemma Dotted.closed (h : Dotted X) {S : Set X.Pt} (hs : IsClosed S)
    (hx : ∀ x, spot x ∈ S) (t : X.Pt) : t ∈ S := by
  by_contra hn
  obtain ⟨x,ex⟩ := h hs.isOpen_compl.isLocallyClosed ⟨_,hn⟩
  exact ex (hx x)

lemma Dotted.eq (h : Dotted X) (hr : Reduced X) (hs : Separated Y.toPt)
    {f g : X ⟶ Y} (e : ∀ x : Dot X, f.app x = g.app x) : f = g := by
  let u : X ⟶ pb Y.toPt Y.toPt := pb.lift f g rfl
  let d := diagonal Y.toPt
  have : ∃ v, v ≫ d = u := by
    apply hs.diagonal.exists_lift hr
    rintro _ ⟨t,rfl⟩
    refine h.closed (hs.diagonal.pt.isClosed_range.preimage (continuous_ptMap u)) ?_ t
    intro x
    refine ⟨spot (f.app x),?_⟩
    have z : d.app (f.app x) = u.app x := Subtype.ext (Prod.ext rfl (e x))
    unfold spot
    rw [ptMap_point,ptMap_point,z]
  obtain ⟨v,hv⟩ := this
  change u ≫ pb.fst _ _ = u ≫ pb.snd _ _
  rw [← hv]
  rfl

lemma noetherian (h : PerfectQP X) : NoetherianSpace X.Pt := by
  obtain ⟨p,_,_,_,Y,_,⟨e⟩⟩ := h
  have : NoetherianScheme (pt k) := (OpenImm.of_isIso (ptIso k).hom).noetherian
  have := (QP.finiteType Y).noetherian
  exact ((PerfectEquiv.of_isIso p e.hom).comp (.proj p Y)).isHomeomorph.isInducing.noetherianSpace

set_option backward.isDefEq.respectTransparency.types false in
lemma sharp [IsAlgClosed k] [ChartedAPI k] (h : PerfectQP X) : Sharp X := by
  intro c a b e
  have q := h.openImm c.openImm
  let eval (a : c.A) : CommAlgCat.of k (Polynomial k) ⟶ c.A :=
    CommAlgCat.ofHom (Polynomial.aeval a)
  have : Spec.map (eval a) = Spec.map (eval b) := by
    apply (dotted q).eq q.charted.reduced (QcSepScheme.sep _)
    intro φ
    change eval a ≫ φ = eval b ≫ φ
    apply CommAlgCat.hom_ext
    apply Polynomial.algHom_ext
    simpa [eval] using e φ
  have r := Spec.map_injective this
  simpa [eval] using congrArg (fun φ => φ.hom Polynomial.X) r

lemma solid (f : X ⟶ Y) (hy : Separated Y.toPt) (hr : Reduced (Spec (baseAlg k))) :
    Solid f := by
  intro y
  have c : ClosedImm (ofPoint y) :=
    ClosedImm.of_comp (ClosedImm.of_isIso (ptIso k).inv) hy
  refine ⟨_, c.pt.isClosed_range.preimage (continuous_ptMap f), ?_, ?_⟩
  · intro x hx
    have : ∃ g, g ≫ ofPoint y = ofPoint (f.app x) := by
      apply c.exists_lift hr
      rintro _ ⟨t,rfl⟩
      have := (ptSpec (baseAlg k)).injective.subsingleton
      erw [show t = point (X := Spec _) (𝟙 _) ⊥ from Subsingleton.elim _ _,
        ptMap_point,ofPoint_app,map_id,← ptMap_point]
      exact hx
    obtain ⟨g,e⟩ := this
    have eg : g = 𝟙 _ := by rw [← cancel_mono (ptIso k).inv]; rfl
    rw [eg,Category.id_comp] at e
    simpa only [ofPoint_app,map_id] using congrArg (fun u => Hom.app u (𝟙 _)) e.symm
  · intro A x φ e
    rintro _ ⟨t,rfl⟩
    exact ⟨point (X := Spec _) φ t,by erw [ptMap_point,ofPoint_app,ptMap_point,e]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
