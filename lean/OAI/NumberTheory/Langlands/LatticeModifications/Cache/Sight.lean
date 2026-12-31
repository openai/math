module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Sharp
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Curtain
public import OAI.NumberTheory.Langlands.Probe.Shape
public import OAI.NumberTheory.Langlands.DG.Quot
import OAI.NumberTheory.Langlands.Curtain
import OAI.NumberTheory.Langlands.Probe.Skirt

/-! # Clear panels -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory Filter DG

variable (Z : DGCat.{0})

lemma clear_point : Clear ((Functor.const (Discrete Unit)).obj (𝟭 Z.Obj)) ⊤ := by
  intro cut high X Y n
  have h : ∀ x, cut x := eventually_top.mp high
  let x : Discrete Unit := .mk ()
  exact ⟨n x x (h _) (h _), ⟨fun _ _ e => e x (h _), fun f _ =>
    ⟨f x (h _), fun ⟨()⟩ _ => rfl⟩⟩⟩



variable {T C : Type} [SmallCategory T] [SmallCategory C]

lemma sharp_view (L : C ⥤ T ⥤ Z.Obj) (cut : T → Prop) (F G : C)
    (b : Function.Bijective ((L ⋙
      (Functor.whiskeringLeft _ _ _).obj (FullDom.inc cut)).map (X := F) (Y := G))) :
    Sharp (optics L.flip) cut F G where
  ext _ _ eq := b.injective (NatTrans.ext (funext fun x => eq x.val x.ok))
  full f n := by
    obtain ⟨g,e⟩ := b.surjective
      ⟨fun x => f x.val x.ok, fun _ _ _ => n _ _ _⟩
    exact ⟨g, fun x h => NatTrans.congr_app e ⟨x,h⟩⟩

variable [Stable Z]

lemma clear_curtain [Preadditive T] [Linear ℚ T]
    {K : Shape} {r : Rees.Curtain T K} {l : Filter T} (hi : r.High l) :
    Clear (r.view Z).flip l := by
  intro cut high X Y n
  obtain ⟨_,g⟩ := hi cut high
  have h : r.Confined cut X Y := n
  exact ⟨(g Z).noNeg h, sharp_view Z _ _ _ _ ((g Z).bijective h)⟩


attribute [local irreducible] DGCat.instCategoryObj

omit [Stable Z] in
private lemma screen_flip [Preadditive T] [Linear ℚ T] (k : KillSpec (cpx T)) :
    k.screen Z = (k.curtain.view Z).flip := by
  rw [← Functor.flip_flip (k.screen Z)]
  refine congrArg _ (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => ?_))
  change (k.screen Z).flip.map f = 𝟙 _ ≫ (k.curtain.view Z).map f ≫ 𝟙 _
  erw [Category.id_comp, Category.comp_id]
  exact NatTrans.ext (funext fun x => (k.curtain.view_app f x).symm)

lemma clear_probe [RoofLaw] {ι : Type} [Finite ι] (d : ι → ℕ) :
    Clear (Probe.panel ℚ d Z) (atTop.map (Probe.bundle d)) := by
  have hi : (Probe.spec ℚ d).curtain.High (atTop.map (Probe.bundle d)) := by
    intro cut high
    apply (Probe.spec ℚ d).resolves_curtain
    apply Probe.resolvesOn
    obtain ⟨a,h⟩ := eventually_atTop.mp (eventually_map.mp high)
    exact ⟨a, fun x => h x.level⟩
  unfold Probe.panel
  rw [screen_flip]
  exact clear_curtain Z hi

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
