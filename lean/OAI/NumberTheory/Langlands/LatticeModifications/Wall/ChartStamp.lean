module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SetFlat.Page
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Ratio

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape MulOpposite Rain
variable {R : Roster} {S : Shape R} {D : Setting R} {r : Reed S} {A B : R.Alg}

namespace Inspector

/-- Available marker here. -/
def stamp [PerfectRing A R.p] (x : Inspector S A) (i : R.I) (h : S.Markable x.x i) :
    R.RatGauge A :=
  x.marker (𝟙 A) i (by rwa [Space.map_id])

lemma stamp_congr [PerfectRing A R.p] {x y : Inspector S A} (e : x = y) (i h h') :
    x.stamp i h = y.stamp i h' := by subst y; rfl

lemma stamp_map [PerfectRing B R.p] (x : Inspector S A) (f : A ⟶ B) (i h) :
    (x.map f).stamp i h = x.marker f i h :=
  x.marker_congr (Category.comp_id _)

lemma stamp_act [PerfectRing A R.p] (x : Inspector S A)
    {a : S.Actor ⊤ A} (ha : a.Fits 0) (i h h') :
    (ha.actInspector x).stamp i h = x.stamp i h' * (Actor.close i a)⁻¹ := by
  change x.stamp i h' * (Actor.close i (Actor.map (𝟙 A) a))⁻¹ = _
  rw [Actor.map_id]

lemma map_actInspector (x : Inspector S A) {a : S.Actor ⊤ A} (ha : a.Fits 0) (f : A ⟶ B) :
    (ha.actInspector x).map f = (ha.map_zero f).actInspector (x.map f) :=
  Inspector.ext (ha.map_act_zero ..) (fun g _ _ _ => by
    simp only [Actor.Fits.actInspector, Inspector.map, Actor.map_comp])

lemma act_smul_eq (x : Inspector S A) {a : S.Actor ⊤ A} (ha : a.Fits 0) (j : R.JAll) :
    ha.actInspector (j • x) = j • ha.actInspector x :=
  Inspector.ext rfl (fun _ _ _ _ => mul_assoc ..)

end Inspector

namespace SetFlat

variable (b : SetFlat S)

lemma pulls {f : b.H ⟶ A} (i) (p : (b.dye i).T ⟶ A)
    (e : (b.dye i).π ≫ p = f) : S.Markable ((S.atlas ⊤).map f b.x) i := by
  subst f
  rw [Space.map_comp]
  exact ⟨_,(b.dye i).mark.map p⟩

lemma reflects (P : Prism R.k) (f : b.H ⟶ P.R)
    [PerfectRing B R.p] [Nontrivial B] (φ : P.R ⟶ B) (i)
    (h : S.Markable ((S.atlas ⊤).map φ ((S.atlas ⊤).map f b.x)) i) :
    S.Markable ((S.atlas ⊤).map f b.x) i := by
  rw [← Space.map_comp] at h
  obtain ⟨p,e⟩ := (b.dye i).sharp _ h
  have hk : RingHom.ker (b.dye i).π.hom ≤ RingHom.ker f.hom := by
    intro t ht
    rw [RingHom.mem_ker]
    rw [RingHom.mem_ker] at ht
    apply φ.hom.injective
    change (f ≫ φ).hom t = _
    rw [← e,map_zero]
    change p.hom ((b.dye i).π.hom _) = _
    rw [ht,map_zero]
  refine b.pulls _ (CommAlgCat.ofHom ((b.dye i).π.hom.liftOfSurjective (b.dye i).surj f.hom hk)) ?_
  ext t
  exact AlgHom.liftOfSurjective_apply _ (b.dye i).surj _ hk t

lemma inspector_eq (P : Prism R.k) (f : b.H ⟶ P.R)
    {x y : Inspector S P.R} (e : x.x = (S.atlas ⊤).map f b.x)
    (e' : y.x = (S.atlas ⊤).map f b.x)
    (h : ∀ i hm hm', x.stamp i hm = y.stamp i hm') : x = y := by
  refine Inspector.ext (e.trans e'.symm) ?_
  intro B _ φ i hx hy
  apply R.rat_ext
  intro C _ hC g
  have := hC.isDomain
  have m := b.reflects P f (φ ≫ g) i (by rw [← e, Space.map_comp]; exact hx.map _)
  have mx : S.Markable x.x i := e.symm ▸ m
  have my : S.Markable y.x i := e'.symm ▸ m
  congr 1
  exact ((x.natural (𝟙 _) _ _ (Category.id_comp _) _
    (by rwa [Space.map_id]) hx).symm.trans (congrArg (R.ratMap _) (h i mx my))).trans
    (y.natural (𝟙 _) _ _ (Category.id_comp _) _ _ hy)

lemma match_iff (P : Prism R.k) (f f' j a ha) :
    b.Match P f f' j a ha ↔
      b.inspector.map f' = j • ha.actInspector (b.inspector.map f) := by
  have val (i h h') :
      (j • ha.actInspector (b.inspector.map f)).stamp i h =
        R.ratConst _ (j i) * ((b.dye i).val f h' * (Actor.close i a)⁻¹) := by
    change _ * (ha.actInspector (b.inspector.map f)).stamp i h = _
    erw [(b.inspector.map f).stamp_act _ _ _ h', Inspector.stamp_map]; rfl
  constructor
  · rintro ⟨e,k⟩
    refine b.inspector_eq P f' rfl e.symm ?_
    intro i h' h
    have hf := (markable_act ha).mp h
    rw [Inspector.stamp_map,val i h hf]
    exact k _ hf h'
  · intro e
    refine ⟨congrArg Inspector.x e,?_⟩
    intro i h h'
    have g := (markable_act ha).mpr h
    have u := Inspector.stamp_congr e i h' g
    erw [Inspector.stamp_map,val i g h] at u
    exact u

end SetFlat
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
