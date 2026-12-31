module

public import OAI.NumberTheory.Langlands.LatticeModifications.Deep
public import OAI.NumberTheory.Langlands.AG.TwistCompare
public import OAI.NumberTheory.Langlands.AG.Gr.TwistVector
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.FpqcTools

/-! # The twisted high open approximation -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

open Gr

variable {k : Type} [Field k] {P B : Space k} {p : P ⟶ B}

lemma lift_kpt (hp : ZarSurj p) (x : pt k ⟶ B) :
    ∃ y, y ≫ p = x := by
  have : IsLocalRing (baseAlg k) := inferInstanceAs (IsLocalRing k)
  let f := (ptIso k).inv ≫ x
  obtain ⟨z,e⟩ := ZLocal.localRing (hp (f.app (𝟙 _)))
  rw [B.map_id] at e
  exact ⟨(ptIso k).hom ≫ ofPoint z, by
    rw [Category.assoc,ofPoint_comp,e,ofPoint_app_id]
    exact (ptIso k).hom_inv_id_assoc x⟩

variable {U V Y Z : Space k} {q : Z ⟶ B} {t : P ×ₛ V ⟶ Z}
  {m : U ⟶ V} {f : Y ⟶ Z} {u : P ×ₛ U ⟶ Y}

lemma slim_twist (hp : ZarSurj p) (h : IsPullback prod.fst t p q)
    (s : IsPullback (prod.map (𝟙 P) m) u t f)
    {d} (hi : dimSet (Set.range (ptMap m))ᶜ ≤ dimBound d) :
    Slim (Set.range (ptMap f))ᶜ q d := by
  intro x
  obtain ⟨a,rfl⟩ := lift_kpt hp x
  let v := prod.lift (toPt V ≫ a) (𝟙 V)
  have r : IsPullback (toPt V) v a prod.fst :=
    IsPullback.of_bot (show IsPullback (toPt V) (𝟙 V) (𝟙 _) (toPt _) from .id_vert _ )
      rfl (prod.isPullback P V)
  refine ⟨V,v ≫ t,(r.paste_vert h).flip,?_⟩
  let v' := prod.lift (toPt U ≫ a) (𝟙 U)
  have e : m ≫ v ≫ t = v' ≫ u ≫ f := by
    rw [← s.w]
    rfl
  refine (dimSet_mono ?_).trans hi
  rintro _ h' ⟨y,rfl⟩
  exact h' ⟨ptMap (v' ≫ u) y, by rw [← ptMap_comp, ← ptMap_comp, e, Category.assoc]⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [AffineHomotopyAPI k] [FlatCyclesAPI k] [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k]
  [Good (pt k)] [RatBoundAPI k]
  {G : Space k} [Gr G] {b : Ac G P} {a : Ac G U}
  {ι : Type} [Finite ι]

lemma twistHigh [Zariski B] [Zariski Z] {r : Rep G ι}
    {t : P ×ₛ U ⟶ Z} (h : b.IsTwist a p q t)
    {j : U ⟶ AffSpace (pt k) ι} (hj : OpenImm j) (e : a.Equivariant r.affine j)
    {N : ℤ} (hi : dimSet (Set.range (ptMap j))ᶜ ≤ dimBound (Nat.card ι - N)) :
    Windowed q N := by
  obtain ⟨E,he,_,h'⟩ := rep_total r h.torsor
  obtain ⟨f,ef,s,hf⟩ := h.compare_open h' e hj
  rw [← ef]
  exact approx_slim hf (total_homotopy he) (by
    rw [neg_neg]
    exact slim_twist h.torsor.surj h'.pb s hi)

end OAI.NumberTheory.Langlands.LatticeModifications
