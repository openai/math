module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CotangentSlopeLaw.Slope
public import OAI.NumberTheory.Langlands.AG.GD.TileRestriction
import OAI.NumberTheory.Langlands.AG.RedCore
import OAI.NumberTheory.Langlands.PerfectionPullback

/-!
# Using panel slope bounds at any point
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands
open _root_.CategoryTheory Langlands.AG Tangent Space
variable {R : Roster} [ChartedAPI R.k]

lemma CotangentSlopeLaw.everywhere (law : CotangentSlopeLaw)
    {S : Shape R} (j : S.Panel)
    {X : Space R.k} {G : GD X} [PerfectLocal R.p X] [PerfectLocal R.p G.arr]
    (b : G.TileBase)
    {f} (g : GD.Map G (S.gd 1) f)
    {ι : Type} {E : ι → EQC G} {i : ι} {m : ℕ} {L : ELine G}
    (e : E i ≅ (EQC.pull g).obj (S.cotangent j).eqc)
    (c : EQC.word E (List.replicate m i) ⟶ L.sheaf)
    (hm : 0 < m) (hc : FiberPure c)
    {a : EPicR G} {δ : ℝ} (hd : 0 ≤ δ)
    (money : ((EQC.pull g).obj (S.activePane j).dst.eqc).Funds R.p a δ)
    {x} (hx : x ∈ QC.surjLocus c.hom) :
    a + a + (δ / (m : ℝ)) • EPicR.cls L ∈ G.weakAt x := by
  obtain ⟨u,p,hu⟩ := b.hull_point x
  let T := G.hull {x}
  have h := G.isClosed_hull {x}
  have s := G.stable_hull {x}
  have : PerfectLocal R.p (X.red T).space := PerfectLocal.red _ h
  let t := G.redMap T
  have : PerfectLocal R.p (G.red T).arr :=
    (b.cart_red s h.isLocallyClosed).sq.perfectLocal (p := R.p)
  rw [← p, ← GD.weakAt_red_iff s h,map_add,map_add,map_smul,EPicR.pull_cls]
  refine law S j (t.trans g) (E := fun k => (EQC.pull t).obj (E k)) (i := i)
    (m := m) (L := L.pull t)
    ((EQC.pull t).mapIso e) ((EQC.pull t).map c) hm (hc.pull t) hd (money.pull t) hu ?_
  change u ∈ QC.surjLocus ((QC.pull (X.red T).ι).map c.hom)
  rw [QC.surjLocus_pull]
  exact Set.mem_preimage.mpr (p.symm ▸ hx)

lemma unit_weak
    {k : Type} [Field k] {X : Space k} {G : GD X} {L : ELine G}
    (u : EQC.unit G ⟶ L.sheaf) {x} (hx : x ∈ QC.surjLocus u.hom) :
    EPicR.cls L ∈ G.weakAt x := by
  refine GD.weakAt_of_section L (QC.Sec.ofHom u.hom) ?_ ?_
  · intro A x y a h; exact (u.app_act h (1 : A)).symm
  induction x using Pt.inductionField with
  | point K x =>
    have : IsLocalRing (CommAlgCat.of k K) := inferInstanceAs (IsLocalRing K)
    obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val x
    apply (QC.Sec.point_mem_nonvanishing_frame _ e _).mpr
    rw [QC.surjLocus_field] at hx
    intro h
    have h0 : e.coeff (u.hom.app x (1:K)) = 0 := h
    obtain ⟨a,ha⟩ := hx e.vec
    have eq := (u.hom.appL x).map_smul (a : K) (1 : K)
    change u.hom.app x ((a:K) * 1) = (a:K) • u.hom.app x (1 : K) at eq
    rw [mul_one,ha] at eq
    have bad := e.coeff_vec
    rw [eq, e.coeff_smul,h0] at bad
    simp at bad

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
