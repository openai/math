module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Dome
public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Noetherian induction in a refuge -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}
open Dormant Site
variable {X : Space R.k}
  {m : Prop} {z : i.Q.Pixel} {L : ELine i.Q.gd}
  [Finite σ] [C.Wealthy]
  [CladAPI R.k] [DressAPI R.k] [EulerAPI R.k] [EngineAPI.{max 1 u} R.k]
  [ChartDimAPI R.k] [GD.FloorAPI R.k] [StampAPI] [AmpleAPI] [MistSprayAPI R.k]

open TopologicalSpace

private theorem globe_closed (p : PerfectQP X) {M : ELine (GD.discrete X)} (a : Ample M.val)
    (s : Seed m i L) (d : Closeds X.Pt) (x : pile X)
    (h : z ≤ i.cap)
    {f : z.space ⟶ X} (g : GD.Map z.gd (GD.discrete X) f)
    (e : (L.pull z.map).sheaf ≅ (M.pull g).sheaf)
    (l : ∀ q, ptMap f q ∈ d) :
    Ask m z (WK.pullG g (fun _ _ => h (z.mem _)) x) := by
  have := p.charted.noetherian
  induction d using (wellFounded_lt (α := Closeds X.Pt)).induction generalizing z with
  | h d ih =>
    let t : (GD.discrete X).Pixel := ⟨_,d.isClosed,fun _ => Iff.rfl⟩
    let b : GD.Map (GD.discrete t.space) _ _ := GD.fromDiscrete (GD.discrete X) t.inc
    have j := p.charted.red_closed d.isClosed
    have q : PerfectQP t.space := p.red d.isClosed.isLocallyClosed
    have r : Ample (M.pull b).val := a.pull_affine j.affine
    let v := t.discreteLift z.reduced g l
    refine dome q r s h v e _ (WK.pullG b (Set.subset_univ _) x) ?_ ?_
    · exact (WK.pullG_trans v b _ _ _ _).symm
    intro c hc n u k g'
    have d' := j.pt.isClosedMap c hc
    let w : Closeds X.Pt := ⟨_,d'⟩
    have lt : w < d := by
      refine lt_of_le_not_ge (fun _ ⟨y,_,e⟩ => e ▸ t.mem y) fun l =>
        n (Set.eq_univ_of_forall fun y => ?_)
      obtain ⟨z,h,e⟩ := l (t.mem y)
      exact j.pt.injective e ▸ h
    unfold zoomK Node.Map.kPull
    have hu := k.trans h
    erw [← WK.pullG_trans (s := (i.spot u).cap) (u:=Set.univ) (zoom k).map g _ _
      (fun _ _ => hu (u.mem _))]
    exact ih w lt hu ((zoom k).map.trans g) ((EQC.pull (zoom k).map).mapIso e)
      (fun y => ⟨_,g' y,(ptMap_comp _ t.inc y).symm⟩)

theorem globe (p : PerfectQP X) {M : ELine (GD.discrete X)} (a : Ample M.val)
    (s : Seed m i L) (h : z ≤ i.cap)
    {f : z.space ⟶ X} (g : GD.Map z.gd (GD.discrete X) f)
    (e : (L.pull z.map).sheaf ≅ (M.pull g).sheaf) (x : pile X) :
    Ask m z (WK.pullG g (fun _ _ => h (z.mem _)) x) :=
  globe_closed p a s ⊤ x h g e fun _ => trivial

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
