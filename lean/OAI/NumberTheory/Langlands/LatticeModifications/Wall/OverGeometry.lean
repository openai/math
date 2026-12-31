module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.OverTown
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Glint
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.AnnualPrep

/-!
# Geometry upstairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space Ordnance Lab Mint WT
variable {R : Roster} [ReelBase R] {S : Shape R} {A : Ordnance S}
  {σ : Type} {a l : ℕ}

variable {E : A.Edition σ} {H : A.Heat}
  {i : R.I} {α : Type} [Finite α] {q : Eon} {h : q.Valid S a} {k : 1 ≤ q.l}
  {X : (overStreet E H h i k α).cells}

lemma over_ok (s : E.Sends H) (mi : H.min ≤ q.l)
    (X : (overStreet E H h i k α).cells) :
    E.ok X.1 :=
  s X.1 ⟨mi,X.2.map,X.2.unit,X.2.equivariant⟩

lemma over_ready [ScanAPI R] (b : A.Body) (hv : H.Valid)
    (s : E.Sends H) (le : A.floor ≤ q.l) (mi : H.min ≤ q.l) :
    (overStreet E H h i k α).Ready where
  reed := h.reed_valid ..
  ok := over_ok s mi
  nonempty := by
    obtain ⟨Y,⟨m⟩⟩ := Cell.exists_over b (holds h le i α) k hv.polarized hv.loose
    exact ⟨Y,m⟩
  has x _ f := ⟨⟨_,x.2.trans f⟩,rfl⟩

lemma over_view (X : (overStreet E H h i k α).cells) :
    Together (((overStreet E H h i k α).win X).map.trans (H.M.lug.view h i k α).map)
      X.1.glint := by
  let r := h.reed i α
  let v := X.2.projToTwist_equivariant r (.down _) k
  let w := (H.M.lug.twist r k).equivariant
  refine (v.together_trans w).trans ?_
  refine Together.trans ?_ (X.1.M.special.equivariant.together_trans r.openDry_equivariant).symm
  exact Reframe.Equivariant.together _ _ (X.2.proj_snd r (.down _) k)

lemma over_base (X : (overStreet E H h i k α).cells) :
    Together (((overStreet E H h i k α).win X).map.trans
      (H.M.lug.twist_equivariant k).map) X.2.map.special.gdMap := by
  let v := X.2.projToTwist_equivariant (h.reed i α) (.down _) k
  refine (v.together_trans (H.M.lug.twist_equivariant k)).trans ?_
  exact Reframe.Equivariant.together _ X.2.map.special.equivariant (X.2.proj_fst ..)

lemma over_swivel (b : A.Body) (hv : H.Valid)
    {β : Type} [Finite β]
    {a' : ℕ} {p : Eon} {g : p.Valid S a'} {t : 1 ≤ p.l}
    (u : (g.reed i β).Map (h.reed i α))
    {Y : (overStreet E H g i t β).cells}
    (f : X.1.Arrow Y.1) (m : f.Tracks u) :
    Together (f.transplant.map.trans ((overStreet E H h i k α).win X).map)
      (((overStreet E H g i t β).win Y).map.trans
        (H.M.lug.swivel_equivariant u t k).map) := by
  let v := X.2.projToTwist_equivariant (h.reed i α) (.down _) k
  let w := Y.2.projToTwist_equivariant (g.reed i β) (.down _) t
  refine (f.special.equivariant.together_trans v).trans ?_
  refine Together.trans ?_ (w.together_trans (H.M.lug.swivel_equivariant u t k)).symm
  have eq := X.2.projToTwist_trans f k t (.down _) (.down _) u m
  rw [Cell.Over.unique b hv.polarized (X.2.trans f) Y.2] at eq
  exact Reframe.Equivariant.together _ _ eq

omit [ReelBase R] in
private lemma swivel_id {n} (Z : Lug S n) (r : Reed S) (k : n ≤ r.level) :
    Together (Z.swivel_equivariant (Reed.Map.refl r) k k).map (GD.refl _) := by
  rw [← (Z.twist r k).act.equivariant_id.gd_refl]
  apply Reframe.Equivariant.together
  apply (Z.twist_pullback k).hom_ext
  · rw [Category.id_comp,Z.swivel_twistMap]
  · rw [Category.id_comp,Z.swivel_map]
    rfl

lemma over_stay (b : A.Body) (hv : H.Valid)
    {Y : (overStreet E H h i k α).cells}
    (f : X.1.Arrow Y.1) (m : f.layer = .refl _) :
    Together (f.transplant.map.trans ((overStreet E H h i k α).win X).map)
      ((overStreet E H h i k α).win Y).map :=
  (over_swivel b hv _ (X := X) (Y := Y) f (Cell.Arrow.Tracks.of_refl m)).trans
    ((swivel_id H.M.lug (h.reed i α) k).pre ((overStreet E H h i k α).win Y).map)
end Lamp
namespace Ordnance.Cell.Arrow
open AG Lamp
variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {r : Reed S} {X Y : A.Cell r.layer}

lemma stay_glint (a : X.Arrow Y) (m : a.layer = .refl _) :
    Together (a.transplant.map.trans X.glint) Y.glint := by
  have t := Tracks.of_refl m |>.glint
  erw [Reframe.Equivariant.gd_refl] at t
  exact t
end Ordnance.Cell.Arrow
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
