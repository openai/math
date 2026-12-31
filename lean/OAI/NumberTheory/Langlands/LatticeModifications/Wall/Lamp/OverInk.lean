module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.OverAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.StraightProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.OverGeometry

/-!
# Permits over the drape. Covers the lug ink fold (use m, Together.refl).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Ordnance Lab Mint WT

variable {R : Roster} [ReelBase R] {S : Shape R} {A : Ordnance S}
  {σ : Type} {E : A.Edition σ} {H : A.Heat}

variable [ScanAPI R] [PlateauAPI R] [BlinkLaw R]

lemma rise_walkway {τ} [Finite τ] {d : Dial S τ}
    (b : A.Body) (v : d.Valid) (send : E.Sends H)
    {g} (into : (A.chamber d).Into E g)
    {a q} (h : Eon.Valid q S a) (i : R.I) (k : 1 ≤ q.l)
    (mi : H.min ≤ q.l) (α : Type) [Finite α] :
    Walkway (homeStreet A d h i α) (overStreet E H h i k α)
      g Eq (H.M.lug.view h i k α) (.refl _) :=
  build_walkway _ _ _ _ _ _ b (chamber_valid b v) (fun _ => trivial)
    (over_ok send mi) into (by rintro _ _ _ _ rfl; intro; intros; rfl)
    (fun _ y f t => (f.stay_glint t.eq_refl).trans (over_view y).symm)

lemma over_ink [Subsingleton R.I] [GlowAPI R] [Finite σ]
    (body : A.Body) (v : E.Valid) (hv : H.Valid) (s : E.Sends H)
    {a b q r} {h : Eon.Valid q S a} {g : Eon.Valid r S b}
    {i : R.I} {α β : Type} [Finite α] [Finite β]
    {k : 1 ≤ q.l} {l : 1 ≤ r.l}
    (mi : H.min ≤ q.l) (mi' : H.min ≤ r.l)
    {j : R.JAll} {c : β → Option α} {u}
    (e : h.Echoes g i j c u)
    (m : (H.M.lug.node g i l β).Map (H.M.lug.node h i k α))
    (hm : Together m.map (H.M.lug.swivel_equivariant u l k).map) :
    Walkway (overStreet E H h i k α) (overStreet E H g i l β) LinearMap.id
      (fun x y => y.Reads j (R.pitch (j i)) c x (R.keystone q.t)) m u :=
  build_walkway _ _ _ _ _ _ body v (over_ok s mi) (over_ok s mi')
    (.refl _) (fun _ _ => GlowAPI.echo e)
    (fun x y f t => (over_swivel body hv u (X := x) (Y := y) f t).trans
      (hm.symm.pre _))

end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
