module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Recast
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.StraightSquare
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Glint

/-!
# Comparison upon replacement of trait
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space Ordnance Lab Mint WT
variable {R : Roster} {S : Shape R}
variable (A B : Ordnance S)

private lemma recast_view [ScanAPI R] [PlateauAPI R] [BlinkLaw R]
    (a : A.Body)
    {r : Reed S} (v : r.Valid)
    (X : ({ B with D := A.D } : Ordnance S).Cell r.layer) (Y : A.Cell r.layer)
    (f : X.M.Recast Y.M)
    (p : Scan A.D r)
    {y : A.Call} (hy : y.Available) (d) :
    Y.view p y (f.fee d) = X.view p ⟨y.F,y.t,y.p,y.d⟩ d := by
  let x : ({ B with D := A.D } : Ordnance S).Call := ⟨y.F,y.t,y.p,y.d⟩
  obtain ⟨b⟩ := a.blink v hy Y p
  let e : X.Blink p x :=
    { x := f.iso.hom.app b.x
      y := f.special.map.app b.y
      t := (f.param _).trans b.param
      data := by
        rw [← comp_app f.iso.hom, f.over]
        exact b.data
      red := by
        rw [← comp_app f.special.map, f.sp, comp_app,
          ← f.iso.hom.naturality]
        exact congrArg _ b.red
      pick := by
        rw [← comp_app, f.special.over]
        exact b.pick }
  have hx : x.Available := hy
  rw [b.view hy, e.view hx, LinearMap.smul_apply, LinearMap.smul_apply]
  exact congrArg ((-Real.log ‖y.t‖) • ·)
    (f.eval (y.F.valEnv hy.scale) b.x (b.touch hy).hx (e.touch hx).hx d)

lemma retag_fee [ReelBase R] [Subsingleton R.I] [HomeAPI R]
    (a : A.Body) (b : ({ B with D := A.D } : Ordnance S).Body)
    {σ : Type} [Finite σ] (d : Dial S σ)
    {w q} (h : Eon.Valid q S w) (i : R.I) (α : Type) [Finite α]
    (X : ({ B with D := A.D } : Ordnance S).Cell (h.layer i α))
    (Y : A.Cell (h.layer i α)) (f : X.M.Recast Y.M) :
    let P := homePost { B with D := A.D } d h i α
    let Q := homePost A d h i α
    ∃ m : (P.q X).Map (Q.q Y), m.base = LinearMap.id ∧ m.fee = f.fee ∧
      m.Good ∧ m.Lit ∧
      (P.win X).Square (Q.win Y) (Node.Map.refl _).roof m ∧
      P.Hears Q X Y (fun x y => x = ⟨y.F,y.t,y.p,y.d⟩) Eq m := by
  intro P Q
  let t : (P.q X).Refine (Q.q Y) := f.transplant
  have n : t.Nice := ⟨f.ok,fun _ => (f.special.pull_hrz (b.pos X) _).symm⟩
  refine ⟨t.toMap,rfl,rfl,n.good (a.day Y).sees,t.lit,?_,?_⟩
  · refine straight_square ?_ f.ok ?_ ?_
    · rw [Edition.rx_id]; exact fun h => h
    · rw [Edition.rx_id]; exact n.hor
    let e := f.special.equivariant
    have k : Together (e.map.trans X.M.special.gdMap) Y.M.special.gdMap :=
      (e.together_trans X.M.special.equivariant).trans
        ((e.trans X.M.special.equivariant).together Y.M.special.equivariant f.special.over)
    exact k.post (h.reed i α).openDry_equivariant.map
  · rintro x _ _ _ rfl _ _ _ hy rfl d
    let := HomeAPI.scan (R := R)
    let := HomeAPI.plateau (R := R)
    let := HomeAPI.blink (R := R)
    exact recast_view A B a (h.reed_valid ..) X Y f (h.light i x) hy d

lemma retag [ReelBase R] [Subsingleton R.I] [HomeAPI R]
    (a : A.Body) (b : ({ B with D := A.D } : Ordnance S).Body)
    {σ : Type} [Finite σ] (d : Dial S σ)
    {w q} (h : Eon.Valid q S w) (i : R.I) (α : Type) [Finite α]
    (X : ({ B with D := A.D } : Ordnance S).Cell (h.layer i α))
    (Y : A.Cell (h.layer i α)) (f : X.M.Recast Y.M) :
    let P := homePost { B with D := A.D } d h i α
    let Q := homePost A d h i α
    ∃ m : (P.q X).Map (Q.q Y), m.base = LinearMap.id ∧ m.Good ∧ m.Lit ∧
      (P.win X).Square (Q.win Y) (Node.Map.refl _).roof m ∧
      P.Hears Q X Y (fun x y => x = ⟨y.F,y.t,y.p,y.d⟩) Eq m := by
  obtain ⟨m,e,_,r⟩ := retag_fee A B a b d h i α X Y f
  exact ⟨m,e,r⟩

end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
