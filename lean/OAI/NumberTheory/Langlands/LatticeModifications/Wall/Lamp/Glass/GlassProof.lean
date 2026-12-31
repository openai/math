module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Glass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Fold
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.GlowAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Glint

/-!
# A palm gives an incline
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space Ordnance Mint Portico
variable {R : Roster} [ReelBase R] {S S' : Shape R} {A : Ordnance S} {B : Ordnance S'}
  {q r : Eon} {a a' : ℕ} {lo : q.Valid S' a} {hi : r.Valid S a'} {i : R.I}
  {M : Model (.plain S r.l) A.T} {N : Node R.k}

namespace Glass
variable {U : Space R.k} {src : U ⟶ M.space} {P : Arch M (.plain S' q.l) B.T src}
  {G : Glass hi i M N}
  {dot : ∀ {C : R.Alg}, Badge S' C → Badge S C → Prop} {m : ℤ}
  (p : lo.Palm hi i dot m (G.high P) (G.right P))

lemma reach [Subsingleton R.I] [GlowAPI R]
    {x y : A.D.Dye Unit} (hx : lo.Clear x) (hy : hi.Clear y)
    (e : y.Reads 1 m some x (R.keystone q.t)) :
    Reach (roof p) dot G.view.f id x y := by
  intro K _ _ _ _ z b b' d hd high low
  have high' : (G.high P).f.app z = (hi.light i y).pick b.inspector d := high
  have hb : b.low _ = (hi.ground i (G.high P)).app z := by
    rw [Eon.Valid.ground,comp_app,high',Scan.base]
    rfl
  obtain ⟨link,sector⟩ := p.linked (A := CommAlgCat.of R.k K) (Field.toIsField K) z
    (by rw [← p.over]; exact low) hb hd
  rw [high'] at link
  refine GlowAPI.transfer hx hy e link low ?_
  intro k
  rw [one_mul,Badge.sector_smul,Badge.sector_smul,sector]
  omega

lemma lift (doors : LiftDoors dot P) : LiftBadges (roof p) dot G.view.f := by
  intro K _ _ _ _ z b eb
  let f := pb.snd G.w (M.gate src)
  have left := congrArg (fun u => u.app z) (G.left P).obj
  obtain ⟨b',hd,e⟩ := doors (f.app z) b (eb.trans left.symm)
  exact ⟨b',hd,e.trans (congrArg (fun u => u.app z) p.over).symm⟩

lemma folds : Folds P G.map (roof p) := by
  refine ⟨_,G.belt P,pb.isPullback _ _,G.belt_square P,?_⟩
  have l : Together (lo.grounded i p.low) (G.right P) := ⟨p.over,p.arr⟩
  refine l.trans ?_
  have e := P.recipient.special.equivariant.together_trans (Layer.equivariant_spBase _)
  exact e.symm.pre ((G.belt P).trans P.spMap)

variable {σ τ : Type} {E : A.Edition τ} {d : Dial S' σ}
  {z : Street E (hi.reed i Unit) N}

def Undergoes (G : Glass hi i M N) (z : Street E (hi.reed i Unit) N) : Prop :=
  (∀ j, (z.win j).f ≫ G.view.f = (z.val j).M.special.map ≫ (hi.reed i Unit).openDry) ∧
  ∃ (j : z.cells) (m : (z.val j).M.Map M),
    m.layer.e = 1 ∧ (z.val j).M.act.Equivariant M.act m.map ∧
    Together ((z.win j).map.trans G.map) m.special.gdMap ∧
    ∀ k (a : (z.val j).Arrow (z.val k)), a.layer = .refl _ →
      Together (a.transplant.map.trans (z.win j).map) (z.win k).map

lemma digs [Finite σ] [Subsingleton R.I] [GlowAPI R]
    [ScanAPI R] [PlateauAPI R] [BlinkLaw R] [VNearAPI R.k]
    [SmithAPI R] [Counter.TunnelAPI R.toGround]
    (body : A.Body) (body' : (mate A B).Body)
    {g : Chord (mate A B) σ A τ} (raw : ¬ g.pin)
    (hold : P.Holds A.N B.N) (valid : M.Valid)
    (pin : E.Pinches d g.width P) (hear : P.Hears id dot g.call)
    (doors : LiftDoors dot P)
    (ok : ∀ j, E.ok (z.val j)) (u : G.Undergoes z) :
    Digs (B := mate A B) z P (roof p) dot G.view.f id d g
      (fun x y => y.Reads 1 m some x (R.keystone q.t)) := by
  obtain ⟨glint,_,m,unit,eqv,sq,stay⟩ := u
  refine incline body body' raw pin hear ok glint ?_ (lift p doors) (fun _ _ => reach p)
  have f : Folds (B := mate A B) P G.map (roof p) := folds p
  exact f.feet hold valid m unit eqv sq stay
end Glass
end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
