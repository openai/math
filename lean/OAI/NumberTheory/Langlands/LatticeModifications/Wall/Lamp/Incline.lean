module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Digs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico.Through

/-!
# Incline permits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space Ordnance Lab WT Mint Portico Filter
variable {R : Roster} {S S' : Shape R} {A : Ordnance S} {B : Ordnance S'}
  {L O : Layer S} {O' : Layer S'}
  {M : Model O A.T} {U : Space R.k} {src : U ⟶ M.space}
  {σ τ : Type} [Finite σ] {E : A.Edition τ} {d : Dial S' σ}
  {N N' : Node R.k}

lemma incline_tunnel [VNearAPI R.k] (b : A.Body) (b' : B.Body)
    {P : Arch M (.plain S' O'.level) B.T src} {g} (pin : E.Pinches d g P)
    {X : A.Cell L} {Y : B.Cell O'} (ok : E.ok X)
    {V : Space R.k} {v : V ⟶ X.M.space} {s : Shift X.M v M src}
    {Q : Portico X.M Y.M v} (ref : Q.Reflects P s) :
    (⟨g,Q.fee⟩ : ((B.chamber d).q Y).Map (E.q X)).Tunnel Q.roof where
  zar := Q.gate_surj
  nonneg := pin.nonneg
  rational := Q.fee_rational
  eff h := (Q.fee_eff_supp (b.day X).good.toRegular (b'.day Y).good h).1
  scalar := ⟨1,one_pos, Q.fee_scalar.trans (one_smul _ _).symm⟩
  supp := Q.gate_supp (b.day X).good.toRegular (b'.day Y).good
  cl := Q.cl_fee
  hor := ref.price pin ok

variable [ReelBase R]
  {a b : ℕ} {q r : Eon} {h : q.Valid S' a} {h' : r.Valid S b}
  {i : R.I} {α β : Type} [Finite α] [Finite β]
  {z : Street E (h'.reed i β) N} {j : z.cells} {Y : B.Cell (h.layer i α)}
  {P : Arch M (.plain S' q.l) B.T src} {c : N.Roof (h.node i α)}
  {e : N.space ⟶ (h'.reed i β).Y}
  {st : A.D.Stone → B.D.Stone} {dot : ∀ {C : R.Alg}, Badge S' C → Badge S C → Prop}

set_option backward.isDefEq.respectTransparency.types false in
omit [Finite β] in
lemma Reach.flashes
    {x : B.D.Dye α} {y : A.D.Dye β} (k : Reach c dot e st x y)
    (glint : (z.win j).f ≫ e =
      (z.val j).M.special.map ≫ (h'.reed i β).openDry)
    {V : Space R.k} {v : V ⟶ (z.val j).M.space} {Q : Portico (z.val j).M Y.M v}
    (f : (z.val j).M.port v ⟶ c.U)
    (hi : f ≫ c.src = Q.roof.src ≫ (z.win j).f)
    (lo : f ≫ c.leg.f = Q.top ≫ (h.reed i α).openDry) :
    Q.Flashes st dot (h'.light i y) (h.light i x) := by
  intro t b b' d hdot pick base
  have p : c.leg.f.app (f.app t) = (h.reed i α).dry (Q.top.app t) := by
    rw [← comp_app,lo]
    rfl
  rw [← p]
  apply k _ _ _ _ hdot
  · rw [← comp_app f,hi,comp_app,← comp_app _ e]
    erw [glint]
    exact pick
  · rw [p,Reed.dry_over]
    exact base.symm

lemma incline [ScanAPI R] [PlateauAPI R] [BlinkLaw R] [VNearAPI R.k]
    [Counter.TunnelAPI R.toGround]
    (body : A.Body) (body' : B.Body)
    {g : Chord B σ A τ} (raw : ¬ g.pin)
    (pin : E.Pinches d g.width P) (hear : P.Hears st dot g.call)
    (ok : ∀ j, E.ok (z.val j))
    (glint : ∀ j, (z.win j).f ≫ e =
      (z.val j).M.special.map ≫ (h'.reed i β).openDry)
    (feet : ∀ Y, ∀ᶠ j in z.soon, Foot z P c j Y)
    {rel : B.D.Dye α → A.D.Dye β → Prop}
    (lift : LiftBadges c dot e)
    (reach : ∀ ⦃x y⦄, h.Clear x → h'.Clear y → rel x y → Reach c dot e st x y) :
    Digs z P c dot e st d g rel := by
  refine ⟨glint,lift,reach,⟨?_,?_⟩⟩
  · intro Y
    exact (feet Y).mono fun j ⟨_,_,Q,h⟩ => ⟨_,_,_,Q,h,rfl⟩
  rintro Y j _ ⟨_,_,Q,⟨⟨_,ref⟩,f,u,hi,lo⟩,rfl⟩
  have t := incline_tunnel body body' pin (ok j) ref
  refine ⟨rfl,Counter.TunnelAPI.good t (body.day _).sees,fun _ hw => pin.lit hw,
    ⟨_,t,f,u,hi.transform,lo.transform⟩, ?_, fun h => (raw h).elim⟩
  intro x y hx hy hr _ _ hl hh hc d
  exact view_fee body body' (h'.reed_valid ..) (h.reed_valid ..) (ref.hears hear)
    ((reach hx.clear hy.clear hr).flashes (glint j) f hi.obj lo.obj)
    hh hl hc d
end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
