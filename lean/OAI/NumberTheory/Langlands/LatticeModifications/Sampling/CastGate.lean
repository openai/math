module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cast.Radiate
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.TestDesk
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Blend.BlendActor
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlumb

/-! # Gates between measured values and lamp seats -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
open Shape MulOpposite Filter _root_.Topology
open scoped Ultra

variable {l : Lantern H} {t : unitBall F.K}

omit [NeZero O.level] in
lemma World.Compatible.rebase (s : W.Compatible ct P) (v : W.Valid)
    (ℓ : D.Stone) {f w x} (h : W.has f w x)
    {a : S.Actor ⊤ R.home} (ha : a.Fits 0) :
    ∃ g z, W.has g z x ∧ ct.root ℓ g z = (ct.root ℓ f w).act a ha := by
  have k : Blend (pure ()) F.red.hom.toRingHom (fun _ => RingHom.id F.ring) := {
    surj := fun x => ⟨_,F.red.hom.commutes x⟩
    split := ⟨fun _ _ e => congrFun e (), fun y => ⟨y (),rfl⟩⟩
    family := fun h => .of_forall fun _ => F.local_red.map_nonunit _ h
    germ := fun h => congrArg _ (eventually_pure.mp h)
  }
  obtain ⟨b,bf,rfl⟩ := Blend.actor (π := fun _ => 𝟙 F.ring) k ct.q a (by rwa [ct.hq])
  obtain ⟨z,u⟩ := v.reframe h (f.act ((C.clutch ct.scene).changeActor bf))
    (funext fun _ => Tags.Framed.string_act ..)
  obtain ⟨_,e⟩ := World.transport bf rfl (s ℓ h u bf rfl)
  exact ⟨_,z,u,e.symm⟩


namespace Cast

variable {c : Foil l F} {b q : ℝ} (a : Cast c W ct b)
    {z : World.Dial S F σ} {p' : World.Display C σ X}
    {v : Vec d F.K} {n : Node d F.K}

lemma gate {g : R.JAll} (e : op g • ℓ ∈ l.root.event r)
    (hn : c.deck.Has n) {x} (hx : W.near b (g • a.seat n) x) :
    ∃ f z, W.has f z x ∧ ct.root ℓ f z = g • l.root ∧
      ∃ h : l.lift F, l.face.point h = ct.pt ℓ f z ∧ Lead n.y (l.notes h) := by
  have hx' : W.near b (a.seat n) (g⁻¹ • x) := by simpa using a.valid.smul hx g⁻¹
  obtain ⟨p,h,k,v⟩ := a.path hn le_rfl hx'
  have has := a.valid.has_smul (h.has (a.good hn)) g
  rw [k,smul_inv_smul] at has
  have read := (v n hn).2 _ e
  refine ⟨_,_,has,by rw [ct.root_smul,read.root],?_⟩
  obtain ⟨_,f,q,m,_⟩ := read
  exact ⟨f,by rw [ct.pt_smul,q.2],m⟩

lemma safe {g : R.JAll} (e : op g • ℓ ∈ l.root.event r) (hn : c.deck.Has n) :
    W.Safe ct s₀ ℓ (g • a.seat n) b := by
  refine ⟨g • l.root,H.sub _ l.endPt,fun x hx => ?_⟩
  obtain ⟨_,_,h,q,-⟩ := a.gate e hn hx
  exact ⟨_,_,h,q⟩

variable (w : Workshop W ct P Z B N ℓ m u)

include w

lemma read (hb : l.face ∈ B) {g : R.JAll} (e : op g • ℓ ∈ l.root.event r) (hn : c.deck.Has n)
    {x} (hx : W.near b (g • a.seat n) x) :
    profile B ct W ℓ u m (heights n.y) ≤ u x := by
  obtain ⟨_,_,h,_,f,q,v⟩ := a.gate e hn hx
  let z : Glimpse B ct W ℓ := ⟨_,_,_,h,_,l.face,hb,f,q,rfl⟩
  exact (glass ..).F_le w.bounded (x := z) m (fun i =>
    ((v.norm i).symm.trans (exp_heights v.ne i).symm).le)

lemma catch_light (bright : ∀ x, l.face.point x ∈ Z → c.mask.Light c.bright x)
    (hb : l.face ∈ B)
    {d' : Vec d ℝ} (hd : d' ∈ c.deck.Ω) (lev : N.Level d d')
    {y : Glimpse B ct W ℓ} (low : u y.site < m) (tight : (glass ..).Tight d' y)
    (g : R.JAll) {b' : S.Actor ⊤ R.home} (bf : b'.Fits 0)
    (eq : g • l.root = (ct.root ℓ y.framed y.v).act b' bf) {t} (ht : b ≤ t) :
    ∃ n, c.deck.At d' n ∧ W.near t (g • a.seat n) y.site := by
  obtain ⟨f,v,h,root⟩ := w.compat.rebase w.world ℓ y.has bf
  let x := g⁻¹ • f
  have rx : ct.root (op g • ℓ) x v = l.root := by
    apply (MulAction.injective g)
    dsimp only [x]
    rw [← ct.root_smul,smul_inv_smul,eq]
    exact root

  obtain ⟨p,hp⟩ := l.hosts (ct.pt (op g • ℓ) x v) (by rw [ct.red,rx])
  have has := w.world.has_smul h g⁻¹
  have T (i) : ‖l.notes p i‖ = Real.exp (-d' i) :=
    w.tight_any lev tight low hb g hp.2 has i
  have nz i := norm_pos_iff.mp ((Real.exp_pos _).trans_eq (T i).symm)
  have H : heights (l.notes p) = d' :=
    funext fun i => by rw [heights,T,Real.log_exp,neg_neg]
  have hv : InShell c.deck.Ω (l.notes p) := ⟨nz,H.symm ▸ hd⟩
  have read : c.Reads ct (op g • ℓ) c.bright (l.notes p) x v :=
    ⟨(ct.badge ..).symm.trans (congrArg RootPt.badge rx),p,hp,.refl nz,bright p
      (hp.2.symm ▸ w.tube g has (by simpa))⟩
  obtain ⟨n,r,e⟩ := a.reach has read hv ht
  exact ⟨n,H ▸ r,by simpa using a.valid.smul e g⟩

end Cast
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
