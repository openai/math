module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.SprayTip.TipCup

/-! # A voice in the sweep -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
     {U : UFrame ℕ} {T : TwoStage F U}
    {i : Fin d} {p : Face H} {y : ℕ → Rider W ct ℓ p}

open scoped Ultra Pallet
attribute [local instance] perfAO

open MulOpposite Filter

/-- Background via a projection axis. -/
structure Alto (B : Set (Face H)) (i : Fin d) where
  K : CFF.FunctionField R.k
  L : Finset K.Places
  ne : L.Nonempty
  b : BG Y.special K L
  front : point b.gen.pt ⊥ ∈ (H.step i).set
  edge : point b.gen.pt ⊥ ∉ (H.step (i.val + 1)).set
  moving : Moving b
  a : Axis H i.isLt.le
  bank : a.toFace ∈ B
  g : a.A ⟶ K.Reg L
  renders : a.point g = Y.spIncl.app b.main.pt

/-- Realization on a sequence, rotated as specified. -/
def Hummed (ct : Y.Activation r C) (W : World C σ X) [MulAction R.JAll X]
    (ℓ : D.Stone)
    {I : Type} {U : UFrame I} (T : TwoStage F U) (site : I → X)
    (j : I → R.JAll) (z : RootPt Y.special T.AO) : Prop :=
  ∃ (f : I → C.Framed) (w : I → F.Vec σ), Clad T f z.badge ∧
    (∀ n, W.has (f n) (w n) ((j n)⁻¹ • site n)) ∧
    T.Wash (Y.spIncl.app z.pt) (fun n => ct.pt (op (j n) • ℓ) (f n) (w n))


variable [MulAction R.JAll X]

namespace Workshop
variable [NeZero O.level] [ChartDimAPI R.k] [UltraCharted R.k]
    [Raster R] [AccessAPI R] [ThirdAccessAPI R] [S.OrbitLaw]
    (v : Atrium H) (axles : Axled B)
    (w : Workshop W ct P Z B N ℓ m u)
include v axles w

lemma alto (T : TwoStage F U) (hu : U.f ≤ atTop)
    {t k} (ht : N.Level i.val t) (kick : Kick u m i t k y) :
    ∃ (c : Alto B i) (p : c.K.Reg c.L ⟶ T.AO),
      Function.Injective p ∧ ∃ j,
        (∀ᶠ n in U.f, op (j n) • ℓ ∈ c.b.event r) ∧
        ∃ z, Hummed ct W ℓ T (fun n => (y n).site) j z ∧
          ∃ a h, z.act a h = c.b.main.map p := by
  obtain ⟨t⟩ := w.tip T y (.of_forall kick.low)
  have e := t.edge v.cuts ht (.of_forall kick.sees) (kick.next.mono_left hu)
  obtain ⟨c,s,h,z,pt,raw,m,room⟩ := t.cup v hu kick.gust e
  have wz : T.Wash (Y.spIncl.app z.pt) (fun n => ct.pt ℓ (y n).frame (y n).vec) := by
    rw [pt]
    exact t.wash.congr (.of_forall fun n => (y n).eq)
  obtain ⟨j,d,clad,lim,event⟩ := clad_rotate T v.toValid v.layer_sp ct _ _ _ z raw.symm wz

  let A := {a : Axis H i.isLt.le // a.toFace ∈ B}
  have rep : PQPRep Y.spIncl :=
    (PQPProper.of_closedImm v.sp v.charted v.closed).rep
  obtain ⟨q,inj⟩ := live_tour v.layer v.sp s (H.sub i) v.high v.selected h T.o_vClosed
    m (pt ▸ e.2) room event rep (fun a : A => ofPoint a.val.x) (by
      intro z g
      obtain ⟨a,h,u⟩ := axles _ i.isLt.le z g
      refine ⟨⟨a,h⟩,a.chart,?_⟩
      rw [range_ptMap_ofPoint]; exact u)
  refine ⟨⟨q.K,q.T,q.ne,q.b,q.within,q.edge,q.moving,q.i.val,q.i.property,q.y,q.renders⟩,
    q.K.regLoc q.good ≫ q.p,inj.comp ?_,j,lim ((q.b.event_clopen r).2.mem_nhds q.event),z,
    ⟨_,_,clad,fun n => w.world.has_smul (y n).has _,?_⟩,q.actor,q.fits,q.matches_bg⟩
  · intro x y he
    have := congrArg Subtype.val he
    exact Subtype.ext this
  refine wz.congr (.of_forall fun n => ?_)
  dsimp only
  rw [ct.pt_smul,MulOpposite.op_inv,inv_smul_smul]

end Workshop
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
