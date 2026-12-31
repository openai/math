module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Ping.Sonar
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Lantern.Mast
import OAI.NumberTheory.Langlands.EtaleLift
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlumb
import OAI.NumberTheory.Langlands.TwoStageGlue

/-! # Continuity in lamp charts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Lantern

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

def Hosts (l : Lantern H) (x : Y.space F.ring) (f : l.lift F) : Prop :=
  l.Here f ∧ l.face.point f = x

lemma Hosts.red {x : Y.space F.ring} {f : l.lift F} (h : l.Hosts x f) :
    Y.space.map F.red x = Y.spIncl.app l.root.pt := by
  rw [← h.2]
  exact l.mast_red _ h.1

lemma hosts (l : Lantern H) (x : Y.space F.ring)
    (h : Y.space.map F.red x = Y.spIncl.app l.root.pt) :
    ∃ f, l.Hosts x f := by
  obtain ⟨f,e,m⟩ := l.face.chart.etale.lift_chart F.ball_vClosed F.red F.local_red x l.site
    (l.here.trans h.symm)
  exact ⟨f,m,e⟩

private lemma fling_trace {I : Type} {U : UFrame I} (M : Imprint F U)
    (f : I → l.lift F) (h : ∀ i, l.Here (f i)) :
    (fling U f ≫ M.send) ≫ M.trace = l.site ≫ U.upStd _ := by
  rw [Category.assoc,M.square]
  apply ConcreteCategory.hom_ext
  intro a
  exact congrArg U.cls (funext fun i => ConcreteCategory.congr_hom (h i) a)

variable [ChartedAPI R.k] [UltraCharted R.k]

lemma lift_echo (l : Lantern H) (hm : PerfectQP (R.meadow σ))
    (hy : Y.Valid) (ht : t ≠ 0) (u : l.face.A) {q : ℝ} (pos : 0 < q) :
    ∀ᶠ δ in atTop, ∀ a b : Ping Y r F, Ping.Duet t δ a b →
      ∀ f g, l.Hosts a.x f → l.Hosts b.x g →
        ‖(f u - g u : unitBall F.K)‖ < q := by
  by_contra! bad
  choose δ d a b k f g h j n using frequently_atTop.mp bad
  let U : UFrame ℝ := ⟨Ultrafilter.of atTop⟩
  have t : Tendsto δ U.f atTop :=
    (tendsto_atTop_mono d tendsto_id).mono_left (Ultrafilter.of_le _)
  obtain ⟨M⟩ := imprint_exists F U
  have e := Ping.echo (a := a) (b := b) M t
    ((fling_rep U l.face.x f).congr (.of_forall fun i => (h i).2))
    ((fling_rep U l.face.x g).congr (.of_forall fun i => (j i).2))
    hm hy ht (.of_forall k)
  rw [← Space.map_comp,← Space.map_comp] at e
  have := M.vc.isLocal
  have : IsLocalHom M.trace.hom.toRingHom := ⟨M.loc.map_nonunit⟩
  have m : fling U f ≫ M.send = fling U g ≫ M.send :=
    l.face.chart.etale.etale_injective_local M.trace e
      ((fling_trace M f (fun i => (h i).1)).trans (fling_trace M g (fun i => (j i).1)).symm)
  have z : M.send (U.cls fun i => f i u - g i u) = 0 := by
    change M.send (fling U f u - fling U g u) = _
    rw [map_sub]
    exact sub_eq_zero.mpr (ConcreteCategory.congr_hom m u)
  obtain ⟨i,v⟩ := ((M.kills _).mp z q pos).exists
  exact v.not_ge (n i)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Lantern
