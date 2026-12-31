module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.CladNear
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.HighAct
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.HumAct

/-! # Aligning a realization -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open UFrame Filter
open scoped Ultra

attribute [local instance] perfAO

open Scene MulOpposite _root_.Topology

lemma Hummed.align [TubeAPI] [UltraCharted R.k] (v : Charted Y.space)
    (hw : W.Valid) (hc : W.Compatible ct P)
    {C' : Scene S F} {T : TwoStage F U}
    {x j z} (hy : Hummed ct W ℓ T x j z)
    (g : I → C'.Tune F.osc) (hg : Clad T (fun i => (g i).toFramed) z.badge)
    {b : ℤ} (denom : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C'.TagsNear C δ ∧
      ∀ᶠ i in U.f, (g i).Denom δ b) :
    ∃ (f : I → C.Tune F.osc) (w : I → F.Vec σ),
      (∀ᶠ i in U.f, W.has (f i).toFramed (w i) ((j i)⁻¹ • x i)) ∧
      T.Wash (Y.spIncl.app z.pt)
        (fun i => ct.pt (op (j i) • ℓ) (f i).toFramed (w i)) ∧
      ∃ δ > 0, ∀ᶠ i in U.f, (f i).mer.Agrees (g i).mer δ := by
  obtain ⟨a,w,c,h,y⟩ := hy
  let t i := Tune.ofFramed (a i)
  obtain ⟨δ,u,pos⟩ := ((hg.align (y := t) c denom O.level).and self_mem_nhdsWithin).exists

  have : Nonempty (C.Tune F.osc) := ⟨t u.exists.choose⟩
  obtain ⟨s,m,d⟩ := eventually_iff_exists_mem.mp u
  choose! f e using d
  choose! p k using fun i hi => high_reframe hw hc (e i hi).1 (h i) (op (j i) • ℓ)
  have l := eventually_mem_set.mpr m
  refine ⟨f,p,l.mono (fun i hi => (k i hi).1),?_,δ,pos,l.mono (fun i hi => (e i hi).2)⟩
  exact washes_fixed T v (P := P) y (l.mono fun i hi => (k i hi).2)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
