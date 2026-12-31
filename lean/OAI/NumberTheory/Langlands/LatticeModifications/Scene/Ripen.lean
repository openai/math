module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Harvest
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ripens

public import OAI.NumberTheory.Langlands.Simulcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Mature
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Rebate

/-! # A mature sample earns a rebate -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open _root_.CategoryTheory DG Lab _root_.Filter
open Venue (mix)
open Catalog (family)
open Till

variable {σ I : Type} {L : Lab σ} {d : Direction L}

variable {A : Scene L} {U : UFrame I} {B : I → Scene L} {m n : Seal.Mode}
    {F : (A.sec m).C ⟶ (mix U (fun i => (B i).sec n)).C}
    {P : ∀ i, (B i).Passbook d}
    {Tdim : ℕ}

set_option backward.isDefEq.lazyProjDelta false

theorem reward_of_samples [BookLaw] [Price.InitialAPI]
    (l : League U (fun i => (P i).till) Tdim)
    {s : ∀ i, A.seed.Dap (B i).seed} (t : Graph.Dap.Total U.f s)
    (bare : (family U (fun i => (B i).sec n)).Samples s
      (A.gen m) (fun i => (B i).gen n) F)
    (paid : ∀ x, Mature U (fun i => (P i).till)
      (fun i => ((s i).fill (P i).seed).obj x)) :
    A.Reward m U B n P F := by
  let C := hall U (fun i => (P i).till)
  have b : C.bup.RepBulk (fun i => (s i).fill (P i).seed) :=
    fun x => l.bulk (paid x)
  let x := b.load.post C.bup.q.h
  refine ⟨x,?_,fun v => l.mature_ward (x := b.load.obj v) (paid v)⟩
  have p : C.bup.Issues (fun i => (s i).fill (P i).seed) x :=
    ⟨_, b.iso, ⟨.refl _⟩⟩
  intro V v h k H K a g e
  apply ((bare.via t v g).row t v e).unique v
  exact (a.issues p).change (Catalog.lenient v) (t.fill_post _ _)

theorem Harvest.rebate [BookLaw] [Price.InitialAPI] [SealLaw]
    {R : Type} {w : R → ∀ i, (B i).seed.Obj → Prop}
    (h : A.Harvest m U B n F w) (a : A.Ready)
    (l : League U (fun i => (P i).till) Tdim)
    (p : Ripens U w P) :
    A.Rebate m U B n P F := by
  obtain ⟨G,f,s,dense,t,bare,b⟩ := h
  have samp : (family U (fun i => (B i).sec n)).Samples s
      ((A.gen m).pre f) (fun i => (B i).gen n) F := bare
  refine ⟨G,f,dense,reward_of_samples l t (samp.comp (a.crop m f).1) ?_⟩
  intro x
  obtain ⟨r,h⟩ := b x
  obtain ⟨K,δ,d,vest⟩ := p r
  refine ⟨K,δ,d,?_⟩
  filter_upwards [vest,h,t.ok x] with i v hi ok
  exact (v _ (hi ok)).iso ((s i).iso (P i).seed x ok).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
