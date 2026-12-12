module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJLaws
public import OAI.NumberTheory.Transcendence.Geo.Cycle.Et
public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJH1Comparison
import OAI.NumberTheory.Transcendence.MumfordTate.H.AJEtProof
import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSol
import OAI.NumberTheory.Transcendence.MumfordTate.H.AJCycleLemmas
import OAI.NumberTheory.Transcendence.MumfordTate.H.AJBaseChange
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Abel–Jacobi from solubility

P1 §H-AJ. Combining the Chow-descent proof and étale AJ construction
with solubility (including the vanishing comparison), we conclude.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
open Cell

attribute [local implicit_reducible] model Arch Et geometricEt

variable {k : Type} [Field k] [NumberField k] {X : SchFT k} [Smooth X.π]
  {a : ℕ} {s : k →+* ℂ} {Z Z' : Closeds X.X}
  {x x' : nullCycles X a} {c : X.Cycles a}
  {z z' : Jacobian X a s}

open ContinuousH1 TopRep in
/-- Target comparison also with Mathlib continuous group cohomology. -/
public lemma h1_comparison (X : SchFT k) (a : ℕ) (s : k →+* ℂ) (p : Nat.Primes) :
    let B := Et X a s p
    Nonempty (continuousCohomology 1 (topRep B.ρΛ) ≃ₗ[ℤ_[p]] B.H1) ∧
      Nonempty (continuousCohomology 1 (topRep B.ρQ) ≃ₗ[ℚ_[p]] B.H1Q) :=
  ⟨⟨ContinuousH1.comparison _⟩, ⟨ContinuousH1.comparison _⟩⟩

/-- Corroborates: the supported class used here is exactly the one
characterized by local normalizations. -/
public lemma etSupported_eq [CycleEtKit] (p : Nat.Primes) (h : X.CodimGE a Z) :
    etSupported s p c Z = c.etClass (emb s) p Z :=
  CycleEtKit.compare c _ _ h

local instance [CycleEtKit] : EtTransportLaw where
  move := by
    intro _ _ _ _ _ _ c _ hc p _ _ _ h
    rw [etSupported_eq p hc.ge, etSupported_eq p hc.ge]
    exact CycleEtKit.transport c _ h _ hc.ge

local instance [Laws] : EtGoodLaw where
  good := Laws.good

variable (X a s)

private abbrev Sol (Z : Closeds X.X) :=
  (Arch X a s).Sol (Arch (X.complSub Z) a s) (restrictArch X a s Z)

private def Graph (x : nullCycles X a) (z : Jacobian X a s) : Prop :=
  ∃ c Z, Represents x c Z ∧ ∃ u, BettiLift s c Z u ∧ Sol X a s Z u z

private def tuple : nullCycles X a →ₗ[ℤ] (model X a s).H1 :=
  LinearMap.pi (etAJ X a s)

variable {X a s}

omit [Smooth X.π] [NumberField k] in
private lemma arch_cast {Y : SchFT k} (f : single Y ⟶ single X) (u) :
    pullB (Sp.pt s) ℂ (degree a) f ((Arch X a s).j u) =
      (Arch Y a s).j (pullB (Sp.pt s) ℤ (degree a) f u) :=
  (postS_pullS ..).symm

omit [Smooth X.π] in
private lemma sol_mono [Laws] {u} (h : Sol X a s Z u z) (e : Z ≤ Z') :
    Sol X a s Z' (pullB (Sp.pt s) ℤ (degree a) (mapOpen (𝟙 X) e) u) z :=
  h.pull (pullB (Sp.pt s) ℂ (degree a) (mapOpen (𝟙 X) e)) (fun _ => Laws.pullF _)
    (restrictArch X a s Z') (fun _ => by
      rw [restrictArch, restrictArch, pullB_comp, open_enlarge e])
    _ (arch_cast ..)

variable [ArtinKit] [CycleBettiKit]

private def arrow (s : k →+* ℂ) (hz : X.CodimGE a Z) :
    (model X a s).Map (model (X.complSub Z) a s) where
  m := (pullB (Sp.pt s) ℤ (degree a) (inclOpen X Z)).toAddMonoidHom
  d := restrictArch X a s Z
  e p := restrictEt X a s p Z
  d_inj := pullB_inj hz s ℂ
  d_j := arch_cast _
  e_toEt p x := (geomBETZ_pullB (landsQ s) p _ (inclOpen X Z) x).symm
  e_comm p g x := (etTransport_pull a p _ (inclOpen X Z) (.of g) x).symm

variable [Laws]

omit [ArtinKit] in
private lemma Graph.sub (h : Graph X a s x z) (h' : Graph X a s x' z') :
    Graph X a s (x-x') (z-z') := by
  obtain ⟨c,_,r,_,hu,tu⟩ := h
  obtain ⟨d,_,t,_,hv,tv⟩ := h'
  obtain ⟨R,hc,hd,e,f⟩ := r.supp.common t.supp
  have r' : Represents x c R := ⟨r.chow,hc⟩
  exact ⟨_,_,r'.sub ⟨t.chow,hd⟩,_,
    (hu.mono r.supp e hc).sub hc.ge (hv.mono t.supp f hd),
    (sol_mono tu e).sub (sol_mono tv f)⟩

variable [CycleEtKit]

private lemma lift_tuple (r : Represents x c Z) {u} (hu : BettiLift s c Z u) :
    (arrow s r.supp.ge).Lift u (tuple X a s x) :=
  fun p => ((et_law X a s p).eq r (hu.etLift p) _).mpr rfl

variable [IsProjective X.π]

private lemma solve (r : Represents x c Z) {u} (hu : BettiLift s c Z u) :
    (∃ z, Sol X a s Z u z) ∧ (∀ z, Sol X a s Z u z → (z = 0 ↔ tuple X a s x = 0)) :=
  (Laws.solver X a s).solve _ ⟨_,rfl⟩ _ _ _ (lift_tuple r hu)

private lemma Graph.zero (h : Graph X a s x z) :
    z = 0 ↔ tuple X a s x = 0 := by
  obtain ⟨_,_,r,_,hu,tu⟩ := h
  exact (solve r hu).2 _ tu

variable (X a s)

private lemma Graph.total (x : nullCycles X a) :
    ∃ z, Graph X a s x z := by
  obtain ⟨_,_,r⟩ := exists_represents X a x
  obtain ⟨_,hu⟩ := r.lift s
  obtain ⟨_,tu⟩ := (solve r hu).1
  exact ⟨_,_,_,r,_,hu,tu⟩

private lemma arch_law : ArchLaw X a s (archAJ X a s) := by
  apply Classical.epsilon_spec
  obtain ⟨f,hf⟩ := of_graph (Graph X a s) Graph.sub (Graph.total X a s)
    (fun _ h => h.zero.mpr (map_zero _))
  refine ⟨f, (fun hz => pullB_inj hz s ℂ), fun r _ hu z =>
    ⟨fun t => (hf _ _).mp ⟨_,_,r,_,hu,t⟩, ?_⟩⟩
  rintro rfl
  obtain ⟨_,t⟩ := (solve r hu).1
  rw [← (hf _ _).mp ⟨_,_,r,_,hu,t⟩]
  exact t

private lemma arch_ker : (archAJ X a s).ker = (tuple X a s).ker :=
  Submodule.ext fun x => by
    obtain ⟨_,_,r⟩ := exists_represents X a x
    obtain ⟨_,hu⟩ := r.lift s
    exact (solve r hu).2 _ (((arch_law X a s).eq r hu _).mpr rfl)

omit [IsProjective X.π] in
private lemma tuple_ker_le (t : k →+* ℂ) :
    (tuple X a s).ker ≤ (tuple X a t).ker := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  funext p
  exact etAJ_vanish s p t x (congrFun hx p)

private lemma claims :
    QuotientClaims (tuple X a s).ker ∧ AtEmbedding X a s (tuple X a s).ker := by
  obtain ⟨hq,he⟩ := (Laws.solver X a s).claims (tuple X a s) (fun x => by
    obtain ⟨_,_,r⟩ := exists_represents X a x
    obtain ⟨_,hu⟩ := r.lift s
    exact ⟨_,⟨_,rfl⟩, _,_,lift_tuple r hu⟩)
  refine ⟨hq, classClaims X a s, arch_law X a s, (fun p => et_law X a s p),
    fun p => (Laws.good X a s p).nice ?_, hq.arch _ (arch_ker X a s), he⟩
  let H := (single X).HB (Sp.pt s) ℤ (degree a)
  have : Module.Finite ℤ H := Cell.HBFinite.finite (single X) (Sp.pt s) (degree a) ℤ
  have : Module.Finite ℤ_[p] (TensorProduct ℤ ℤ_[p] H) :=
    Module.Finite.base_change ℤ ℤ_[p] H
  exact Module.Finite.equiv
    ((single X).isBaseChange_geomBETZ (landsQ s) p (degree a)).equiv

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

public theorem Statement.assemblyStep
    [ArtinKit] [CycleBettiKit] [CycleEtKit] [Laws] : Statement := by
  intro k _ _ X _ _ a _
  let s := (IsAlgClosed.lift (R := ℚ) (S := k) (M := ℂ)).toRingHom
  refine ⟨_,(claims X a s).1, fun t => ?_⟩
  rw [le_antisymm (tuple_ker_le X a s t) (tuple_ker_le X a t s)]
  exact (claims X a t).2

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
