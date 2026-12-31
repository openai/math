module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Wing
public import OAI.NumberTheory.Langlands.AG.Grass.API
import OAI.NumberTheory.Langlands.LatticeModifications.ChainProper
import OAI.AlgebraicGeometry.Langlands.Morphisms
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.PerfectMorph
import OAI.NumberTheory.Langlands.AG.ProperMono
import OAI.NumberTheory.Langlands.AG.OpenImm.PerfectionOpenSlice
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Over the away open, the path partner is determined isomorphically,
and so is the R-wing.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof

open Langlands
open Langlands.AG Space chain Corr.Recipe Op

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] (x y : Step n E)

local notation "baseChain" => chain p k [x, y]
local notation "f₁" => pair.fst p k [x, y] [y, x]
local notation "j₁" => showWing p k x y true

variable [Grass.API]

section

variable {p k} {X Y : Space k} [PerfectLocal p X] [Zariski X]
  [PerfectLocal p Y] [Zariski Y] {f : X ⟶ Y} {L : QC X} {r : ℕ}

private lemma Presents.proper (h : Presents p r f L) :
    Representable f ∧ UniversallyClosed f := by
  obtain ⟨V, hV, g, rfl, pe, _⟩ := h
  have : IsPerfect p X := PerfectLocal.isPerfect p
  have : IsPerfect p Y := PerfectLocal.isPerfect p
  have r := Grass.representable_π V 1
  have : Zariski (Grass V 1) := r.relZariski.dom
  have : V.IsFinite := fun _ a => (hV.isBundle a).finite
  refine ⟨?_, pe.universallyClosed.comp (Grass.proper_π this _).universallyClosed⟩
  have : PerfectLocal p (Y.perfection p) :=
    PerfectLocal.of_iso p (asIso (perfection.proj ..)).symm
  have := perfectLocal_perfection p r
  have : IsIso (perfection.homLift p g) := by
    apply PerfectEquiv.isIso (p := p)
    refine PerfectEquiv.of_comp_right ?_ (.proj p _)
    simpa using pe
  have v := CompStable.comp (P := Representable)
    (CompStable.comp (BaseStable.of_iso _ (perfection.homLift p g)) (r.perfection p))
    (BaseStable.of_iso _ (perfection.proj ..))
  rwa [Category.assoc, Hom.perfection_proj, perfection.homLift_proj_assoc] at v

end

private lemma wing_source (hy : y.rank = 1) :
    Representable (j₁ ≫ f₁) ∧ UniversallyClosed (j₁ ≫ f₁) := by
  obtain ⟨ro, uo⟩ := (outer_presents p k x y true hy).proper
  obtain ⟨ri, ui⟩ := (inner_presents p k x y true hy).proper
  have eq : (j₁ ≫ f₁) ≫ left p k [x] [y] = inner .. ≫ outer .. := route ..
  have sq := (chain.isPullback p k [x] [y]).flip
  exact ⟨.of_comp (eq.symm ▸ ri.comp ro) ((src_representable ..).base sq),
    .of_comp (eq.symm ▸ ui.comp uo) ((src_separated ..).base sq)⟩

def away : Subsp baseChain :=
  onSet _ (Set.range (ptMap (inc p k x y false)))ᶜ

omit [Grass.API] in
lemma away_open : OpenImm (away p k x y).ι :=
  openImm_onSet center_closed.universallyClosed.isClosedMap.isClosed_range.isOpen_compl

/-- Both maps are isos after restricting to the away open:
wing → pairs → source. -/
lemma away_iso (hy : y.rank = 1) :
    IsIso (pb.snd f₁ (away p k x y).ι) ∧ IsIso (pb.snd j₁ (pb.fst f₁ (away p k x y).ι)) := by
  let X := (away p k x y).space
  have : PerfectLocal p X := (away_open ..).perfectLocal p
  let g : X ⟶ _ := (away p k x y).ι
  let b := pb.fst f₁ g
  have s := pb.isPullback f₁ g
  have t := pb.isPullback j₁ b
  have unique (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
      (u : X (CommAlgCat.of k K)) :
      ∃ r, (f₁).app r = g.app u ∧ r ∈ Set.range (j₁).app ∧ ∀ a, (f₁).app a = g.app u → a = r := by
    refine outside hy false K _ ?_
    rintro ⟨w, eq⟩
    exact u.2 ⊥ ⟨point w ⊥, by erw [ptMap_point, eq]; rfl⟩
  have hw : IsIso (pb.snd j₁ b) := by
    refine PerfectLocal.isIso_of_bijective p (wing_closed.representable.base t)
      (wing_closed.universallyClosed.base t) ?_
    intro K _ _ _ _
    have := t.mono_snd_of_mono
    refine ⟨(Space.mono_iff_injective _).mp this _, fun a => ?_⟩
    obtain ⟨_, _, ⟨w, rfl⟩, h⟩ := unique K ((pb.snd ..).app a)
    obtain ⟨u, _, e⟩ := t.exists_app w a (h _ (s.w_app a)).symm
    exact ⟨u, e⟩
  refine ⟨?_, hw⟩
  have m := t.paste_vert s
  obtain ⟨r, c⟩ := wing_source p k x y hy
  have : IsIso (pb.snd j₁ b ≫ pb.snd f₁ g) := by
    refine PerfectLocal.isIso_of_bijective p (r.base m) (c.base m) ?_
    intro K _ _ _ _
    constructor
    · intro u v e
      apply m.app_ext _ e
      apply (Space.mono_iff_injective j₁).mp inferInstance
      obtain ⟨_, _, _, h⟩ := unique K ((pb.snd j₁ b ≫ pb.snd f₁ g).app v)
      exact (h _ ((m.w_app u).trans (congrArg _ e))).trans (h _ (m.w_app v)).symm
    · intro u
      obtain ⟨_, e, ⟨w, rfl⟩, _⟩ := unique K u
      obtain ⟨v, _, q⟩ := m.exists_app w u e
      exact ⟨v, q⟩
  exact IsIso.of_isIso_comp_left (pb.snd j₁ b) (pb.snd f₁ g)

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
