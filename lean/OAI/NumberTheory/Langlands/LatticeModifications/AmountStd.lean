module

public import OAI.NumberTheory.Langlands.LatticeModifications.Empty
public import OAI.NumberTheory.Langlands.LatticeModifications.PointMarkerAPI.PointLift
public import OAI.NumberTheory.Langlands.LatticeModifications.Crust
public import OAI.NumberTheory.Langlands.AG.SheetsCard
import OAI.NumberTheory.Langlands.LatticeModifications.J.Factor
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedReel
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPole
import OAI.NumberTheory.Langlands.LatticeModifications.EmptyDetect
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Amount for the stationary empty path -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)} {a t l : ℕ}
  [JetOrientation p k n E] [ChainOrientation p k n E]
  [MarkerOrientation p k n E]
variable [JetOrientationLaws p k n E] [ChainOrientationLaws p k n E]
  [MarkerOrientationLaws p k n E]
variable [MarkerProper p k n E] [DropHomotopy p k n E] [Finite E]
  [JetAcyclic p k n E] [Dome p k n E] [ChernAPI k] [chain.BrickMass p k n E]
  [SingleTop p k n E] [GradeLaw (Space k)]

variable [IsAlgClosed k] [PointMarkerAPI p k n E] [MarkerAPI p k n E]
  [J.Valid p k n σ] [OpDetectAPI k] [FlatBasic k] [ChowModelAPI k] [AffineEtaleAPI k]
variable [PostmarkAPI p k n E] [Pristine p k n E] [PristinePD p k n E]

lemma amount_std (r : MarkRange ([] : List (Step n E)) a t l) :
    amount t l (marked.std p k n σ) = (J.levelIndex p k n σ t : ℚ) • (1 : A (pt k)) := by
  let z := Postmark.std p k n σ a
  let x := z.mark
  have ex : x = marked.std .. := Postmark.mark_std
  have hx : marked.MapsBounded x a := bounded.ι_mapsBounded.comp _
  let s := (pb_map (f := x) (g := bounded.ι ..) t l z.peg rfl).flip
  let f := project t l x
  have hf : FiniteMap f :=
    ((PostmarkAPI.closed_peg _).finiteMap.base s).comp (MarkerAPI.piece_branch r).finiteMap
  have ef : Etale f :=
    ((PostmarkAPI.open_peg _).etale.base s).comp (Pristine.etale r)
  rw [← ex,amount_iff r hx (by simp),crust,portion, PristinePD.prescribed r z,
      chain.brick_nil, map_one]
  change sheets f = _
  let y := taut ⊤ ⊤ x ≫ pb.fst ..
  let u := y ≫ lower _ _ _ _ (le_top : (t : ℕ∞) ≤ _) (le_top : (l : ℕ∞) ≤ _) ≫ atlas ..
  have h : Function.Injective (A.pull u) := by
    intro α β
    have eq := uAtlas.pull_empty (p := p) (k := k) (n := n) (σ := σ)
      (Nat.cast_pos.mp (r.pos.trans_le r.le))
    obtain ⟨_,rfl⟩ := eq α
    obtain ⟨_,rfl⟩ := eq β
    rw [← A.pull_comp, ← A.pull_comp, show u ≫ toPt _ = 𝟙 _ from rfl, A.pull_id, A.pull_id]
    exact congrArg _
  apply h
  rw [map_smul,map_one]
  refine sheets_pull hf ef u _ ?_ (J.levelIndex_ne p k n σ t)
  let d := y.app (A := baseAlg k) default
  have e : (result ..).app d = x.app default :=
    ((taut ⊤ ⊤ x).app _).property
  refine reel_card d r hx (J.unit ..) (fun _ h => h) (fun i => ?_)
  rw [← Subgroup.inv_mem_iff, ← PostmarkAPI.seal_std (a := a), Postmark.Seal, ← ex]
  constructor
  · rintro ⟨q,hq,-⟩
    have eq : (result ..).app (shed t l (reel d i)) = x.app default := by
      rw [hq]; exact q.property
    change (marked.translate ..).app ((result ..).app d) = _ at eq
    rw [e, ← Space.comp_app] at eq
    exact Space.hom_ext fun A _ => ((x.naturality (fromBase A) _).trans (by
      rw [← eq]; exact (Hom.naturality ..).symm))
  · intro g
    refine ⟨⟨(_,default),?_⟩,rfl,rfl⟩
    change (marked.translate ..).app ((result ..).app d) = _
    rw [e, ← Space.comp_app, ← g]

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
