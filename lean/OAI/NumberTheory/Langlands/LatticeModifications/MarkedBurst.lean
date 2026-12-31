module

public import OAI.NumberTheory.Langlands.LatticeModifications.AmountStd
public import OAI.NumberTheory.Langlands.LatticeModifications.AmountDown
public import OAI.NumberTheory.Langlands.LatticeModifications.AmountTurn
public import OAI.NumberTheory.Langlands.LatticeModifications.Sibling
import OAI.NumberTheory.Langlands.LatticeModifications.AmountRise
import OAI.NumberTheory.Langlands.LatticeModifications.Footpath

/-! # Calibrate all amounts at the empty word -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {a t u : ℕ} {l : ℕ∞}

private lemma reroute (x : pt k ⟶ marked p k σ w) :
    ∃ (u v : List (Step n E)) (y : pt k ⟶ marked p k σ (u++v)),
      (∀ s ∈ u++v, s.rank = 1) ∧ finish y = finish x ∧
        finish (y ≫ marked.rotate ..) = latSpace.stdHom .. := by
  let L := latSpace.stdHom p k n E
  let f := latSpace.F p k n 1 σ
  obtain ⟨u,i,i₀,i₁,hi⟩ := Footpath.hom (finish x ≫ f) L
  obtain ⟨v,j,j₀,j₁,hj⟩ := Footpath.hom L (finish x)
  let z := chain.append i j (i₁.trans j₀.symm)
  have ez : z ≫ chain.tgt .. = finish x := j₁
  have hz {A} (b : pt k A) : IsMarked σ (z.app b) := by
    refine ⟨congrArg (·.app b) (show z ≫ chain.src .. = (z ≫ chain.tgt ..) ≫ f by
      rw [ez]; exact i₀), ?_⟩
    rw [show (z.app b).tgt = (finish x).app b from congrArg (·.app b) ez]
    exact (marked.isMarked (x.app b)).finite
  let y := (markedSub ..).lift z hz
  refine ⟨u,v,y,fun _ hs => (List.mem_append.mp hs).elim (hi _) (hj _),ez,?_⟩
  change (z ≫ chain.left ..) ≫ chain.tgt .. = _
  rw [show z ≫ chain.left .. = i from chain.append_left ..]
  exact i₁

omit [Finite E] in
private lemma similar {v : List (Step n E)}
    {x : pt k ⟶ marked p k σ w} {y : pt k ⟶ marked p k σ v}
    (e : finish y = finish x) (hx : marked.MapsBounded x a) :
    marked.MapsBounded y a := by
  intro A b
  change Within a ((finish y).app b) _
  rw [e]; exact hx _


variable [ChowBM k] [Biv (Space k)] [Orientation k] {b : ℕ}
  [JetOrientation p k n E] [ChainOrientation p k n E]
  [MarkerOrientation p k n E]
variable [JetOrientationLaws p k n E] [ChainOrientationLaws p k n E]
  [MarkerOrientationLaws p k n E]
variable [MarkerProper p k n E] [DropHomotopy p k n E] 
  [JetAcyclic p k n E] [Dome p k n E] [ChernAPI k] [chain.BrickMass p k n E]
  [SingleTop p k n E] [GradeLaw (Space k)]

variable [IsAlgClosed k] [PointMarkerAPI p k n E] [MarkerAPI p k n E]
  [OpDetectAPI k] [FlatBasic k] [ChowModelAPI k] [AffineEtaleAPI k]
variable [PostmarkAPI p k n E] [Pristine p k n E] [PristinePD p k n E]
  [Swivel p k n E] [ProperCancel (Space k)] [JetHomotopy p k n E] [LoftLaw p k n E]
  [PairProper p k n E] [RiseLaw p k n E] [Refinery p k n E]

lemma amount_index [J.Valid p k n σ] (hp : Rotary.Pace p k n E) (r : MarkRange w a t b)
    {x : pt k ⟶ marked p k σ w} (hx : marked.MapsBounded x a) :
    amount t b x = (J.levelIndex p k n σ t : ℚ) • (1 : A (pt k)) := by
  obtain ⟨u,v,y,d,e,j⟩ := reroute x
  let z := y ≫ marked.rotate ..
  let y₀ := marked.std p k n σ
  have hy := similar e hx
  have h₀ : marked.MapsBounded y₀ a := fun _ _ => Within.refl ..
  have g : finish z = finish y₀ := j
  have hz := similar g h₀
  let Y := u++v
  let Z := v.map (Step.map σ) ++ u
  let cut (s : List (Step n E)) := MarkRange.threshold s a
  let T := t + cut w + cut Y + cut Z + cut []
  let m := MarkRange.level a T + b + 2*v.length + 1
  let q := m + v.length + v.length
  have base s (h : cut s ≤ T) : MarkRange s a T m :=
    MarkRange.level_iff.mpr ⟨h,Nat.cast_le.mpr (by dsimp [m]; omega)⟩
  have hi s h : MarkRange s a T q := (base s h).increase (Nat.cast_le.mpr (by dsimp [q]; omega))
  have ry := hi Y (by unfold T; omega)
  have rx := hi w (by unfold T; omega)
  have rz := base Z (by unfold T; omega)
  have r₀ := base [] (by unfold T; omega)
  have room : Rotary.Ratchet p k v q m := by
    constructor
    · unfold uAtlas.Room q; simp
    · unfold JetReaches
      norm_cast
      unfold m; omega
    · unfold m; omega
  have le : (b : ℕ∞) ≤ q := Nat.cast_le.mpr (by unfold q m; omega)
  rw [← amount_rise r hx le]
  apply amount_down (r.increase le) rx (by unfold T; omega) hx
  rw [amount_replace rx hx ry hy e.symm]
  apply amount_turn hp ry hy rz hz rfl room d
  rw [amount_replace rz hz r₀ h₀ g]
  exact amount_std r₀

theorem markerIntegralAPI [∀ σ, J.Valid p k n (E := E) σ] (hp : Rotary.Pace p k n E) :
    MarkerIntegralAPI p k n E where
  clutch := DropHomotopy.drop
  point r _ hx := amount_mass r hx (amount_index hp r hx)

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
