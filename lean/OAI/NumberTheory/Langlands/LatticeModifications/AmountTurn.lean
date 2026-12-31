module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crust
public import OAI.NumberTheory.Langlands.LatticeModifications.TurnBrick
public import OAI.NumberTheory.Langlands.LatticeModifications.Finery

/-! # Rotate amounts -/

public section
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
variable [Swivel p k n E]

variable {u v : List (Step n E)} {b m : ℕ}
    {x : pt k ⟶ marked p k σ (u++v)}
    {y : pt k ⟶ marked p k σ (v.map (Step.map σ) ++ u)}

lemma amount_turn (hp : Rotary.Pace p k n E)
    (r : MarkRange (u++v) a t l) (hx : marked.MapsBounded x a)
    (s : MarkRange (v.map (Step.map σ) ++ u) b t m) (hy : marked.MapsBounded y b)
    (e : x ≫ marked.rotate .. = y)
    (room : Rotary.Ratchet p k v l m)
    (d : ∀ s ∈ u++v, s.rank = 1)
    (c : ℚ) (g : amount t m y = c • (1 : A (pt k))) :
    amount t l x = c • (1 : A (pt k)) := by
  have sq := turnOver_cart room.room r hx e s hy
  have dv (z) (hz : z ∈ v) := d z (List.mem_append_right u hz)
  have ds : ∀ z ∈ v.map (Step.map σ) ++ u, z.rank = 1 := by
    simp only [List.mem_append,List.mem_map]
    rintro _ (⟨z,h,rfl⟩|h)
    · exact dv z h
    exact d _ (List.mem_append_left _ h)
  rw [amount_iff s hy ds c] at g
  apply (amount_iff r hx d c).mpr
  apply_fun A.pull (uAtlas.rotate p k σ u v room.room) at g
  have turn : (portion t m y).base sq =
      ((p : ℚ)^wordDim v) • portion t l x :=
    Swivel.turn r hx s hy e room.room (.id _) _
  rw [map_smul, room.rotate_brick u σ hp dv, smul_comm c, crust,A.pull_apply,
    Op.post_base _ (homecoming s hy) (.id _) _ sq (Category.comp_id _) sq, turn] at g
  have nz : (p : ℚ)^wordDim v ≠ 0 := by
    have := (Fact.out : p.Prime).pos; positivity
  refine smul_right_injective _ nz ((map_smul (Op.postₗ _ (Category.comp_id _)) _ _).symm.trans g)

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
