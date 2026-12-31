module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Around
import OAI.NumberTheory.Langlands.LatticeModifications.Synch

/-!
# A solid ore contains the chosen patch

One-lane gives the required micro equality; the badge amounts
supply the patch's widths. Other badges are left unconstrained.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

open Filter Worth Supply
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
  {t : Terrain l y} {s : Spire l}

def Seam (s : Spire l) (d : ℝ) : Prop :=
  ∀ i, (s.q.tag i).α - p.val ∈ Tags.integralDepth p _ d

lemma seam (s : Spire l) : ∃ d > 0, Seam s d := by
  have g : ∀ᶠ d in 𝓝[>] 0, Seam s d := by
    unfold Seam
    rw [eventually_all]
    intro i
    obtain ⟨d,hd,hi⟩ := (s.q.tag i).deep
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hd)] with d' hd'
    exact Tags.integralDepth_antitone hd' hi
  exact ((eventually_mem_nhdsWithin.and g)).exists

variable {u : S.clock.Color} {r : PIT.Station I} {x : r.F → ℝ}

theorem around (fit : (lot t s u x).Fit) (stays : s.Stays t.venue)
    {d δ : ℝ} (hs : Seam s d) (hδ : 0 ≤ δ) {A : Badges} (slots : A.slots = s.slots)
    (solid : Solid r A x)
    {z : I → Badge → ℕ} (lane : ∀ i a b, a.lane = b.lane → z i a = z i b) :
    (lot t s u x).Around d δ (Terrain.land (fun _ => t) t z) A := by
  obtain ⟨B,hB,hx,k,hk⟩ := solid
  have tx : t.venue.tag s.x = s.q.tag :=
    congrArg FieldSetup.Scope.Quake.tag stays.x
  have pair := tx.trans (congrArg FieldSetup.Scope.Quake.tag stays.y).symm
  refine ⟨slots, fun _ h => stays_shape stays h, fun _ => pair, pair, ?_, B,hB, ?_, ?_, ?_⟩
  · change ∀ i, (t.venue.tag s.x i).α - _ ∈ _
    rw [tx]; exact hs
  · intro b hb a ha i
    exact congrArg zoomMicro (lane i b a ((hk b hb).trans (hk a ha).symm))
  · intro b _
    change dist (t.sched.color _) (t.sched.color _) ≤ _
    simpa using hδ
  · intro a (ha : a ∈ r.F)
    refine (mul_le_of_le_one_left (fit.nonneg a ha) (by linarith)).trans ?_
    rw [lot_width ha]
    refine (hx ⟨a,ha⟩).trans (le_of_eq ?_)
    change (B.width a : ℝ) = ∑ b ∈ B, if b.col = a then (b.q : ℝ) else 0
    simp [Badges.width, Badge.width, apply_ite]

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
