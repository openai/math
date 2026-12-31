module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.FlareAPI.Flare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteZephyr
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Lantern
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Flashbulb
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Spotter
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar

/-! # Igniting the flare -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

variable (c : S.Center) (T : Trait S) (n : ℕ+) {l : ℕ} (h : S.Fits 1 l)

private lemma card : Nat.card c.a.Cells = c.a.dim := by
  rw [Nat.card_eq_fintype_card,c.a.card_cells]

private lemma optic :
    Nonempty (Optic (c.harrier T n h.right_pos).chord (c.mark h)) := by
  refine Optic.exists_of (S.atlas_affine _) ((c.a.sextant_bundle ..).pull _) _ _ ?_
  intro A x
  refine Iff.trans ?_ (c.raw_spot h x).symm
  rw [show _ ↔ _ from (c.seed h.right_pos).mem_C _]
  exact ⟨fun h => congrFun h,fun h => funext h⟩

variable [ChartedAPI R.k] [CourtyardAPI R.k] [CartierAPI] [StampAPI]


private lemma light (sz : R.p^(n : ℕ) + 1 ≤ l) (cl : T.Clips n)
    (g : (c.harrier T n h.right_pos).Good T n)
    (u : (c.harrier T n h.right_pos).Cargo T n) :
    Nonempty (c.Pharos h u.hinge c.a.Cells) ∧ Pilot u.hinge := by
  have : Nonempty c.a.Cells := (Nat.card_pos_iff.mp ((card c).symm ▸ c.pos)).1
  obtain ⟨s⟩ := Kite.Cargo.BeamKit.signal u g u.cover_e
    (c.harrier_blink h.right_pos sz cl (Kite.air_affine ..))
  obtain ⟨o⟩ := optic c T n h
  obtain ⟨a,b,d⟩ := u.polarized.toValid.sp_light
  exact ⟨⟨a,b,d,_,s,o,card c⟩,
    u.adornS.port.1,u.adornS.port.2,u.adornQ.port.1,u.adornQ.port.2,u.anchored⟩


variable (R)

lemma ignite [IdealTestAPI R.k R.p] [KiteAPI R] [IntegralLang R.p R.n R.E]
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [ChartChow R.k] [Good (pt R.k)] [Kite.Dawn R] :
    FlareAPI R := by
  constructor
  intro S c l₀ T n cl
  let l : ℕ := max (max (R.p^(n : ℕ) + 1) l₀) (1 + S.buffer)
  have sz : R.p^(n : ℕ) + 1 ≤ l := le_max_of_le_left (le_max_left ..)
  have ht : l₀ ≤ l := le_max_of_le_left (le_max_right ..)
  have h : S.Fits 1 l := ⟨zero_lt_one, by
    unfold throttle
    exact_mod_cast show 1 + S.buffer ≤ l from le_max_right ..⟩
  have g := c.harrier_strong T n cl h.right_pos sz (fun _ _ => Kite.air_affine ..)
  obtain ⟨u⟩ := KiteAPI.cargo g
  obtain ⟨a,b⟩ := light c T n h sz cl g.toGood u
  have : NeZero l := ⟨(Nat.succ_pos _ |>.trans_le sz).ne'⟩
  have d : Nat.card c.a.Cells ≤ Nat.card (S.Full l) := by
    rw [card,Nat.card_eq_fintype_card,card_full,c.dim_split]
    omega
  have y := Kite.Dawn.rise g.toGood d u
  rw [card] at y
  exact ⟨lantern u sz,h,u.hinge,c.a.Cells,inferInstance,ht,⟨sz,u.ideal⟩,a,b,y⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
