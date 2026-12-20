module
public import OAI.NumberTheory.RankCircuits.Marker.Move
public import OAI.NumberTheory.RankCircuits.Marker.Plumb

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open EC NSA Growth ScaleSeq
open Matrix

open MatTrop

/-- Exceptional tiles. -/
@[internal] def badRatio (good : IPred Tile) : ℝˢ :=
  (hcard (ISub (★(fun b => ¬good b) : IPred Tile)) : ℝˢ) / tileCount

theorem badRatio_nonneg (good : IPred Tile) : 0 ≤ badRatio good := by
  standardize; positivity

private theorem badRatio_pull (p : IPred Tile) (r : HPerm Tile) :
    badRatio (★(fun b => p (r b))) = badRatio p := by
  standardize; congr 2
  exact Nat.card_congr (r.subtypeEquiv (fun _ => Iff.rfl))

private theorem badRatio_and (p q : IPred Tile) :
    badRatio (★(fun b => p b ∧ q b)) ≤ badRatio p + badRatio q := by
  standardize; rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_cast
  rw [← Nat.card_sum]
  refine Nat.card_le_card_of_surjective
    (Sum.elim (fun x => ⟨x, fun h => x.prop h.1⟩) (fun y => ⟨y, fun h => y.prop h.2⟩)) ?_
  rintro ⟨b,h⟩
  by_cases hp : p b
  · exact ⟨.inr ⟨b, fun hq => h ⟨hp,hq⟩⟩, rfl⟩
  · exact ⟨.inl ⟨b,hp⟩, rfl⟩

theorem badRatio_bound (p : IPred Tile) {f : ℝˢ}
    (h : (1-f)*tileCount ≤ (hcard (ISub p) : ℝˢ)) : badRatio p ≤ f := by
  have pos := tileCount_pos
  standardize with h pos
  rw [div_le_iff₀ (by positivity)]
  rw [sub_mul,one_mul] at h
  rw [← add_le_add_iff_right (Nat.card (Subtype p) : ℝ), ← Nat.cast_add,
    ← Nat.card_sum]
  classical
  rw [Nat.card_congr (Equiv.sumComm ..), Nat.card_congr (Equiv.sumCompl _), Nat.card_fin]
  linarith

/-- Through all but an `expJ 10000`-tiny fraction of tiles. -/
def MostTiles (P : Tile → Prop) : Prop :=
  ∃ good : IPred Tile, badRatio good ≺ₐ[expJ 10000] 1 ∧ ∀ b, b ∈ good → P b

section
variable {P Q : Tile → Prop}

theorem MostTiles.mono (h : MostTiles P) (m : ∀ b, P b → Q b) : MostTiles Q :=
  let ⟨g,r,a⟩ := h
  ⟨g,r,fun b t => m b (a b t)⟩

theorem MostTiles.all (h : ∀ b, P b) : MostTiles P := by
  let p : IPred Tile := ★(fun _ => True)
  refine ⟨p, ?_, fun b _ => h b⟩
  have : badRatio p = 0 := by unfold p; standardize; simp
  trop

theorem MostTiles.pull (h : MostTiles P) (r : HPerm Tile) :
    MostTiles (fun b => P (r b)) := by
  obtain ⟨p,t,a⟩ := h
  refine ⟨★(fun b => p (r b)), by rw [badRatio_pull]; exact t, fun b hb => a _ ?_⟩
  standardize with hb; exact hb

theorem MostTiles.and (h : MostTiles P) (k : MostTiles Q) :
    MostTiles (fun b => P b ∧ Q b) := by
  obtain ⟨p,t,a⟩ := h
  obtain ⟨q,u,c⟩ := k
  let g : IPred Tile := ★(fun b => p b ∧ q b)
  have r : badRatio g ≤ badRatio p + badRatio q := badRatio_and ..
  refine ⟨g, by trop [badRatio_nonneg g], ?_⟩
  intro b hb
  have : b ∈ p ∧ b ∈ q := by unfold g at hb; standardize with hb; exact hb
  exact ⟨a b this.1, c b this.2⟩
end

/-- Physical change on tile b (action on signal and spectrum).
Observed at destination tile `moveTile s b`. -/
@[internal] def physical (s : Move) (b : Tile) : HGL Col ℝ :=
  plumb (moveTile s b) * hzg (moveMat s b) * (plumb b)⁻¹

@[simp] theorem physical_one (b : Tile) : physical 1 b = 1 := by
  have h : hzg (1 : HGL Col ℤ) = 1 := by standardize; simp
  simp [physical,h]

theorem physical_mul (s t : Move) (b : Tile) :
    physical (s*t) b = physical s (moveTile t b) * physical t b := by
  unfold physical
  rw [moveTile_mul,moveMat_mul,hzg_mul,HPerm.mul_apply]
  simp only [mul_assoc,inv_mul_cancel_left]

theorem physical_inv (s : Move) (b : Tile) :
    physical s⁻¹ b = (physical s ((moveTile s)⁻¹ b))⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← moveTile_inv, ← physical_mul, mul_inv_cancel, physical_one]

/-- Approximate realization by a move; external relation. -/
structure Realizes (s : Move) (g : HGL Col ℝ) : Prop where
  mild : Mild gS g
  tiles : ∀ b, Mild gS (physical s b)
  near : MostTiles fun b => HardNear gS (physical s b) g

namespace Realizes

theorem one : Realizes 1 1 where
  mild := mild_one (by trop)
  tiles b := by rw [physical_one]; exact mild_one (by trop)
  near := MostTiles.all fun b => by rw [physical_one]; exact HardNear.refl _

variable {s t : Move} {g k : HGL Col ℝ}

theorem mul (h : Realizes s g) (h' : Realizes t k) :
    Realizes (s*t) (g*k) where
  mild := h.mild.mul h'.mild
  tiles b := by rw [physical_mul]; exact (h.tiles _).mul (h'.tiles _)
  near := ((h.near.pull (moveTile t)).and h'.near).mono fun b hb => by
    rw [physical_mul]
    exact hb.1.mul hb.2 (h'.tiles b) h.mild

theorem inv (h : Realizes s g) : Realizes s⁻¹ g⁻¹ where
  mild := h.mild.inv
  tiles b := by rw [physical_inv]; exact (h.tiles _).inv
  near := (h.near.pull (moveTile s)⁻¹).mono fun b hb => by
    rw [physical_inv]; exact hb.inv (h.tiles _) h.mild

theorem mat_mod (h : Realizes s g) (b : Tile) :
    (Scale.of (expU 1024)).Mod (hfrob (hm (hzg (moveMat s b)))) := by
  have : hzg (moveMat s b) =
      (plumb (moveTile s b))⁻¹ * physical s b * plumb b := by simp [physical,mul_assoc]
  rw [this]
  trop [h.tiles b,plumb_inv_mod (moveTile s b),plumb_mod b]

end Realizes

theorem moveMat_cast (s : Move) (b : Tile) :
    hzg (moveMat s b) = blockGL (hzg (moveBend s b)) (hzm (moveDelta s b)) 1 := by
  apply hm_injective
  rw [hm_hzg]
  standardize
  rw [panels_val,Payload.mat_val]
  ext (i|i) (j|j) <;> simp
  · rfl
  · simp [Matrix.one_apply]

/-- Physical bend on marker block. -/
@[internal] def bent (s : Move) (b : Tile) : HGL Marker ℝ :=
  frame (moveTile s b) * hzg (moveBend s b) * (frame b)⁻¹

/-- Physical mix from bit columns into marker block. -/
@[internal] def bleed (s : Move) (b : Tile) : HMatrix Marker Bit ℝ :=
  hm (frame (moveTile s b)) * hzm (moveDelta s b) * hm bitPlumb⁻¹

theorem physical_blocks (s : Move) (b : Tile) :
    physical s b = blockGL (bent s b) (bleed s b) 1 := by
  rw [physical,moveMat_cast]
  unfold plumb bent bleed
  rw [blockGL_inv_zero,blockGL_mul,blockGL_mul,mul_one,mul_inv_cancel]
  congr 1
  standardize
  rw [Matrix.zero_mul,add_zero,Matrix.mul_zero,zero_add]

end OAI.NumberTheory.RankCircuits.Igneous
