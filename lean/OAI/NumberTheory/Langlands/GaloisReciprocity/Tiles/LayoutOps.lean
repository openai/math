module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LayoutGeometry
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Layout readiness and links
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse Real

lemma zone_finite (g : ℝ) : Set.Finite {p | zone g p} := by
  apply Set.Finite.subset
    ((Set.finite_Iic ⌈exp (g+2)⌉₊).preimage Subtype.val_injective.injOn)
  intro p (h : zone g p)
  have : (p.val:ℝ) ≤ exp (g+2) := by
    rw [← exp_log (show 0 < (p.val:ℝ) by exact_mod_cast p.property.pos), exp_le_exp]
    linarith [(abs_le.mp h).2]
  exact_mod_cast this.trans (Nat.le_ceil _)

/-- Zone of primes near a target gap. -/
def zoneSet (g : ℝ) : Finset Nat.Primes := (zone_finite g).toFinset

@[simp] lemma mem_zoneSet (g : ℝ) (p : Nat.Primes) :
    p ∈ zoneSet g ↔ zone g p := Set.Finite.mem_toFinset _

variable [Scope] [Clock] {L : ∀ [Tick], Mill} {s : ∀ [Tick], Side}
variable {b c u v : ∀ [Tick], Band}

lemma cap_le_groups : rate^20 ≤ glim (fun [Tick] => (Fintype.card Groups : ℝ)) := by
  simp only [Fintype.card_fin,groupCount]
  rw [← glim_cap]
  pulse
  exact Nat.le_ceil _

lemma moderate_groups : Moderate rate (glim (fun [Tick] => (Fintype.card Groups : ℝ))) := by
  have M : Moderate rate (rate^20+1) := (moderate_self.pow _).add moderate_one
  refine M.of_le ?_ ?_
  · pulse; positivity
  · simp only [Fintype.card_fin,groupCount]
    rw [← glim_cap]
    pulse
    exact (Nat.ceil_lt_add_one (pow_nonneg (one_pos.trans_le cap_ge).le _)).le

lemma moderate_row : Moderate rate (glim (fun [Tick] => (Fintype.card Row : ℝ))) := by
  simp only [Row,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,glim_mul]
  exact moderate_groups.mul (limited_std 2).moderate

lemma Bench.widthCell (hb : Bench L s b) (i : ∀ [Tick], Row) :
    Moderate rate (glim (b.cell i).w⁻¹) := by
  simp only [Band.cell,inv_div]
  simp only [div_eq_mul_inv,glim_mul]
  exact moderate_row.mul hb.width

lemma Journey.ready (hb : Journey L s b)
    {A : ∀ [Tick], Alphabet} {σ : ∀ [Tick], Type}
    [∀ [Tick], Fintype σ] [∀ [Tick], Nonempty σ]
    {x : ∀ [Tick] (c : Band), σ → (L.slot s c).Flag A}
    (h : ∀ (i : ∀ [Tick], Row) (j : ∀ [Tick], σ), Cheap (x (b.cell i) j)) :
    Recipe.Ready (b.layout L s σ x) where
  good := by
    pulse [hb.good] with g
    exact ⟨g.disjoint,fun _ => rfl⟩
  many := cap_le_groups
  size := moderate_groups
  bench := hb.row
  cheap i := h i.1 i.2

lemma Bench.within (hb : Bench L s b) (i : ∀ [Tick], Row) :
    Often ((b.cell i).Within b) := by pulse [hb.good] with g; exact g.within _

lemma Linked.flip (h : Linked L s b c) : Linked L s.flip c b where
  left := h.right
  right := by simp only [Side.flip_flip]; exact h.left
  threshold := by simp only [Band.gap_flip]; exact h.threshold
  good := by simp only [Band.gap_flip]; exact h.good

private lemma Linked.smaller (h : Linked L s b c) (hb : Often b.Good)
    (hu : Often u.Good) (hv : Often v.Good)
    (a : Often (u.Within b)) (d : Often (v.Within c)) :
    Negligible fuel (glim (u.other s / v.m)) := by
  refine ((limited_std (exp 1)).moderate.mul_negligible h.left).mono ?_
  apply leO_of_abs_le
  pulse [hb,hu,hv,a,d] with gb gu gv h g
  rw [abs_of_pos (div_pos (gu.other_pos _) gv.mp), ← g.eq_mass,mul_div_assoc']
  exact (div_le_div_of_nonneg_right (h.other gu gb _) gv.mp.le).trans (le_abs_self _)

lemma Linked.fast (h : Linked L s b c)
    (hb : Often b.Good) (hc : Often c.Good)
    (hu : Often u.Good) (hv : Often v.Good)
    (a : Often (u.Within b)) (d : Often (v.Within c)) :
    Fast L s s.flip u v (zoneSet (Band.gap s b c)) where
  opp := by pulse; rfl
  left := h.smaller hb hu hv a d
  right := h.flip.smaller hc hv hu d a
  threshold := by
    pulse [h.threshold,hb,hc,hu,hv,a,d] with h gb gc gu gv a d
    linarith [(abs_le.mp (a.gap d gu gv gb gc s)).1]
  covers := by
    pulse [h.good,hb,hc,hu,hv,a,d] with h gb gc gu gv a d
    refine ⟨fun p hp => h p ((mem_zoneSet ..).mp hp), ?_⟩
    rintro p ⟨hp,hq⟩
    rw [mem_zoneSet, zone, abs_le]
    obtain ⟨l,r⟩ := abs_le.mp (a.gap d gu gv gb gc s)
    constructor <;> linarith

lemma Linked.fastRow (h : Linked L s b c)
    (hb : Journey L s b) (hc : Often c.Good)
    (hv : Bench L s.flip v) (d : Often (v.Within c))
    (i : ∀ [Tick], Row) :
    Fast L s s.flip (b.cell i) v (zoneSet (Band.gap s b c)) :=
  h.fast hb.good hc (hb.row i).good hv.good (hb.within i) d

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
