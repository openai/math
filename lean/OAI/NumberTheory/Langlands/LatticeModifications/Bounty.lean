module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainMail
public import OAI.NumberTheory.Langlands.LatticeModifications.Fuel

/-! # Cash normalization of actual Actors -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Terrain
open Finset Supply

variable {I : Type}

/-- `B` below `A` means only that one badge in `A` outruns `B` at each slot. -/
def Behind (U : UFrame I) (z : I → Badge → ℕ) (B A : Badges) : Prop :=
  ∀ j ∈ B.slots, ∃ a ∈ A.atSlot j, ∀ b ∈ B.atSlot j,
    FasterChip U a.chip (fun i => zoomMicro (z i a)) b.chip (fun i => zoomMicro (z i b))

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}

def bounty (t : Terrain l y) (q : Fuel) (z : Badge → ℕ) (A : Badges) :=
  q.ribbon (A.withZoom z) * t.unit q.gears (A.withZoom z)

lemma bounty_pos (t : Terrain l y) (q : Fuel) (z : Badge → ℕ) (A : Badges) :
    0 < t.bounty q z A :=
  mul_pos (q.ribbon_pos _) (t.unit_pos ..)

def purseSlot (t : Terrain l y) (q : Fuel) (z : Badge → ℕ) (A : Badges) (j : ℕ) :=
  q.ribbon ((A.atSlot j).withZoom z) *
    q.gears.unit S.clock.totalDim (A.atSlot j) t.sched.ratio Badge.chip (lens z).micro

lemma bounty_eq (t : Terrain l y) (q : Fuel) (z : Badge → ℕ) (A : Badges) :
    t.bounty q z A = ∏ j ∈ A.slots, t.purseSlot q z A j := by
  simp only [bounty, unit_withZoom, purseSlot, prod_mul_distrib]
  unfold Badges.unit
  congr 1
  have h (j) : A.atSlot j = A.filter (fun x => x.slot = j) := by ext; simp
  simp_rw [Fuel.ribbon_withZoom, prod_inv_distrib, h]
  rw [prod_fiberwise_of_maps_to]
  exact fun _ hx => mem_image_of_mem _ hx

lemma purseSlot_eq (t : Terrain l y) (q : Fuel) (z : Badge → ℕ)
    {A : Badges} {j : ℕ} {b : Badge} (hb : b ∈ A.atSlot j)
    (fast : ∀ a ∈ A.atSlot j, a ≠ b →
      a.chip.speed (zoomMicro (z a)) < b.chip.speed (zoomMicro (z b))) :
    t.purseSlot q z A j =
      q.gears.boost S.clock.totalDim (t.sched.ratio b) b.chip (zoomMicro (z b)) :=
  (Fuel.twist_one ⟨S.clock.totalDim, q.gears⟩ t.sched _ z b hb fast)

end OAI.NumberTheory.Langlands.LatticeModifications.Terrain

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Real Filter Supply
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}

/-- A crude speed comparison, needing no growth kit or even
`BigMicro`. -/
lemma FasterChip.eventually_outpaces {x y : Chip} {m n : I → Micro}
    (h : FasterChip U x m y n) :
    ∀ᶠ i in U.f, y.speed (n i) < x.speed (m i) := by
  rcases h with ⟨rfl,h⟩ | h
  · exact Eventually.of_forall fun i => mul_lt_mul_of_pos_left
      (rpow_lt_rpow_of_exponent_lt (m i).lg_gt (neg_lt_neg h)) (by positivity)
  filter_upwards [Tendsto.eventually h (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
    with i hi
  have hh : (n i).lg + (n i).lg < (m i).lg := by
    linarith [(div_lt_iff₀ (m i).lg_pos).mp hi, le_self_pow₀ (n i).lg_gt.le (by decide : 2 ≠ 0)]
  calc
    _ ≤ (n i).M ^ 2 := by
      apply mul_le_of_le_one_right (by positivity)
      exact rpow_le_one_of_one_le_of_nonpos (n i).lg_gt.le (neg_nonpos.mpr y.expo_pos.le)
    _ < (m i).M := by simpa [exp_add, pow_two] using exp_lt_exp.mpr hh
    _ ≤ _ := by
      have : (m i).lg ^ x.expo ≤ (m i).M :=
        calc
          _ ≤ _ := rpow_le_rpow_of_exponent_le (m i).lg_gt.le x.expo_max
          _ ≤ _ := by
            rw [rpow_one]
            exact (log_le_sub_one_of_pos (m i).M_pos).trans (sub_le_self _ zero_le_one)
      rw [Chip.speed, Chip.amp, rpow_neg (m i).lg_pos.le, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity), pow_two]
      gcongr

namespace Terrain

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {z : I → Badge → ℕ} {A B E : Badges}

open Finset

lemma Behind.purseSlot {f : Face} (h : Behind U z B A)
    (w : CatWords A B E) (v : On U f E z)
    (T : I → Terrain l y) (q : Fuel) (j : ℕ) (hj : j ∈ E.slots) :
    ∀ᶠ i in U.f, (T i).purseSlot q (z i) A j = (T i).purseSlot q (z i) E j := by
  have mono : A.atSlot j ⊆ E.atSlot j := by
    intro b
    simp only [Badges.mem_atSlot]
    exact And.imp (fun h => w.left h) id
  obtain ⟨b,hb,hf⟩ := v.flight.fastest hj
  have ba : b ∈ A.atSlot j := by
    rw [Badges.mem_atSlot] at hb ⊢
    refine ⟨?_,hb.2⟩
    rw [← w.eq] at hb
    rcases mem_union.mp hb.1 with ba | bb
    · exact ba
    obtain ⟨a,ha,f⟩ := h j (mem_image.mpr ⟨b,bb,hb.2⟩)
    by_cases hab : a = b
    · exact hab ▸ (Badges.mem_atSlot.mp ha).1
    exact ((hf a (mono ha) hab).asymm (f b (Badges.mem_atSlot.mpr ⟨bb,hb.2⟩))).elim
  have : ∀ᶠ i in U.f, ∀ a ∈ E.atSlot j, a ≠ b →
      a.chip.speed (zoomMicro (z i a)) < b.chip.speed (zoomMicro (z i b)) := by
    rw [eventually_all_finset]
    intro a ha
    rw [eventually_imp_distrib_left]
    exact fun hn => (hf a ha hn).eventually_outpaces
  filter_upwards [this] with i fi
  exact ((T i).purseSlot_eq _ _ ba (fun a ha => fi a (mono ha))).trans
    ((T i).purseSlot_eq _ _ hb fi).symm

lemma Behind.bounty {f : Face} (h : Behind U z B A)
    (w : CatWords A B E) (v : On U f E z)
    (T : I → Terrain l y) (q : Fuel) :
    ∀ᶠ i in U.f, (T i).bounty q (z i) A = (T i).bounty q (z i) E := by
  have s : B.slots ⊆ A.slots := by
    intro j hj
    obtain ⟨a,ha,-⟩ := h j hj
    exact mem_image.mpr ⟨a,Badges.mem_atSlot.mp ha⟩
  have e : E.slots = A.slots := by
    rw [← w.eq, Badges.slots, image_union]
    exact union_eq_left.mpr s
  filter_upwards [(eventually_all_finset _).mpr (h.purseSlot w v T q)] with i hi
  rw [bounty_eq, bounty_eq, ← e]
  exact prod_congr rfl hi

lemma bounty_mul (t : Terrain l y) (q : Fuel) (z : Badge → ℕ)
    (w : CatWords A B E) (d : Disjoint A.slots B.slots) :
    t.bounty q z A * t.bounty q z B = t.bounty q z E := by
  have key {A B : Badges} (w : CatWords A B E) (d : Disjoint A.slots B.slots)
      (j : ℕ) (hj : j ∈ A.slots) :
      t.purseSlot q z A j = t.purseSlot q z E j := by
    have s : A.atSlot j = E.atSlot j := by
      ext b
      simp only [← w.eq, Badges.mem_atSlot, mem_union]
      refine ⟨And.imp Or.inl id,?_⟩
      rintro ⟨ba|bb,p⟩
      · exact ⟨ba,p⟩
      exact (disjoint_left.mp d hj (mem_image.mpr ⟨_,bb,p⟩)).elim
    rw [purseSlot,purseSlot,s]
  have e : E.slots = A.slots ∪ B.slots := w.eq ▸ image_union ..
  simp only [bounty_eq, e, prod_union d]
  exact congrArg₂ (· * ·) (prod_congr rfl (key w d)) (prod_congr rfl (key w.symm d.symm))

end Terrain
end OAI.NumberTheory.Langlands.LatticeModifications
