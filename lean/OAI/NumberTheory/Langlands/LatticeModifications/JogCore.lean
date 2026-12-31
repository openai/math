module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainMail

/-!
# Physical invariants under camera recut

If two terrains give fully coincident sane songs at all tests on the same
palette for matched poses, then:

* the rectangles coincide,
* and the gauge unit of any sigil word is comparable.

We isolate `Echo` as a single physical premise about a microphone (choir);
it doesn't involve the arithmetic category, scheduler, gadgets or slots.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}

namespace Traj

def Echo {ι : Type} [Fintype ι] [DecidableEq ι] (x y : Traj p ι) : Prop :=
  x.Sane ∧ y.Sane ∧ x.Fully y 1

end Traj

/-- The physical premise. -/
def Choir.Echo {G : EN.Geo K} (Q : Choir R G p) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {A} {x y : Traj p ι}, x.Echo y →
    ∀ m (z : Compression.Msg ι Unit A), z.Valid → Q.sing m z x = Q.sing m z y

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {a b : ℕ → S.QuakeShape}
  {Z : Finset ℕ} {f : Face}

/-- Pose criterion for jogs. -/
def Terrain.Coincide (t : Terrain l a) (u : Terrain l b) (f : Face)
    (x : t.venue.Pose Z) (y : u.venue.Pose Z) : Prop :=
  ∀ c : Badge, c.col ∈ f → ∀ h m j r, (x.songs t.sched c h m j r).Echo (y.songs u.sched c h m j r)


section
variable [gg : GenericKit.{0}] {C : Ac.{0}}
  [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} (hD : D.choir.Echo)
include hD

namespace Vox

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
variable {m : Micro} (x : Chip) (s : ℝ)

lemma leaf_echo {j : m.Leaf} {X Y : h.Songs p m j} (e : ∀ r, (X r).Echo (Y r)) :
    D.leaf x X s = D.leaf x Y s := by
  have : D.vibe X = D.vibe Y := by
    apply Vibe.ext
    funext r
    simp only [vibe, Choir.vibe, hD (e r) m _ (h.msg_valid ..)]
  unfold leaf signal
  rw [this]

lemma chip_echo (t : TrimBits) {X Y : ∀ j, h.Songs p m j} (e : ∀ j r, (X j r).Echo (Y j r)) :
    D.chip x t X s = D.chip x t Y s :=
  D.weave.tuck_congr _ _ _ fun _ _ => leaf_echo hD x _ (e _)

end Vox

variable {t : Terrain l a} {u : Terrain l b}

lemma Terrain.Coincide.rect {x : t.venue.Pose Z} {y : u.venue.Pose Z}
    (h : t.Coincide u f x y)
    {A : Badges} (hZ : A.slots ⊆ Z) (ha : A.face ⊆ f)
    (z : Badge → ℕ) :
    D.rect t (A.withZoom z) x = D.rect u (A.withZoom z) y := by
  refine D.weave.tuck_congr _ _ _ fun i hi => ?_

  have hi' := (Badges.mem_withZoom.mp hi).1
  have hz : i.1.slot ∈ Z := hZ (Finset.mem_image_of_mem _ hi')
  rw [D.signalCut_eq _ _ _ _ _ _ hz, D.signalCut_eq _ _ _ _ _ _ hz]
  exact Vox.chip_echo hD _ _ _ (h _ (ha (Finset.mem_image_of_mem _ hi')) hz _)

end


namespace Gears

lemma unit_le_constant_mul (q : Gears) (d : ℕ)
    {α : Type*} (A : Finset α) (f g : α → ℝ)
    (c : α → Chip) (m : α → Micro)
    {L : ℝ} (hL : 1 ≤ L) (h : ∀ i ∈ A, f i ≤ L * g i) :
    q.unit d A f c m ≤ L * q.unit d A g c m := by
  rcases A.eq_empty_or_nonempty with rfl | ha
  · simpa
  obtain ⟨i, hi, hi', e⟩ := q.exists_unit_eq d f c m ha
  rw [e, unit, dite_eq_left ha, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by exact Finset.prod_nonneg fun _ _ => (q.cost_pos ..).le)
  have hs : q.boost d (f i) (c i) (m i) ≤ L * q.boost d (g i) (c i) (m i) := by
    unfold boost
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h i hi) (by positivity)
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hL))
  let v (i : α) := toLex ((c i).speed (m i), q.boost d (g i) (c i) (m i))
  obtain ⟨j, hj, ej⟩ := A.exists_mem_eq_sup' ha v

  rw [ej]
  have e : v i ≤ v j := ej ▸ Finset.le_sup' v hi
  exact ((Prod.Lex.le_iff.mp e).resolve_left (hi' j hj).not_gt).2

end Gears

namespace Terrain

/-- A palette-wise uniform constant, independent of micro year, zooms,
Badge width and number of chips. -/
lemma unit_le_constant_mul (t : Terrain l a) (u : Terrain l b) (f : Face) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (q : Gears) (A : Badges), A.face ⊆ f →
      ∀ z : Badge → ℕ, t.unit q (A.withZoom z) ≤ L * u.unit q (A.withZoom z) := by
  let B (c : Col) : Badge := { (default : Badge) with col := c }
  obtain ⟨L,hL⟩ := (Set.Finite.image
    (fun c => t.sched.ratio (B c) / u.sched.ratio (B c)) (Finset.finite_toSet f)).bddAbove
  let K := max 1 L
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K ^ f.slots.card, one_le_pow₀ hK, fun q A ha z => ?_⟩
  have hcol (i : Badge) (hi : i ∈ A) : i.col ∈ f := ha (Finset.mem_image_of_mem _ hi)
  have hc : A.slots ⊆ f.slots := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image_of_mem Prod.fst (hcol j hj)
  suffices t.unit q _ ≤ K ^ A.slots.card * u.unit q _ from
    this.trans <| mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hK (Finset.card_le_card hc)) (u.unit_pos ..).le

  rw [unit_withZoom, unit_withZoom, Badges.unit, Badges.unit, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · exact (q.unit_pos _ _ _ _ (fun _ _ => t.sched.ratio_pos _)).le
  refine q.unit_le_constant_mul _ _ _ _ _ _ hK fun c hc => ?_
  rw [← div_le_iff₀ (u.sched.ratio_pos _)]
  exact (hL (Set.mem_image_of_mem _ (hcol c (Badges.mem_atSlot.mp hc).1))).trans (le_max_right ..)


lemma comparable (t : Terrain l a) (u : Terrain l b) (f : Face) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (q : Gears) (A : Badges), A.face ⊆ f → ∀ z : Badge → ℕ,
      t.unit q (A.withZoom z) ≤ L * u.unit q (A.withZoom z) ∧
      u.unit q (A.withZoom z) ≤ L * t.unit q (A.withZoom z) := by
  obtain ⟨K,g,g'⟩ := t.unit_le_constant_mul u f
  obtain ⟨L,-,h⟩ := u.unit_le_constant_mul t f
  exact ⟨max K L, g.trans (le_max_left ..), fun q A ha z =>
    ⟨(g' q A ha z).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (u.unit_pos ..).le),
     (h q A ha z).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (t.unit_pos ..).le)⟩⟩

end Terrain
end OAI.NumberTheory.Langlands.LatticeModifications
