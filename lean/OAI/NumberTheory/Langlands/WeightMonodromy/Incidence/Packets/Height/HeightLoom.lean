module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Toll
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Stitches

/-!
# Height loom

Turn an instance of the abstract incidence law on certain sides into
a height packet. Key point for the high-end erasure certificate:
we may need to aggregate low vertices to get a strong connection,
but can choose prime tags consistently with the aggregation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Height

open Finset Real Function

variable {K K₀ : GField}
variable (le : K₀ ≤ K) (B T s : ℝ) (reg : Finset K.G → Prop)
variable (Q U : Side K₀ → Incidence.Side K.G)

/-- Geometric and numerical requirements. -/
structure Warp (p : Scale) : Prop where
  low (a) : p.Low (Q a)
  high (b) : p.High (U b)
  lowReg (a) : reg (Q a).S
  highReg (b) : reg (U b).S
  main : p.Strong (Q .main) (U .main)
  spare : p.Strong (Q .spare) (U .main)
  slope_low (a) : ∀ x ∈ (Q a).I, |x - a.center T s| ≤ 2
  slope_high (a) : ∀ x ∈ (U a).I, |x + s + a.center T s| ≤ 2
  label_low (g) : ∀ x ∈ (Q (.frame g)).S, GField.res le x = g
  label_high (g) : ∀ x ∈ (U (.frame g)).S, GField.res le x = g
  sight : ∀ x ∈ (Q .main).I, ∀ t ∈ Set.Icc T (T+1), x - t ∈ (U .main).I
  all (x) : x ∈ (U .main).S
  vol : p.vol = 1
  small : 112 * p.ε ≤ rapid T
  largeT : 1 ≤ T
  positive : 0 < B
  left (a) : (U a).horiz⁻¹ ≤ B / 2
  right : exp (Q .main).I.hi / (Q .main).vert ≤ B / 2
  lower : (U .main).horiz ≤ B / 2

variable {C : Ac.{0}} [Abel C] [Measured C] {X : C} {V : Type} [Fintype V]
variable (bad : Set (FinPlace ℚ)) (P : Route V K.G) (A : Atlas K.G (Sb X))

structure Loom (M : Board) : Prop extends Warp le B T s reg Q U P.toScale where
  regular : P.Regular reg
  law : IncidenceLaw P (len C).sb A reg
  screen : P.Screen bad T
  modest : M.Modest
  radius : M.R = P.R
  marksQ (a) : M.Marks (Q a).I
  marksU (b) : M.Marks (U b).I

namespace Loom

variable {le B T s reg Q U bad P A}
variable {M : Board} (h : Loom le B T s reg Q U bad P A M)
include h

lemma low_disj : Disjoint (Q .main).region (Q .spare).region := by
  apply Set.disjoint_left.mpr
  intro x hm hs
  have ha := (abs_le.mp (h.slope_low .main x.1 hm.1)).2
  have hb := (abs_le.mp (h.slope_low .spare x.1 hs.1)).1
  simp only [Side.center] at ha hb
  linarith only [ha, hb]

lemma high_disj : Disjoint (U .main).region (U .spare).region := by
  apply Set.disjoint_left.mpr
  intro x hm hs
  have ha := (abs_le.mp (h.slope_high .main x.1 hm.1)).1
  have hb := (abs_le.mp (h.slope_high .spare x.1 hs.1)).2
  simp only [Side.center] at ha hb
  linarith only [ha, hb]

lemma connect (a b) : P.Connection (M.low (Q a)) (M.high (U b)) :=
  h.modest.connect h.radius h.regular.toRanged (h.low a) (h.high b) (h.marksU b)

lemma strong {a b} (hs : P.Strong (Q a) (U b)) :
    P.StrongConnection (M.low (Q a)) (M.high (U b)) (M.group (Q a)) :=
  h.modest.strong h.radius h.regular.toRanged (h.low a) (h.high b) hs (h.marksQ _) (h.marksU _)

lemma square (a b) :
    let q := M.low (Q a)
    let u := M.high (U b)
    Square (len C).sb (A.low q) (q.lowMass P.vol) (A.high u) (u.highMass P.vol)
      (A.edge q u) (P.weight q u) (P.ε * P.vol) :=
  h.law.square (h.connect a b).low (h.connect a b).high (h.highReg b) (h.connect a b).cut

lemma error : 112 * (P.ε * P.vol) ≤ rapid T := by
  rw [h.vol, mul_one]
  exact h.small

lemma ticket (a b) :
    ∃ tag, P.Ticket (M.low (Q a)) (M.high (U b)) tag ∧
      (P.Strong (Q a) (U b) → ∃ f : _ → _, tag = fun e => f (e.2, M.group (Q a) e.1)) := by
  by_cases hs : P.Strong (Q a) (U b)
  · obtain ⟨f, hf⟩ := h.screen.strongTicket (h.strong hs)
    exact ⟨_, hf, fun _ => ⟨f, rfl⟩⟩
  · have c := h.connect a b
    obtain ⟨t, ht⟩ := h.screen.ticket h.regular.toRanged c.lowGood
      c.low.quality.fine c.high.quality.fine
    exact ⟨t, ht, fun hu => (hs hu).elim⟩
lemma εvol : 0 ≤ P.ε * P.vol := mul_nonneg h.regular.ε_pos.le h.regular.vol_pos.le

lemma fourteen : 14 * (P.ε * P.vol) ≤ rapid T := by
  linarith only [h.error, h.εvol]

variable (x : ∀ a, Layout X (M.low (Q a)).Vert)
  (y : ∀ b, Layout X (M.high (U b)).Vert)
  (pair : ∀ a b, Stitch bad T ((M.low (Q a)).row (x a)) ((M.high (U b)).row (y b)))

section

-- internal assembly from stitching choices
variable (pres : ∀ a b, Presents (len C) (pair a b).lay
  (uncurry (A.edge (M.low (Q a)) (M.high (U b))))
  (uncurry (P.weight (M.low (Q a)) (M.high (U b)))) (P.ε * P.vol))
variable (tk : ∀ a b, P.Ticket (M.low (Q a)) (M.high (U b)) (pair a b).prime)

include pres tk

open Classical in
private lemma upper_size (a b u) : size (pair a b) u ≤ B * mass u := by
  have c := h.connect a b
  rw [size, show (pair a b).prime ⁻¹' (u : Set _) =
    (univ.filter ((pair a b).prime · ∈ u) : Set _) by ext; simp]
  apply ((pres a b).part_upper (fun e => (h.square a b).capped e.1 e.2) _).trans
  apply (c.total_mass (tk a b) h.regular.toRanged u).trans
  rw [h.vol, one_mul]
  exact mul_le_mul_of_nonneg_right ((h.left b).trans (half_le_self h.positive.le))
    (Route.mass_nonneg u)

open Classical in
private lemma lower_size (u) (hu : Test T u) :
    mass u / B - rapid T ≤ size (pair .main .main) u := by
  rw [size, show (pair .main .main).prime ⁻¹' (u : Set _) =
    (univ.filter ((pair .main .main).prime · ∈ u) : Set _) by ext; simp]
  have t := h.connect .main .main
  apply le_trans _ ((pres .main .main).part_lower _)
  apply sub_le_sub _ (by linarith only [h.error, h.εvol])
  rw [t.total_full (tk .main .main) h.screen h.all u
    (fun p hp => ⟨by linarith only [(hu p hp).1, h.largeT],
                   by linarith only [(hu p hp).2, h.largeT]⟩)
    (fun p hp x hx => h.sight x hx _ (hu p hp)), h.vol, one_mul]
  rw [div_eq_mul_inv, mul_comm (mass u)]
  apply mul_le_mul_of_nonneg_right _ (Route.mass_nonneg u)
  rw [← one_div, div_le_div_iff₀ h.positive t.highGood.horiz_pos, one_mul]
  apply le_trans h.lower
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    ((one_div (2:ℝ)).ge.trans (t.trimFactor h.regular.toGood))
    h.positive.le

omit pres tk in
private lemma batchError : 31 * (P.ε * P.vol) + 3 * P.ε * P.vol ≤ rapid T := by
  linarith only [h.error, h.εvol]

omit pres tk h in
private lemma batchMass (u) {r m} (hm : 0 ≤ m) (hr : r ≤ B/2) :
    m * (r * mass u) ≤ B * mass u * m / 2 := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hr (Route.mass_nonneg u)) hm)
  exact le_of_eq (by ring)

private lemma left_batches (u) :
    Batches B (rapid T) (mass u)
      (pair .main .main).lay ((pair .main .main).prime ⁻¹' u)
      (pair .main .spare).lay := by
  have a := h.connect .main .main
  have b := h.connect .main .spare
  obtain ⟨m, hm⟩ := h.law.mixer_low a.low
  refine batches_of_compatible (hm a.high a.cut) (hm b.high b.cut)
    h.high_disj (a.light h.regular (h.highReg _)) (b.light h.regular (h.highReg _))
    (pres _ _).settled (pres _ _).settled h.positive ?_
    (by rw [a.lowGood.sum_lowMass]; exact h.batchError)
  intro z t ht
  exact (a.low_mass (tk _ _) h.regular.toRanged u z t ht).trans
    (batchMass u (a.lowGood.lowMass_pos h.regular.vol_pos z).le (h.left _))

private lemma right_batches (u)
    (tag : ∃ f : _ → _,
      (pair .main .main).prime = fun e => f (e.2, M.group (Q .main) e.1)) :
    Batches B (rapid T) (mass u)
      (pair .main .main).lay ((pair .main .main).prime ⁻¹' u)
      (pair .spare .main).lay := by
  have a := h.strong h.main
  have b := h.strong h.spare
  obtain ⟨m, hm⟩ := h.law.mixer_high a.high (h.highReg _)
  obtain ⟨f, hf⟩ := tag
  have t := tk .main .main
  rw [hf] at t ⊢
  refine Batches.unmap (s := f ⁻¹' u)
    (f := fun e : _ × _ => (e.2, M.group (Q .main) e.1))
    (g := fun e : _ × _ => (e.2, M.group (Q .spare) e.1)) ?_
  refine batches_of_compatible
    (hm a.low a.cut a.back a.strong _ a.coh)
    (hm b.low b.cut b.back b.strong _ b.coh)
    h.low_disj (a.light_high h.regular (h.lowReg _)) (b.light_high h.regular (h.lowReg _))
    ((pres _ _).settled.map _ ?_) ((pres _ _).settled.map _ ?_) h.positive ?_
    (by rw [a.highGood.sum_highMass]; exact h.batchError)
  · intro e
    exact le_groupSup (M.group _) (fun z => A.edge _ _ z e.2) e.1
  · intro e
    exact le_groupSup (M.group _) (fun z => A.edge _ _ z e.2) e.1
  · intro i s hs
    exact (a.group_mass t h.regular.toRanged u i s hs).trans
      (batchMass u (a.highGood.highMass_pos h.regular.vol_pos i).le h.right)

end

theorem packet : Nonempty (Packet le bad B T s X) := by
  choose x hx using fun a => (h.square a .main).left.exists_layout
  choose y hy using fun b => (h.square .main b).right.exists_layout
  choose tag tk group using h.ticket
  choose pair pres hp using fun a b =>
    (h.square a b).exists_stitch (a := (M.low (Q a)).row (x a))
      (b := (M.high (U b)).row (y b))
      (hx a).settled (hy b).settled h.error
      (fun _ _ => h.screen.weightLink (tk a b) (h.connect a b).lowGood
        (h.connect a b).high.quality.fine)
  have ht a b : P.Ticket _ _ (pair a b).prime := by rw [hp]; exact tk a b
  refine ⟨{
    low a := (M.low (Q a)).row (x a)
    high b := (M.high (U b)).row (y b)
    slope_low a i := h.slope_low a _ ((h.connect a .main).lowGood.pin_mem i)
    slope_high b i := h.slope_high b _ ((h.connect .main b).highGood.pin_mem i)
    label_low g i := h.label_low g _ i.2.property
    label_high g i := h.label_high g _ i.2.property
    defect_low a := (hx a).defect.trans h.fourteen
    defect_high b := (hy b).defect.trans h.fourteen
    pair := pair
    upper := h.upper_size x y pair pres ht
    lower := h.lower_size x y pair pres ht
    left := h.left_batches x y pair pres ht
    right u := h.right_batches x y pair pres ht u ?_ }⟩
  rw [hp]
  exact group _ _ h.main

end Loom

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.Height
