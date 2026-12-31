module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Profit

/-!
# Splitting depth-step costs

`coin b U D` measures the one-step loss of toll after delay on U.
Equivalently the one-step kernel cost. To add independent costs with
different denominators, combine the one-step kernels.
-/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}

variable {X : Cord d} [Rich X] (b : ℝ)

def coin (a c : Patch X) := toll a c - toll (lag b a) c

theorem coin_kernel (a c : Patch X) : coin b a c = toll (a ⊓ lift b c) c := by
  rw [coin,cutback,sub_eq_iff_eq_add,add_comm,←split_inf,
    inf_eq_right.mpr ((lag_gc ..).mp (swallow ..))]

theorem coin_face (a c : Patch X) : coin b a c = toll a (lag b a ⊔ c) := by
  rw [coin,sub_eq_iff_eq_add,←split_sup,sup_eq_left.mpr (swallow ..)]

variable {a c : Patch X}

theorem coin_lower {a'} (h : a ≤ a') (c) : coin b a c ≤ coin b a' c := by
  rw [coin_kernel,coin_kernel]
  exact lower_toll (inf_le_inf h le_rfl) _

theorem coin_upper {c'} (h : c ≤ c') (a) : coin b a c' ≤ coin b a c := by
  rw [coin_face,coin_face]
  exact upper_toll (sup_le_sup le_rfl h) _

-- localized order right under left via a∩c. 
theorem coin_cover (a c : Patch X) : coin b (a ⊔ c) c = coin b a c := by
  rw [coin,coin,via_sup,cutback,cutback, split_sup,
    zero_toll.mpr ((lag_gc ..).mp (swallow ..)), add_zero,
    sup_eq_right.mpr ((lag_gc ..).mp (swallow ..))]

theorem coin_mask (a c : Patch X) : coin b a (a ⊓ c) = coin b a c := by
  rw [coin,coin,via_inf,split_inf, inf_eq_left.mpr (swallow ..),
    zero_toll.mpr (swallow ..), zero_add]

variable {b}

theorem coin_slide {t} (hb : 0 ≤ b) (ht : 0 ≤ t) (a c : Patch X) :
    coin b (lag t a) c = coin b a (lift t c) := by
  rw [coin,coin,cutback,←cutback (lag b a),←lag_add hb ht,←lag_add ht hb,add_comm]

theorem coin_wall {F : Cord d} [Rich F] (h : Pure F) :
    coin b (wall F a) (wall F c) = coin b a c := by
  rw [coin,coin,←wall_lag,h.wall,h.wall]

theorem coin_image {Y : Cord d} [Rich Y] {s} (r : Reach X Y s) (a c) :
    coin b (r.push a) c = s • coin b a (r.pre c) := by
  rw [coin,coin,←r.comm,r.push_toll,r.push_toll,smul_sub]

variable {J : Type}

theorem toll_many (s : Finset J) (a : Patch X) (D : J → Patch X) :
    toll a (s.inf D) ≤ ∑ i ∈ s, toll a (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty,Finset.sum_empty, zero_toll.mpr le_top]
  | insert i s h ih =>
    rw [Finset.inf_insert,Finset.sum_insert h,split_inf]
    exact add_le_add le_rfl ((lower_toll inf_le_left _).trans ih)

theorem coin_many (s : Finset J) (a : Patch X) (D : J → Patch X) :
    coin b a (s.inf D) ≤ ∑ i ∈ s, coin b a (D i) := by
  rw [coin_kernel]
  refine (toll_many ..).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [coin_kernel]
  exact lower_toll (inf_le_inf le_rfl (lift_le (Finset.inf_le hi))) _

theorem toll_independent (s : Finset J) (D U : J → Patch X)
    (indep : ∀ i j, i ≠ j → U i ≤ D j)
    (ha : ∀ i ∈ s, U i ≤ a) :
    ∑ i ∈ s, toll (U i) (D i) ≤ toll a (s.inf D) := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => rw [Finset.sum_empty]; exact positive ..
  | insert i s h ih =>
    rw [Finset.sum_insert h,Finset.inf_insert,split_inf]
    refine add_le_add (lower_toll (ha i (Finset.mem_insert_self ..)) _) (ih ?_)
    intro j hj
    exact le_inf (ha j (Finset.mem_insert_of_mem hj)) (indep j i (by rintro rfl; contradiction))

theorem coin_independent [Fintype J] (D U : J → Patch X)
    (indep : ∀ i j, i ≠ j → U i ≤ D j) (ha : ∀ i, U i ≤ a) :
    ∑ i, coin b (U i) (D i) ≤ coin b a (Finset.univ.inf D) := by
  simp only [coin_kernel]
  apply toll_independent Finset.univ D (fun i => U i ⊓ lift b (D i))
  · exact fun i j h => inf_le_of_left_le (indep i j h)
  · intro i _
    refine le_inf (inf_le_of_left_le (ha i)) ((lag_gc ..).mp (Finset.le_inf ?_))
    intro j _
    by_cases h : i = j
    · subst j
      exact (lag_gc ..).mpr inf_le_right
    · exact (swallow ..).trans (inf_le_of_left_le (indep i j h))

/- Maximal wing under all the other demands. -/
open Classical in
def wing [Fintype J] (D : J → Patch X) (a : Patch X) (i : J) :=
  a ⊓ (Finset.univ.erase i).inf D

theorem wing_budget [Fintype J] (D : J → Patch X) (a : Patch X) :
    ∑ i, coin b (wing D a i) (D i) ≤ coin b a (Finset.univ.inf D) := by
  classical
  exact coin_independent D (wing D a)
    (fun _ j h => inf_le_of_right_le (Finset.inf_le
      (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ j⟩)))
    (fun _ => inf_le_left)

theorem wall_wing {F : Cord d} [Rich F] [Fintype J]
    (D : J → Patch X) (i : J) {p}
    (ha : p ≤ wall F a) (h : ∀ j, i ≠ j → p ≤ wall F (D j)) :
    p ≤ wall F (wing D a i) := by
  classical
  rw [wing,wall_inf,wall_many]
  exact le_inf ha (Finset.le_inf fun j hj => h j (Finset.mem_erase.mp hj).1.symm)

/-- Two-faced depth-step telescope. -/
theorem two_faces {T r : ℝ} (hT : 0 ≤ T) (hb : 0 < b)
    (f g : ℝ → Bud d.U)
    (fn : ∀ z, 0 ≤ f z) (gn : ∀ z, 0 ≤ g z)
    (pay : ∀ z w, 0 ≤ z → 0 ≤ w → z+w ≤ T →
      d.bill (b*r) ≤ (f z - f (z+b)) + (g w - g (w+b))) :
    d.bill (T*r) ≤ f 0 + g 0 := by
  rcases le_total r 0 with hr|hr
  · exact (Bud.mono_bill (mul_nonpos_of_nonneg_of_nonpos hT hr)).trans
      ((map_zero _).trans_le (add_nonneg (fn _) (gn _)))
  have main (n : ℕ) (z : ℝ) (hz : 0 ≤ z) (hle : z + n*b ≤ T + b) :
      d.bill (n*b*r) ≤ f z + (g 0 - g (n*b)) := by
    induction n generalizing z with
    | zero => simpa using fn z
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul] at hle ⊢
      rw [add_mul,map_add]
      apply (add_le_add (ih (z+b) (by positivity) (by linarith))
        (pay _ (n*b) hz (by positivity) (by linarith))).trans
      exact le_of_eq (by abel)
  have low := (div_le_iff₀ hb).mp (Nat.le_ceil (T/b))
  have hi := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hT hb.le)).le hb.le
  rw [add_mul,one_mul, div_mul_cancel₀ _ hb.ne'] at hi
  exact (Bud.mono_bill (mul_le_mul_of_nonneg_right low hr)).trans
    ((main _ _ le_rfl (by rwa [zero_add])).trans (add_le_add le_rfl (sub_le_self _ (gn _))))

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
