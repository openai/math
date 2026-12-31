module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Route

/-!
# Additivity of harvest under tensor product
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread Bose Tensor _root_.MeasureTheory Filter

/-! ## Boosters -/

namespace Boost

variable {K D : Type} [Field K] [CommRing D] [Algebra K D]
variable {p : Price Space K} {x y x' y' : Sheet Space D} {c d : ℝ}

lemma refl (p : Price Space K) (x : Sheet Space D) : Boost p x x 0 :=
  fun _ => by simp

lemma mono (h : Boost p x y c) (le : c ≤ d) : Boost p x y d :=
  fun s => (h s).trans (by gcongr)

lemma mul (h : Boost p x y c) (g : Boost p x' y' d) :
    Boost p (x*x') (y*y') (c+d) := by
  intro s
  have a := h (s.adjoin y')
  have b := g (s.adjoin x)
  rw [bill_adjoin, bill_adjoin] at a b
  rw [mul_comm y', mul_comm y'] at a
  rw [EReal.coe_add, ← add_assoc]
  exact b.trans (by gcongr)

lemma map {D' : Type} [CommRing D'] [Algebra K D']
    (h : Boost p x y c) (f : D →ₗ[K] D') : Boost p (x.map f) (y.map f) c := by
  intro s
  simpa only [bill, Back.applyTo, Sheet.zipWith_map_left, Sheet.zipWith_map_right] using!
    h (s.map (·.comp f))

variable {I J : Type}

lemma pull {x y : Sheet Space (I → K)}
    (h : Boost p x y c) (f : J → I) :
    Boost p (x.map (· ∘ f)) (y.map (· ∘ f)) c :=
  h.map ⟨⟨(· ∘ f), fun _ _ => rfl⟩, fun _ _ => rfl⟩

lemma tensor {x y : Sheet Space (I → K)} {x' y' : Sheet Space (J → K)}
    (h : Boost p x y c) (g : Boost p x' y' d) :
    Boost p (outer x x') (outer y y') (c+d) := by
  simpa only [Sheet.mul_def, Sheet.zipWith_map_left, Sheet.zipWith_map_right, outer]
    using! (h.pull (J := I × J) Prod.fst).mul (g.pull Prod.snd)

variable [SheetAPI] {τ} (hp : p.Law τ)
include hp

lemma move_left (h : Boost p x y c) (a : ℝ) : Boost p (x.shift a) y (c+a) := by
  intro s
  rw [bill, Back.applyTo, Sheet.zipWith_shift_right, hp.sheet.shift,
    EReal.coe_add, ← add_assoc]
  gcongr
  exact h _

lemma move_right (h : Boost p x y c) (a : ℝ) : Boost p x (y.shift a) (c-a) := by
  intro s
  rw [bill, bill, Back.applyTo, Back.applyTo, Sheet.zipWith_shift_right, hp.sheet.shift,
    add_assoc, ← EReal.coe_add, add_sub_cancel]
  exact h _

end Boost

section
variable {K I J : Type} [Field K] [Finite I] [Finite J] [Nonempty I] [Nonempty J]

lemma last_tensor (x : Sheet Space (I → K)) (y : Sheet Space (J → K)) (L : ℝ) :
    last L (outer x y) = outer (last L x) (last L y) := by
  rw [last, last, last, logCard_prod, place_outer]
  rw [outer, outer, Sheet.zipWith_shift_right, Sheet.zipWith_shift_left, Sheet.shift_shift,
    mul_add, neg_add]

end

variable {R V : Type} [CommRing R] {A B : Row Wires}

variable [SheetAPI]

lemma Port.sales_mul (P : Port R) {t} (ht : 0 ≤ t) (u)
    (x : P.T.Raw A) (y : P.T.Raw B) (i : Index) (w)
    (r : Sheet Space (A.Raw i.n → R)) (r' : Sheet Space (B.Raw i.n → R)) :
    P.sales t u (x.mul y) i w (cross r r') =
      P.sales t u x i w r + P.sales t u y i w r' := by
  have h : 0 ≤ (↑(t/i.s) : EReal) := EReal.coe_nonneg.mpr (div_nonneg ht i.s_pos.le)
  unfold sales income earn
  erw [burn_cross, ← EReal.left_distrib_of_nonneg_of_ne_top h (by simp),
    ← Rev.prod (P.T.law i w).toLaw]
  rfl

omit [SheetAPI] in
lemma raw_mul_zero (P : Port R) (A B : Row Wires) :
    (0 : P.T.Raw A).mul (0 : P.T.Raw B) = 0 := by
  apply Thermal.Raw.ext
  · funext i w
    exact outer_label 0
  · funext i w
    exact outer_label 0

variable {O : Office R V}
  {x : ℝ → Ticket R A} {y : ℝ → Ticket R B} {v v' c d : ℝ}

lemma Receipt.mul {l U ε ε' S t : ℝ} {i} {r r' p p'}
    (h : Receipt O x v c l U ε S t i r p) (g : Receipt O y v' d l U ε' S t i r' p')
    (ht : 0 ≤ t) :
    Receipt O (fun t => (x t).mul (y t)) (v + v') (c + d) l U (ε+ε') S t i
      (cross r r') (cross p p') where
  stamp := by simpa only [one_mul] using! h.stamp.tensor g.stamp
  post z hz := by
    classical
    have he : (cross r r').support ⊆ r.support ∪ r'.support :=
      Sheet.support_zipWith Finset.subset_union_left Finset.subset_union_right
    rcases Finset.mem_union.mp (he hz) with hz|hz
    · exact h.post z hz
    · exact g.post z hz
  boost w := by
    erw [Ticket.play_mul, burn_cross]
    have a := (h.boost w).tensor (g.boost w)
    rw [← last_tensor] at a
    exact a.mono (le_of_eq (by ring))
  far j w := by
    rw [Ticket.play_mul, Port.sales_mul _ ht]
    refine (add_le_add (h.far j w) (g.far j w)).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact le_of_eq (by ring)
  near j w := by
    rw [Ticket.play_mul, Port.sales_mul _ ht]
    refine (add_le_add (h.near j w) (g.near j w)).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact le_of_eq (by ring)
  origin j w := by
    rw [← raw_mul_zero, Port.sales_mul _ ht]
    refine (add_le_add (h.origin j w) (g.origin j w)).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact le_of_eq (by ring)

theorem joint : JointAPI where
  mul h g l U ε hl hU he := by
    filter_upwards [h l U _ hl hU (half_pos he), g l U _ hl hU (half_pos he)] with S h g
    filter_upwards [h, g, eventually_ge_atTop 0] with t h g ht
    filter_upwards [h, g]
    rintro i ⟨_, _, hi⟩ ⟨_, _, gi⟩
    rw [← add_halves ε]
    exact ⟨_, _, hi.mul gi ht⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
