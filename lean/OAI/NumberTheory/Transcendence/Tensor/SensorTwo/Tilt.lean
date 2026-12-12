module

public import OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Bounds
public import OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatPrices
public import OAI.NumberTheory.Transcendence.Tensor.Robust.Labels
import OAI.NumberTheory.Transcendence.Tensor.Price.Width

/-!
# Tilted prices and triangle reduction

To run the obstruction, we want to work only with labels on at
most three sites. Geometrically, some shapes (e.g. rectangle) would
lose in price if truncated this way.

We change perspective by pricing at twice the slope parameter.
Remarkably, **even keeping only triangles**, the gain of target
over baseline at least doubles, up to an additive constant. To
prove it we exploit four cut budgets from the good operation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo


open Site

/-! ## Geometry -/

def Levels.place (p : Levels) : Site → Plane := point (2*p.γ)

def charge : Site → ℝ
  | chord _ => 1/2
  | rail _ => 1/2
  | hub => 0

def fee (I : Label) : ℝ := ∑ x ∈ I.val, charge x

lemma charge_nonneg (x) : 0 ≤ charge x := by cases x <;> norm_num [charge]

namespace Levels.Valid
open point
variable {p : Levels} (h : p.Valid)

include h

lemma ht_orig : ht p.γ ≤ 1/8 := by
  rw [← sq_le_sq₀ ht_nonneg (by norm_num : (0:ℝ) ≤ 1/8), ht_sq h.γ_pos.le]
  linarith [h.slope, mul_le_mul_of_nonneg_left h.slope h.γ_pos.le]

lemma tilt_nn : 0 ≤ 2*p.γ := mul_nonneg (by norm_num) h.γ_pos.le

lemma ht_tilt : ht (2*p.γ) ≤ 2 * ht p.γ := by
  rw [← sq_le_sq₀ ht_nonneg (mul_nonneg (by norm_num) ht_nonneg), mul_pow,
    ht_sq h.tilt_nn, ht_sq h.γ_pos.le]
  linarith [h.γ_pos]

lemma width : Width (Set.range p.place) 100 :=
  width_all.mono (by linarith [h.ht_orig, h.ht_tilt])

lemma dist_hub (x : Site) : dist (p.place x) (p.place hub) ≤ 1 := by
  cases x with
  | hub => simp
  | rail i => rw [Levels.place, rail_hub]; norm_num
  | chord i => rw [Levels.place, chord_hub h.tilt_nn]; linarith [h.slope]

lemma dist_le (x y : Site) : dist (p.place x) (p.place y) ≤ 2 :=
  (dist_triangle _ (p.place hub) _).trans (by rw [dist_comm _ (p.place y)]
                                              linarith [h.dist_hub x, h.dist_hub y])

private lemma diag_gain :
    2 * √(1 + ht p.γ ^ 2) ≤ √(1 + ht (2*p.γ) ^ 2) + 1 := by
  have e : 1+p.γ ≤ √(1 + ht (2*p.γ) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [ht_sq h.tilt_nn]
    linarith [sq_nonneg p.γ]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith [ht_sq h.γ_pos.le, ht_sq h.tilt_nn]

private lemma edge (x y : Site) :
    2 * dist (point p.γ x) (point p.γ y) ≤ dist (p.place x) (p.place y) + charge x + charge y := by
  unfold Levels.place
  by_cases eq : x = y
  · subst y
    rw [dist_self, dist_self]
    linarith [charge_nonneg x]
  have neg {i j : Bool} : j ≠ i → j = !i := by cases i <;> cases j <;> simp
  have cr i j :
      2 * dist (point p.γ (chord i)) (point p.γ (rail j)) ≤
      dist (point (2*p.γ) (chord i)) (point (2*p.γ) (rail j)) + 1/2 + 1/2 := by
    by_cases e : j = i
    · rw [e, chord_rail]; linarith [h.ht_orig,
        dist_nonneg (x := point (2*p.γ) (chord i)) (y := point (2*p.γ) (rail i))]
    rw [neg e, diagonal, diagonal]
    linarith [h.diag_gain]
  rcases x with (i|i|_) <;> rcases y with (j|j|_) <;> dsimp only [charge]
  · rw [neg (show j ≠ i from fun e => eq (congrArg _ e.symm)), chord_chord, chord_chord]
    norm_num
  · exact cr ..
  · rw [chord_hub h.γ_pos.le, chord_hub h.tilt_nn]; linarith
  · rw [dist_comm, dist_comm (point (2*p.γ) _)]
    exact cr ..
  · rw [neg (show j ≠ i from fun e => eq (congrArg _ e.symm)), rail_rail, rail_rail]
    norm_num
  · rw [rail_hub, rail_hub]; norm_num
  · rw [dist_comm, dist_comm (point (2*p.γ) _), chord_hub h.γ_pos.le, chord_hub h.tilt_nn]; linarith
  · rw [dist_comm, dist_comm (point (2*p.γ) _), rail_hub, rail_hub]; norm_num
  · exact (eq rfl).elim

private lemma tri (I : Label) (x y z : Site) (hx : x ∈ I.val) (hy : y ∈ I.val) (hz : z ∈ I.val) :
    2 * perim3 (point p.γ x) (point p.γ y) (point p.γ z) ≤
    perim3 (p.place x) (p.place y) (p.place z) + fee I := by
  unfold perim3
  have sub : ∀ s ⊆ I.val, ∑ i ∈ s, charge i ≤ fee I :=
    fun _ hs => Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => charge_nonneg _)
  have pair a b (ha : a ∈ I.val) (hb : b ∈ I.val) :
      2 * dist (point p.γ a) (point p.γ b) ≤ dist (p.place a) (p.place b) + fee I := by
    by_cases e : a = b
    · simpa [e] using sub ∅ (by simp)
    apply (h.edge a b).trans
    rw [add_assoc, add_le_add_iff_left]
    simpa [e] using sub {a,b} (by simp [Finset.insert_subset_iff,ha,hb])
  by_cases e : x = y
  · rw [e, dist_self, dist_self]; linarith [pair _ _ hy hz, pair _ _ hz hy]
  by_cases f : x = z
  · rw [f, dist_self, dist_self]; linarith [pair _ _ hy hz, pair _ _ hz hy]
  by_cases g : y = z
  · rw [g, dist_self, dist_self]; linarith [pair _ _ hx hz, pair _ _ hz hx]
  have t := sub {x,y,z} (by simp [Finset.insert_subset_iff,hx,hy,hz])
  simp [e,f,g] at t
  linarith [h.edge x y, h.edge y z, h.edge z x]

omit h in
private lemma horizontal (I : Label) (hc : 3 < I.val.card) :
    ∃ x y : Leg I, dist (p.place x.val) (p.place y.val) = 1 := by
  by_cases h1 : ∀ i, chord i ∈ I.val
  · exact ⟨⟨_,h1 false⟩, ⟨_,h1 true⟩, chord_chord false⟩
  by_cases h2 : ∀ i, rail i ∈ I.val
  · exact ⟨⟨_,h2 false⟩, ⟨_,h2 true⟩, rail_rail false⟩
  obtain ⟨i,hi⟩ := not_forall.mp h1
  obtain ⟨j,hj⟩ := not_forall.mp h2
  have := Finset.card_le_univ (insert (chord i) (insert (rail j) I.val))
  rw [Finset.card_insert_of_notMem (by simp [hi]), Finset.card_insert_of_notMem hj,
    Shape.site_card] at this
  omega

omit h in
private lemma fee_large (I : Label) (hc : 3 < I.val.card) :
    3/2 ≤ fee I := by
  have e x : charge x = 1/2 - (if x = hub then (1:ℝ)/2 else 0) := by
    cases x <;> simp [charge]
  unfold fee
  simp_rw [e]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq' _]
  have : (4:ℝ) ≤ I.val.card := by exact_mod_cast hc
  split <;> linarith

lemma tilt (I : Label) : ∃ x y z : Leg I,
    2 * perimeter p.γ I ≤
      perim3 (p.place x.val) (p.place y.val) (p.place z.val) + fee I := by
  by_cases hc : I.val.card ≤ 3
  · obtain ⟨⟨x,y,z⟩,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun t : Leg I × Leg I × Leg I =>
        perim3 (point p.γ t.1.val) (point p.γ t.2.1.val) (point p.γ t.2.2.val))
    rw [perimeter, ite_eq_left hc, e]
    exact ⟨x,y,z, h.tri I _ _ _ x.property y.property z.property⟩
  obtain ⟨x,y,e⟩ := horizontal (p := p) I (not_le.mp hc)
  refine ⟨x,y,x, ?_⟩
  rw [perim3, dist_self, e, dist_comm, e, perimeter, ite_eq_right hc]
  have f := fee_large I (not_le.mp hc)
  have ht' := h.ht_orig
  have diag : √(1 + ht p.γ^2) ≤ 1 + ht p.γ := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith [show 0 ≤ ht p.γ from ht_nonneg]
  split
  · linarith
  split
  · linarith [h.slope]
  linarith

end Levels.Valid

/-! ## Cut budgets -/

namespace Shape
open scoped InnerProductSpace
open Module

lemma approx_orthonormal {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype I]
    (e : OrthonormalBasis I ℂ E) (S : Submodule ℂ E) (u : I → E) (hu : ∀ i, u i ∈ S) :
    finrank ℂ E - (finrank ℂ S : ℝ) ≤ ∑ i, ‖e i - u i‖^2 := by
  let b := stdOrthonormalBasis ℂ Sᗮ
  let v j := (b j).val
  have h : Orthonormal ℂ v := b.orthonormal
  calc
    _ = (finrank ℂ Sᗮ : ℝ) := by rw [← S.finrank_add_finrank_orthogonal]; push_cast; ring
    _ = ∑ j, ∑ i, ‖⟪v j, e i⟫_ℂ‖^2 := by
      simp_rw [e.sum_sq_norm_inner_left, h.norm_eq_one]
      simp
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      apply le_trans _ (h.sum_inner_products_le (s := Finset.univ) (e i - u i))
      have ez (j) : ⟪v j, u i⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp ((b j).property _ (hu i))
      simp [inner_sub_right, ez]

variable {p : Levels} {s : Shape p} {m : ℕ}

namespace Cut

variable (x : Site)

/-- Column index running through diagonals `a`, row index `i` at site `x`. -/
def panel (a : s.Assignment) (i : s.Local x) : s.Entry :=
  fun I l => if e : l.val = x then i ⟨I, e ▸ l.property⟩ else a I

lemma panel_diag (a : s.Assignment) :
    panel x a (s.atSite (diag a) x) = diag a := by
  funext I l
  unfold panel
  split <;> rfl

lemma panel_site (a : s.Assignment) (i : s.Local x) :
    s.atSite (panel x a i) x = i := by
  funext
  exact dite_eq_left rfl

lemma inj : Function.Injective (Function.uncurry (panel (s := s) x)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ e
  change panel x a i = panel x b j at e
  refine Prod.ext ?_ (show i = j by rw [← panel_site x a i, e, panel_site])
  funext I
  obtain ⟨l,hl⟩ : ∃ l : Leg I, l.val ≠ x := by
    obtain ⟨y,hy,z,hz,ne⟩ := Finset.one_lt_card.mp I.property
    by_cases h : y = x
    · exact ⟨⟨z,hz⟩, h ▸ ne.symm⟩
    exact ⟨⟨y,hy⟩, h⟩
  simpa [panel,hl] using congrFun (congrFun e I) l

def col (u : s.Entry → ℂ) (a : s.Assignment) : EuclideanSpace ℂ (s.Local x) :=
  WithLp.toLp 2 (fun i => u (panel x a i))

lemma col_Y (a : s.Assignment) :
    col x s.Y a = EuclideanSpace.basisFun (s.Local x) ℂ (s.atSite (diag a) x) := by
  ext i
  rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  change s.Y (panel x a i) = _
  split
  · subst i
    rw [panel_diag, Y_diag]
  · rename_i hi
    apply Y_off
    rintro ⟨b,e⟩
    have eq : (b, s.atSite (diag b) x) = (a, i) := inj x ((panel_diag x b).trans e)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact hi rfl

variable (z : s.Raw → ℂ)

def columnSpan : Submodule ℂ (EuclideanSpace ℂ (s.Local x)) :=
  Submodule.span ℂ (Set.range fun jp : Bool × s.Plug x =>
    WithLp.toLp 2 (fun i => rawT z jp.1 x i jp.2))

lemma mem (a : s.Assignment) : col x (produce z) a ∈ columnSpan x z := by
  let scalar (j) (r : s.Route) :=
    s.seam (rawG z j) r.1 * ∏ y ∈ Finset.univ.erase x,
      rawT z j y (s.atSite (diag a) y) (s.plug r y)
  have eq : col x (produce z) a = ∑ j, ∑ r,
      scalar j r • WithLp.toLp 2 (fun i => rawT z j x i (s.plug r x)) := by
    ext i
    simp only [col, produce, output, close, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ x), panel_site, ← mul_assoc]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun y hy => ?_)) rfl
    have ey : s.atSite (panel x a i) y = s.atSite (diag a) y :=
      funext fun _ => dite_eq_right (Finset.mem_erase.mp hy).1
    rw [ey]
  rw [eq]
  exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun r _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, s.plug r x), rfl⟩)

lemma cut (hz : Productive z) :
    (Fintype.card (s.Local x) : ℝ) ≤ 4 * Fintype.card (s.Plug x) := by
  let miss := ∀ I : { I : Label // x ∉ I.val }, s.Symbol I.val
  let split : s.Assignment ≃ s.Local x × miss :=
    Equiv.piEquivPiSubtypeProd (fun I : Label => x ∈ I.val) s.Symbol
  let err (a) := ‖col x s.Y a - col x (produce z) a‖^2
  have he : 4 * ∑ a, err a ≤ (Fintype.card s.Assignment : ℝ) := by
    rw [← sq_Y]
    refine (mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans hz
    simp_rw [err, EuclideanSpace.norm_sq_eq]
    rw [← Fintype.sum_prod_type']
    refine le_trans (Finset.sum_image (f := fun e => ‖s.Y e - produce z e‖ ^ 2)
      (inj x).injOn).symm.le ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [← split.symm.sum_comp err, Fintype.sum_prod_type_right,
    Fintype.card_congr split, Fintype.card_prod, Nat.cast_mul] at he
  have block (b : miss) :
      (Fintype.card (s.Local x) : ℝ) - 2 * Fintype.card (s.Plug x)
        ≤ ∑ i, err (split.symm (i,b)) := by
    have rank : (finrank ℂ (columnSpan x z) : ℝ) ≤ 2 * Fintype.card (s.Plug x) := by
      have : finrank ℂ (columnSpan x z) ≤ Fintype.card (Bool × s.Plug x) :=
        finrank_range_le_card _
      rw [Fintype.card_prod, Fintype.card_bool] at this
      exact_mod_cast this
    have e (i) : s.atSite (diag (split.symm (i,b))) x = i :=
      congrArg Prod.fst (split.apply_symm_apply (i,b))
    simp_rw [err, col_Y, e]
    refine le_trans (sub_le_sub_left rank _) ?_
    simpa using approx_orthonormal (EuclideanSpace.basisFun (s.Local x) ℂ)
      (columnSpan x z) _ (fun i => mem x z (split.symm (i,b)))
  have main := (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun b _ => block b) (show (0:ℝ) ≤ 4 by norm_num)).trans he
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at main
  have hm : 0 < (Fintype.card miss : ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hm
  linarith [show 0 ≤ (Fintype.card (s.Plug x) : ℝ)*Fintype.card miss by positivity]

end Cut


lemma bits_symbol (s : Shape p) (I) : bits (s.Symbol I) = lg (s.alphabet I) := by
  rw [bits_eq, Fintype.card_fin]

lemma pow_lg {x : ℝ} (hx : 0 < x) : (2:ℝ) ^ lg x = x :=
  Real.rpow_logb (by norm_num) (by norm_num) hx

lemma sum_site {A : Type} [AddCommMonoid A] (f : Site → A) :
    ∑ x, f x = (∑ i, f (chord i)) + ((∑ i, f (rail i)) + f hub) :=
  prod_site (R := Multiplicative A) f

lemma sum_fee (s : Shape p) :
    ∑ I, fee I * bits (s.Symbol I) = ∑ x, charge x * bits (s.Local x) := by
  have inner x :
      charge x * bits (s.Local x) =
      ∑ I : Label, if x ∈ I.val then charge x * bits (s.Symbol I) else 0 := by
    rw [bits_pi, Finset.mul_sum, ← Finset.sum_filter,
      Finset.sum_subtype (p := fun I : Label => x ∈ I.val) _ (by simp)]
  simp_rw [inner]
  rw [Finset.sum_comm]
  simp [fee, Finset.sum_mul]

lemma Productive.fee_bound {z : s.Raw → ℂ} (hz : Productive z) (h : s.Bounds m) :
    ∑ I, fee I * bits (s.Symbol I) ≤ s.baseline + 4 := by
  have c i : bits (s.Local (chord i)) ≤ 2 + lg s.N := by
    rw [bits_le_iff, Real.rpow_add (by norm_num : (0:ℝ) < 2), pow_lg h.N_pos]
    norm_num only
    apply (Cut.cut _ _ hz).trans
    change 4 * (Fintype.card (s.State i) : ℝ) ≤ _
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (h.valid.state_le i) (by norm_num)
  have r i : bits (s.Local (rail i)) ≤ 2 + (lg s.M + lg p.J) := by
    rw [bits_le_iff, Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_add (by norm_num : (0:ℝ) < 2), pow_lg h.M_pos,
      pow_lg (by exact_mod_cast h.pValid.cat)]
    norm_num only
    apply (Cut.cut _ _ hz).trans
    change 4 * (Fintype.card (s.Out i × Fin p.J) : ℝ) ≤ _
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_fin, Fintype.card_fin]
    gcongr
    exact h.valid.out_le i
  rw [sum_fee, sum_site, Fintype.sum_bool, Fintype.sum_bool]
  unfold baseline charge
  linarith [c false, c true, r false, r true]

/-! ## Tilted target -/

def distribution (p : Levels) (A : Label → Type) :
    Layout Plane (∀ I, Leg I → A I) :=
  Layout.pi fun I => Layout.shared (fun j : Leg I => p.place j.val) (A I)

def layout (s : Shape p) : Layout Plane s.Entry := distribution p s.Symbol

lemma Bounds.width (h : s.Bounds m) : Width s.layout.supp 100 := by
  refine h.pValid.width.subset ?_
  rintro w ⟨_,_,e⟩
  by_contra hwn
  exact e fun _ _ he => (hwn ⟨_,he.symm⟩).elim

abbrev Binary (s : Shape p) (I : Label) :=
  Fin ⌊bits (s.Symbol I)⌋₊ → ZMod 2

lemma Binary.double {I} (b : s.Binary I) : b + b = 0 := by
  funext
  exact (by decide : ∀ x : ZMod 2, x+x = 0) _

lemma bits_binary (s : Shape p) (I) :
    bits (s.Binary I) = ⌊bits (s.Symbol I)⌋₊ := by
  rw [bits_fun]
  simp [bits]

lemma binary_card (s : Shape p) (I) :
    Fintype.card (s.Binary I) ≤ Fintype.card (s.Symbol I) := by
  have q := (bits_le_iff (s.Binary I) (bits (s.Symbol I))).mp
    (by rw [bits_binary]; exact Nat.floor_le (bits_nonneg _))
  rw [rpow_bits] at q
  exact_mod_cast q

structure Triples where
  x (I) : Leg I
  y (I) : Leg I
  z (I) : Leg I

def Triples.w (t : Triples) (p : Levels) (I : Label) : ℝ :=
  perim3 (p.place (t.x I).val) (p.place (t.y I).val) (p.place (t.z I).val)

def book (s : Shape p) (t : Triples) : Robust.Book where
  I := Label
  lab I := {
    A := s.Binary I
    x := p.place (t.x I).val
    y := p.place (t.y I).val
    z := p.place (t.z I).val
  }

lemma Bounds.book_width (h : s.Bounds m) (t) :
    Width (s.book t).layout.supp 100 := by
  refine h.pValid.width.subset ?_
  rintro w ⟨_,_,e⟩
  by_contra hwn
  have ne j : w ≠ p.place j := fun he => hwn ⟨j,he.symm⟩
  exact e fun _ => ⟨fun he => (ne _ he).elim, fun he => (ne _ he).elim, fun he => (ne _ he).elim⟩

lemma Bounds.book_card (h : s.Bounds m) (t) :
    Nat.card (s.book t).Index ≤ p.D m ^ 3 := by
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h.assignment 3)
  have : Nat.card (s.book t).Index ≤ Fintype.card s.Assignment ^ 3 := by
    change Nat.card (∀ I, s.Binary I × s.Binary I × s.Binary I) ≤ _
    rw [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_pow]
    refine Finset.prod_le_prod fun I _ => ?_
    rw [Fintype.card_prod, Fintype.card_prod, ← sq, ← pow_succ']
    exact Nat.pow_le_pow_left (s.binary_card I) _
  exact_mod_cast this

def benchmark (s : Shape p) : ℝ :=
  s.baseline + 2 * (p.b + 2*p.h) * p.G - p.η*p.G/4

lemma label_card : Fintype.card Label ≤ 32 := by
  have := Fintype.card_le_of_injective (fun I : Label => I.val) Subtype.val_injective
  rwa [Fintype.card_finset, site_card] at this

lemma _root_.OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Levels.Valid.room (h : p.Valid) :
    1000 * lg p.C + 10000 ≤ p.η*p.G/4 := by
  linarith [h.dim,h.lg_C_le,h.bread,h.hexchange,h.P_bound,h.G_gain]

lemma Productive.book {z : s.Raw → ℂ} (hz : Productive z) (h : s.Bounds m) :
    ∃ t, s.benchmark ≤ (s.book t).cost := by
  have hp := h.pValid
  obtain ⟨t, ht⟩ : ∃ t : Triples, ∀ I, 2 * perimeter p.γ I ≤ t.w p I + fee I := by
    choose x y z hz using hp.tilt
    exact ⟨⟨x,y,z⟩, hz⟩
  have key (I) :
      2 * (perimeter p.γ I * lg (s.alphabet I))
        ≤ t.w p I * bits (s.Binary I) + fee I * bits (s.Symbol I) + 3 := by
    have hw : 0 ≤ t.w p I := by unfold Triples.w perim3; positivity
    have w3 : t.w p I ≤ 3 := by
      unfold Triples.w perim3
      apply le_trans (div_le_div_of_nonneg_right
        (add_le_add (add_le_add (hp.dist_le ..) (hp.dist_le ..)) (hp.dist_le ..)) (by norm_num))
      norm_num
    rw [← bits_symbol, bits_binary]
    linarith [mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (bits (s.Symbol I))).le hw,
      mul_le_mul_of_nonneg_right (ht I) (bits_nonneg (s.Symbol I))]
  have summ := Finset.sum_le_sum (s := Finset.univ) (fun I _ => key I)

  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at summ
  change 2 * s.price ≤ (s.book t).cost + _ + _ at summ
  refine ⟨t, ?_⟩
  have card : (Fintype.card Label : ℝ) ≤ 32 := by exact_mod_cast label_card
  unfold benchmark
  linarith [hz.fee_bound h, hp.room, hp.lg_C_nonneg, h.valid.target]

end Shape
end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
