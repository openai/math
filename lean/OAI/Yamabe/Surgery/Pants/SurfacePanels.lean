module

public import OAI.Yamabe.Surgery.Klein.Basic
public import OAI.Yamabe.Surgery.Pants.SurfaceDefinitions

namespace OAI

/-!
# Panel charts on doubled pants

We develop the coordinate identities for the two panels. First, on `half` each panel
is a bijection to its closed side; sides intersect exactly in the
three negative edges. Second, around each of these edges there is a
reflection in the model Klein disk which exchanges panels. This
extends each bijection to the open domain `W`, larger than `half`.
We characterize sides and other geometrically important subsets
on these extended charts.
-/

public section

namespace Yamabe.Surgery.Pants.SurfaceTopology

open Filter Set Topology

local notation "B" => ℝ × ℝ

open Klein

variable {x y : B} {i j : Fin 3} {a a' : Pants} {b c : Bool}

/-! ## Panels on the set-theoretic double -/

theorem ext_raw (h : a.coordinate = a'.coordinate) (ht : a.foldHeight = a'.foldHeight) : a = a' := by
  cases a; cases a'; congr

theorem exists_side (a : Pants) : ∃ b, a ∈ side b := a.foldHeight_mem

theorem ext_side (h : a.coordinate = a'.coordinate) (ha : a ∈ side b) (ha' : a' ∈ side b) :
    a = a' := by
  change a.foldHeight = _ at ha
  change a'.foldHeight = _ at ha'
  exact ext_raw h (by rw [ha, ha', h])

theorem height_eq (b c : Bool) (x : B) :
    height b x = height c x ↔ b = c ∨ ∃ i, q i x = -1 := by
  rw [height, height, ← sub_eq_zero, ← sub_mul, mul_eq_zero, Finset.prod_eq_zero_iff]
  have hz (r : ℝ) : r + 1 = 0 ↔ r = -1 := by rw [add_eq_zero_iff_eq_neg]
  cases b <;> cases c <;> norm_num [hz]

theorem edge_subset_side (i : Fin 3) (b : Bool) : edge i ⊆ side b := by
  intro a ha
  obtain ⟨c, hc⟩ := a.foldHeight_mem
  show a.foldHeight = height b a.coordinate
  rw [hc, height_eq]
  exact Or.inr ⟨i, ha⟩

theorem side_other {a : Pants} {b : Bool} (ha : a ∈ side b) :
    (a ∈ side (!b) ↔ ∃ i, a ∈ edge i) := by
  change a.foldHeight = height b _ at ha
  change a.foldHeight = height (!b) _ ↔ _
  have hb : b ≠ (!b) := by cases b <;> decide
  rw [ha, height_eq, or_iff_right hb]
  rfl

theorem panel_half (b : Bool) (hx : x ∈ half) :
    panel b x = ⟨x, hx, height b x, b, rfl⟩ := by
  rw [panel_def, ite_eq_left hx, basic, dite_eq_left hx]

theorem panel_mem_side (b : Bool) {x : B} (hx : x ∈ half) : panel b x ∈ side b := by
  rw [panel_half b hx]; rfl

theorem pt_panel (b : Bool) {x : B} (hx : x ∈ half) : (panel b x).coordinate = x := by
  rw [panel_half b hx]

theorem panel_pt {a : Pants} {b : Bool} (ha : a ∈ side b) : panel b a.coordinate = a :=
  ext_side (pt_panel b a.coordinate_mem) (panel_mem_side b a.coordinate_mem) ha

theorem image_half (b : Bool) : panel b '' half = side b := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact panel_mem_side b hx
  · exact fun ha => ⟨_, a.coordinate_mem, panel_pt ha⟩

theorem exists_panel (a : Pants) : ∃ b x, x ∈ half ∧ panel b x = a := by
  obtain ⟨b, ha⟩ := exists_side a
  exact ⟨b, _, a.coordinate_mem, panel_pt ha⟩

theorem panel_eq_panel_half (b c : Bool) {x y : B} (hx : x ∈ half) (hy : y ∈ half) :
    panel b x = panel c y ↔ x = y ∧ (b = c ∨ ∃ i, q i x = -1) := by
  rw [panel_half b hx, panel_half c hy, Pants.mk.injEq]
  apply and_congr_right
  rintro rfl
  exact height_eq _ _ _

/-! ## Extended chart domain -/

theorem W_subset_D : W ⊆ D := fun _ hx => hx.1.1

theorem mem_half_iff (hx : x ∈ collaredHexagon) :
    x ∈ half ↔ ∀ i, 0 ≤ (toSeam i x).1 := by
  change _ ∧ _ ↔ _
  rw [and_iff_right hx]
  exact forall_congr' fun i => (toSeam_nonneg i hx.1).symm

theorem half_subset_W : half ⊆ W := by
  intro x hx
  exact ⟨hx.1, fun i =>
    lt_of_lt_of_le (neg_neg_of_pos width_pos) ((mem_half_iff hx.1).1 hx i)⟩

theorem isOpen_W : IsOpen W := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h : ∀ᶠ y in 𝓝 x, ∀ i, -width < (toSeam i y).1 :=
    eventually_all.2 fun i =>
      (contDiffAt_toSeam i (W_subset_D hx)).continuousAt.fst.eventually (lt_mem_nhds (hx.2 i))
  exact inter_mem (isOpen_collaredHexagon.mem_nhds hx.1) h

theorem trichotomy (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i - 1 := by
  revert i j
  decide

theorem neg_width_lt : -width < width :=
  (neg_neg_of_pos width_pos).trans width_pos

theorem fromCuff_mem_W (i : Fin 3) {w : B} (hw : |w.1| < width) :
    fromCuff i w ∈ W ↔ -width < bd w.1 w.2 ∧ -width < bd w.1 (-w.2) := by
  rw [abs_lt] at hw
  change _ ∧ _ ↔ _
  rw [and_iff_right ((fromCuff_mem_collaredHexagon i hw.2).mpr hw.1), ← toSeam_fromCuff_next, ← toSeam_fromCuff_prev]
  refine ⟨fun h => ⟨h _, h _⟩, fun h j => ?_⟩
  rcases trichotomy i j with rfl | rfl | rfl
  · apply neg_width_lt.trans
    exact (toCuff_apart (fromCuff_mem_D _ _) (by rw [toCuff_fromCuff]; exact hw.2)).1
  · exact h.1
  · exact h.2

theorem fromSeam_mem_W (i : Fin 3) {w : B} (hw : |w.1| < width) :
    fromSeam i w ∈ W ↔ -width < bd w.1 w.2 ∧ -width < bd w.1 (-w.2) := by
  rw [abs_lt] at hw
  rw [← fromSeam_mem_collaredHexagon i hw.2]
  refine ⟨fun h => h.1, fun h => ⟨h, fun j => ?_⟩⟩
  by_cases hj : j = i
  · rw [hj, toSeam_fromSeam]
    exact hw.1
  · apply neg_width_lt.trans
    exact (toSeam_apart h.1 (by rw [toSeam_fromSeam]; exact hw.2)).2 j hj

theorem disjoint_edge {i j : Fin 3} (hij : i ≠ j) : Disjoint (edge i) (edge j) := by
  rw [Set.disjoint_left]
  intro a hi hj
  have hd := a.coordinate_mem.1.1
  have hi' : (toSeam i a.coordinate).1 < width :=
    lt_of_eq_of_lt ((toSeam_zero i hd).mpr hi) width_pos
  exact ((toSeam_zero j hd).mpr hj).not_gt <| width_pos.trans ((toSeam_apart hd hi').2 j hij.symm)

-- In an edge strip only the corresponding half inequality is active.
theorem mem_half_iff_strip (hx : x ∈ W) (hi : (toSeam i x).1 < width) :
    x ∈ half ↔ 0 ≤ (toSeam i x).1 := by
  rw [mem_half_iff hx.1]
  refine ⟨fun h => h _, fun h j => ?_⟩
  by_cases hj : j = i
  · rwa [hj]
  · exact (width_pos.trans ((toSeam_apart (W_subset_D hx) hi).2 j hj)).le

theorem strip_unique (hx : x ∈ D) (hi : (toSeam i x).1 < width) (hj : (toSeam j x).1 < width) :
    i = j := by
  by_contra hij
  exact asymm hi ((toSeam_apart hx hj).2 i hij)

/-! ## Reflection in edge strips -/

theorem reflect_mem_W {i : Fin 3} {x : B} (hx : x ∈ W) (hi : (toSeam i x).1 < width) :
    reflect i x ∈ W := by
  have hw := abs_lt.mpr ⟨hx.2 i, hi⟩
  unfold reflect
  rw [fromSeam_mem_W i (by simpa using hw)]
  have h : fromSeam i (toSeam i x) ∈ W := by rwa [fromSeam_toSeam i (W_subset_D hx)]
  rw [fromSeam_mem_W i hw] at h
  simpa only [bd_neg] using h

theorem reflect_strip (i : Fin 3) (hx : x ∈ W) : (toSeam i (reflect i x)).1 < width := by
  rw [reflect, toSeam_fromSeam]
  exact neg_lt.mp (hx.2 i)

theorem reflect_mem_half {i : Fin 3} {x : B} (hx : x ∈ W) (hi : (toSeam i x).1 ≤ 0) :
    reflect i x ∈ half := by
  have hr := reflect_mem_W hx (hi.trans_lt width_pos)
  rw [mem_half_iff_strip hr (reflect_strip i hx), reflect, toSeam_fromSeam]
  exact neg_nonneg.mpr hi

theorem reflect_eq (hx : x ∈ D) (hi : (toSeam i x).1 = 0) : reflect i x = x := by
  rw [reflect, show -(toSeam i x).1 = (toSeam i x).1 by rw [hi, neg_zero], Prod.mk.eta, fromSeam_toSeam i hx]

theorem overEdge_spec (hx : x ∈ W) (hb : x ∉ half) :
    (toSeam (overEdge x) x).1 < 0 := by
  rw [← not_le, toSeam_nonneg _ (W_subset_D hx), not_le]
  apply Classical.epsilon_spec (p := fun i => q i x < -1)
  by_contra! h
  exact hb ⟨hx.1, h⟩

theorem panel_over_eq (b : Bool) (hx : x ∈ W) (hi : (toSeam i x).1 ≤ 0) :
    panel b x = panel (!b) (reflect i x) := by
  have hd := W_subset_D hx
  by_cases hb : x ∈ half
  · have hz := le_antisymm hi ((mem_half_iff hx.1).1 hb i)
    rw [reflect_eq hd hz, panel_eq_panel_half _ _ hb hb]
    exact ⟨rfl, Or.inr ⟨i, (toSeam_zero i hd).mp hz⟩⟩
  · have he := strip_unique hd ((overEdge_spec hx hb).trans width_pos) (hi.trans_lt width_pos)
    rw [panel_def, ite_eq_right hb, he, panel_def, ite_eq_left (reflect_mem_half hx hi)]

theorem panel_reflect (b : Bool) {i : Fin 3} {x : B} (hx : x ∈ W) (hi : (toSeam i x).1 < width) :
    panel b (reflect i x) = panel (!b) x := by
  rcases le_total (toSeam i x).1 0 with hn | hp
  · rw [panel_over_eq (!b) hx hn, Bool.not_not]
  · have hr : (toSeam i (reflect i x)).1 ≤ 0 := by
      rw [reflect, toSeam_fromSeam]; exact neg_nonpos.mpr hp
    rw [panel_over_eq b (reflect_mem_W hx hi) hr, reflect_reflect i (W_subset_D hx)]

theorem pt_panel_over (b : Bool) (hx : x ∈ W) (hi : (toSeam i x).1 ≤ 0) :
    (panel b x).coordinate = reflect i x := by
  rw [panel_over_eq b hx hi, pt_panel _ (reflect_mem_half hx hi)]

theorem toSeam_panel (b : Bool) {x : B} (hx : x ∈ W) {i : Fin 3} (hi : (toSeam i x).1 < width) :
    toSeam i (panel b x).coordinate = (|(toSeam i x).1|, (toSeam i x).2) := by
  rcases le_total (toSeam i x).1 0 with hn | hp
  · rw [pt_panel_over b hx hn, reflect, toSeam_fromSeam, abs_of_nonpos hn]
  · rw [pt_panel b ((mem_half_iff_strip hx hi).mpr hp), abs_of_nonneg hp]

theorem strip_pt_iff (b : Bool) (hx : x ∈ W) (i : Fin 3) :
    (toSeam i (panel b x).coordinate).1 < width ↔ (toSeam i x).1 < width := by
  have H (j : Fin 3) (hj : (toSeam j x).1 < width) : (toSeam j (panel b x).coordinate).1 < width := by
    rw [toSeam_panel b hx hj]
    exact abs_lt.mpr ⟨hx.2 j, hj⟩
  refine ⟨fun hi => ?_, H i⟩
  by_cases hb : x ∈ half
  · rwa [pt_panel b hb] at hi
  · have he := (overEdge_spec hx hb).trans width_pos
    rw [strip_unique (panel b x).coordinate_mem.1.1 hi (H _ he)]
    exact he

theorem panel_edge_iff (b : Bool) {x : B} (hx : x ∈ W) (i : Fin 3) :
    panel b x ∈ edge i ↔ q i x = -1 := by
  show q i _ = -1 ↔ _
  rw [← toSeam_zero i (panel b x).coordinate_mem.1.1, ← toSeam_zero i (W_subset_D hx)]
  by_cases hi : (toSeam i x).1 < width
  · rw [toSeam_panel b hx hi]; exact abs_eq_zero
  · exact iff_of_false
      (fun he => hi ((strip_pt_iff b hx i).mp (he.trans_lt width_pos)))
      (fun he => hi (he.trans_lt width_pos))

theorem panel_side_other_iff (b : Bool) {x : B} (hx : x ∈ W) :
    panel b x ∈ side (!b) ↔ ∃ i, (toSeam i x).1 ≤ 0 := by
  constructor
  · intro ha
    by_cases hb : x ∈ half
    · obtain ⟨i, hi⟩ := (side_other (panel_mem_side b hb)).mp ha
      exact ⟨i, ((toSeam_zero i (W_subset_D hx)).mpr ((panel_edge_iff b hx i).mp hi)).le⟩
    · exact ⟨_, (overEdge_spec hx hb).le⟩
  · rintro ⟨i, hi⟩
    rw [panel_over_eq b hx hi]
    exact panel_mem_side _ (reflect_mem_half hx hi)

theorem panel_side_iff (b : Bool) {x : B} (hx : x ∈ W) :
    panel b x ∈ side b ↔ x ∈ half := by
  refine ⟨fun ha => ?_, panel_mem_side b⟩
  by_contra hb
  obtain ⟨i, hi⟩ :=
    (side_other ha).mp ((panel_side_other_iff b hx).mpr ⟨_, (overEdge_spec hx hb).le⟩)
  have hz := (toSeam_zero i (W_subset_D hx)).mpr ((panel_edge_iff b hx i).mp hi)
  exact hb ((mem_half_iff_strip hx (hz.trans_lt width_pos)).mpr hz.ge)

/-! ## Injectivity and overlap -/

theorem injOn_panel (b : Bool) : InjOn (panel b) W := by
  intro x hx y hy he
  have he' := congrArg coordinate he
  have heh : x ∈ half ↔ y ∈ half := by
    rw [← panel_side_iff b hx, ← panel_side_iff b hy, he]
  by_cases hb : x ∈ half
  · rwa [pt_panel b hb, pt_panel b (heh.mp hb)] at he'
  let i := overEdge x
  have hi : (toSeam i x).1 < 0 := overEdge_spec hx hb
  have hi' : (toSeam i y).1 < width := by
    rw [← strip_pt_iff b hy i, ← he, strip_pt_iff b hx i]
    exact hi.trans width_pos
  have hneg : (toSeam i y).1 < 0 :=
    lt_of_not_ge fun hp => hb (heh.mpr ((mem_half_iff_strip hy hi').mpr hp))
  rw [pt_panel_over b hx hi.le, pt_panel_over b hy hneg.le] at he'
  simpa only [reflect_reflect i (W_subset_D hx), reflect_reflect i (W_subset_D hy)] using
    congrArg (reflect i) he'

theorem panel_overlap {b c : Bool} (hbc : b ≠ c) {x y : B} (hx : x ∈ W) (hy : y ∈ W)
    (he : panel b x = panel c y) :
    ∃ i, (toSeam i x).1 < width ∧ y = reflect i x := by
  have hn : b = (!c) := by revert hbc; cases b <;> cases c <;> decide
  obtain ⟨i, hi⟩ : ∃ i, (toSeam i x).1 < width := by
    by_cases hb : x ∈ half
    · have hyb : panel c y ∈ side (!c) := by rw [← he, ← hn]; exact panel_mem_side b hb
      obtain ⟨i, hi⟩ := (panel_side_other_iff c hy).mp hyb
      use i
      rw [← strip_pt_iff b hx i, he, strip_pt_iff c hy i]
      exact hi.trans_lt width_pos
    · exact ⟨_, (overEdge_spec hx hb).trans width_pos⟩
  refine ⟨i, hi, injOn_panel c hy (reflect_mem_W hx hi) ?_⟩
  rw [panel_reflect c hx hi, ← hn, he]

/-! ## Compact core in panel coordinates -/

theorem mem_core_iff {a : Pants} : a ∈ core ↔ ∀ i, q i a.coordinate ≤ 1 := by
  show (∀ i, |q i a.coordinate| ≤ 1) ↔ _
  exact forall_congr' fun i => abs_le.trans (and_iff_right (a.coordinate_mem.2 i))

theorem toCuff_panel (b : Bool) {x : B} (hx : x ∈ W) (i : Fin 3) :
    (toCuff i (panel b x).coordinate).1 = (toCuff i x).1 ∨
      width < (toCuff i (panel b x).coordinate).1 ∧ width < (toCuff i x).1 := by
  by_cases hb : x ∈ half
  · left; rw [pt_panel b hb]
  let j := overEdge x
  have hj : (toSeam j x).1 < 0 := overEdge_spec hx hb
  rw [pt_panel_over b hx hj.le]
  rcases trichotomy j i with rfl | rfl | rfl
  · exact Or.inr ⟨(toSeam_apart (reflect_mem_D _ _) (reflect_strip j hx)).1,
      (toSeam_apart (W_subset_D hx) (hj.trans width_pos)).1⟩
  · left
    rw [← fromSeam_toSeam j (W_subset_D hx), reflect_fromSeam, toCuff_fromSeam_next, toCuff_fromSeam_next, bd_neg]
  · left
    rw [← fromSeam_toSeam j (W_subset_D hx), reflect_fromSeam, toCuff_fromSeam_prev, toCuff_fromSeam_prev, bd_neg]

theorem panel_core_iff (b : Bool) {x : B} (hx : x ∈ W) :
    panel b x ∈ core ↔ ∀ i, q i x ≤ 1 := by
  rw [mem_core_iff]
  refine forall_congr' fun i => ?_
  rw [← toCuff_nonneg i (panel b x).coordinate_mem.1.1, ← toCuff_nonneg i (W_subset_D hx)]
  rcases toCuff_panel b hx i with h | h
  · rw [h]
  · exact iff_of_true (width_pos.trans h.1).le (width_pos.trans h.2).le

theorem image_hex (b : Bool) : panel b '' hex = side b ∩ core := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨panel_mem_side b (hex_subset_half hx), ?_⟩
    show (panel b x).coordinate ∈ hex
    rwa [pt_panel b (hex_subset_half hx)]
  · exact fun h => ⟨_, h.2, panel_pt h.1⟩

/-! ## AlgebraicTopology symmetries -/

theorem sym_mem_W (σ : Equiv.Perm (Fin 3)) (x : B) : sym σ x ∈ W ↔ x ∈ W := by
  change _ ∧ _ ↔ _ ∧ _
  rw [sym_mem_collaredHexagon, ← σ.forall_congr_right]
  simp only [toSeam_sym]

theorem symm_panel_half (σ : Equiv.Perm (Fin 3)) (f b : Bool) (hx : x ∈ half) :
    symm σ f (panel b x) = panel (xor f b) (sym σ x) := by
  let c := Classical.choose (panel b x).foldHeight_mem
  have hc : panel b x ∈ side c := Classical.choose_spec (panel b x).foldHeight_mem
  have he : panel c x = panel b x := by simpa only [pt_panel b hx] using panel_pt hc
  rw [symm_def]
  change panel (xor f c) _ = _
  rw [pt_panel b hx]
  have hx' := (sym_mem_half σ _).mpr hx
  refine (panel_eq_panel_half (xor f c) _ hx' hx').mpr ⟨rfl, ?_⟩
  rcases ((panel_eq_panel_half _ _ hx hx).mp he).2 with h | ⟨i, hi⟩
  · left; rw [h]
  · exact Or.inr ⟨σ i, (q_sym σ i x).trans hi⟩

theorem symm_panel (σ : Equiv.Perm (Fin 3)) (f b : Bool) {x : B} (hx : x ∈ W) :
    symm σ f (panel b x) = panel (xor f b) (sym σ x) := by
  by_cases hb : x ∈ half
  · exact symm_panel_half σ f b hb
  let i := overEdge x
  have hi : (toSeam i x).1 ≤ 0 := (overEdge_spec hx hb).le
  have hj : (toSeam (σ i) (sym σ x)).1 < width := by rw [toSeam_sym]; exact hi.trans_lt width_pos
  rw [panel_over_eq b hx hi, symm_panel_half σ f (!b) (reflect_mem_half hx hi),
    sym_reflect, panel_reflect _ ((sym_mem_W σ x).mpr hx) hj, Bool.xor_not, Bool.not_not]

theorem pt_symm (σ : Equiv.Perm (Fin 3)) (f : Bool) (a : Pants) :
    (symm σ f a).coordinate = sym σ a.coordinate := by rw [symm_def, pt_panel _ ((sym_mem_half σ _).mpr a.coordinate_mem)]

theorem symm_id (a : Pants) : symm 1 false a = a := by
  obtain ⟨b, x, hx, rfl⟩ := exists_panel a
  have he : sym 1 x = x := q_ext (fun i => q_sym 1 i x)
  rw [symm_panel_half _ _ _ hx, Bool.false_xor, he]

theorem symm_comp (σ σ' : Equiv.Perm (Fin 3)) (f f' : Bool) (a : Pants) :
    symm σ f (symm σ' f' a) = symm (σ * σ') (xor f f') a := by
  obtain ⟨b, x, hx, rfl⟩ := exists_panel a
  have he : sym σ (sym σ' x) = sym (σ * σ') x := by
    apply q_ext
    intro i
    obtain ⟨i, rfl⟩ := (σ * σ').surjective i
    rw [q_sym, Equiv.Perm.mul_apply, q_sym, q_sym]
  rw [symm_panel_half σ' _ _ hx, symm_panel_half _ _ _ ((sym_mem_half σ' _).mpr hx),
    symm_panel_half _ _ _ hx, Bool.xor_assoc, he]

theorem symm_left (σ : Equiv.Perm (Fin 3)) (f : Bool) (a : Pants) :
    symm σ.symm f (symm σ f a) = a := by
  rw [symm_comp, Bool.xor_self, show σ.symm * σ = 1 from inv_mul_cancel _, symm_id]

theorem symm_right (σ : Equiv.Perm (Fin 3)) (f : Bool) (a : Pants) :
    symm σ f (symm σ.symm f a) = a := symm_left σ.symm f a

theorem symm_side (σ : Equiv.Perm (Fin 3)) (f : Bool) (ha : a ∈ side b) :
    symm σ f a ∈ side (xor f b) := by
  rw [← panel_pt ha, symm_panel_half _ _ _ a.coordinate_mem]
  exact panel_mem_side _ ((sym_mem_half σ _).mpr a.coordinate_mem)

theorem symm_mem_side (σ : Equiv.Perm (Fin 3)) (f b : Bool) (a : Pants) :
    symm σ f a ∈ side (xor f b) ↔ a ∈ side b := by
  refine ⟨fun ha => ?_, symm_side σ f⟩
  have h := symm_side σ.symm f ha
  rwa [symm_left, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at h

theorem symm_mem_edge (σ : Equiv.Perm (Fin 3)) (f : Bool) (i : Fin 3) (a : Pants) :
    symm σ f a ∈ edge (σ i) ↔ a ∈ edge i := by
  change q _ _ = _ ↔ q _ _ = _
  rw [pt_symm, q_sym]

theorem symm_mem_core (σ : Equiv.Perm (Fin 3)) (f : Bool) (a : Pants) :
    symm σ f a ∈ core ↔ a ∈ core := by
  change _ ∈ hex ↔ _ ∈ hex
  rw [pt_symm, sym_mem_hex]

end Yamabe.Surgery.Pants.SurfaceTopology

end

end OAI
