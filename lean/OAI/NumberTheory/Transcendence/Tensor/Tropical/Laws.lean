module

public import OAI.NumberTheory.Transcendence.Tensor.Tropical.Trajectory
public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice

import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-!
# Wire laws for tropical tensor prices

* A price evaluates on wires of given endpoints proportionally to log dimension.
* Prices in strict mode induce `LogPrice`. We prove an ordinary sum inequality
  charging for sharing the index along a star of wires. This uses word types
  (subexponential count) and baskets.
* In either mode there results a family of wire metrics for the metric geometry
  interface. For Kirszbraun we give the additional constraint of extending
  any fixed price.

We rely on `WireGeometry` results as explicit assembly hypotheses as needed.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open WireGeometry Filter

variable {S S' X Y I : Type} {m : Mode}

/-! ### Wire prices -/

/-- The price of a binary wire. -/
def distOf (v : Traj S m → ℝ) : Distance S := fun a b =>
  v (ray m (Raw.edge a b (Fin 2)).obj)

variable {v : Traj S m → ℝ}

lemma distOf_pull (f : S' → S) :
    distOf (fun x => v (Traj.map f x)) = (distOf v : Distance S).pull f := by
  funext a b
  dsimp only [distOf, Distance.pull]
  rw [map_ray (Raw.edge_allowed a b), ← Raw.map_obj, Raw.map_edge]

lemma bits_fin_two : bits (Fin 2) = 1 := by norm_num [bits_eq]

lemma bits_le_bits [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
    bits X ≤ bits Y ↔ Fintype.card X ≤ Fintype.card Y := by
  rw [bits_le_iff, rpow_bits, Nat.cast_le]

lemma Tx.edge_mono [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (h : bits X ≤ bits Y) :
    Tx (ray m (Raw.edge a b X).obj) (ray m (Raw.edge a b Y).obj) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (bits_le_bits.mp h)
  apply Tx.ray_res (Raw.edge_allowed _ _) (Raw.edge_allowed _ _)
  have hf : (Layout.wire a b X).Local (.wire a b Y) (fun p => (e p.1, e p.2)) :=
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩
  have eq : (fun p => wire Y ℂ (e p.1, e p.2)) = wire X ℂ :=
    funext fun _ => if_congr e.injective.eq_iff rfl rfl
  change (Layout.wire a b Y).Res (wire Y ℂ) (.wire a b X) (wire X ℂ)
  exact eq ▸ Layout.res_pull (wire Y ℂ) hf

lemma IsPrice.edge_compare (hv : IsPrice Tx v)
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (n k : ℕ) (h : n * bits X ≤ k * bits Y) :
    n * v (ray m (Raw.edge a b X).obj) ≤ k * v (ray m (Raw.edge a b Y).obj) := by
  simp only [← hv.pow, ← ray_pow (Raw.edge_allowed a b), Raw.edge_pow]
  exact hv.mono (.edge_mono _ _ (by simpa only [bits_fun, Nat.card_fin]))

variable [Fintype S] [Nonempty S]

lemma IsPrice.edge (hv : IsPrice Tx v) (a b : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.edge a b X).obj) = distOf v a b * bits X := by
  unfold distOf
  rw [mul_comm]
  apply le_antisymm <;> apply le_of_amortized (v (ray m (Raw.edge a b (Fin 2)).obj)) <;>
    intro n hn
  · refine (hv.edge_compare a b n ⌈n * bits X⌉₊ (Y := Fin 2) ?_).trans ?_
    · rw [bits_fin_two, mul_one]
      exact Nat.le_ceil _
    rw [← mul_assoc, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))).le
      (hv.nonneg tx_compatible _)
  · rw [← mul_assoc]
    refine le_trans ?_ (add_le_add_left (hv.edge_compare a b ⌊n * bits X⌋₊ n
      (X := Fin 2) (by
        rw [bits_fin_two, mul_one]
        exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _)))) _)
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (hv.nonneg tx_compatible _)

lemma IsPrice.star_price (hv : IsPrice Tx v) (a : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.star a X).obj) = (∑ b, distOf v a b) * bits X := by
  rw [Raw.star_obj, ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge, Finset.sum_mul]

/-! ### Ordinary sums -/

lemma card_small_of_rate (d n : ℕ) (hd : 0 < d) (hn : 2 * d ≤ n) (X : Type) [Fintype X]
    (h : (Fintype.card X : ℝ) ≤ (2:ℝ) ^ ((2 * d : ℝ)⁻¹ * n)) : Nat.card X ≤ 2 ^ (n / d) := by
  rw [Nat.card_eq_fintype_card, ← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast]
  refine h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [inv_mul_le_iff₀ (by positivity)]
  norm_cast
  rw [mul_assoc]
  have := Nat.div_add_mod n d
  have := Nat.mod_lt n hd
  omega

omit [Nonempty S] in
/-- Sum labels differing by permutations or more generally layout isomorphisms.
The representative index i need not satisfy P; P may even be empty. -/
lemma Realizes.sum_mux (a : S)
    [Finite X] (L : Layout S X) [Fintype I] [Nonempty I]
    (U : I → X → ℂ) (hU : ∀ i, U i ≠ 0)
    (P : I → Prop) [DecidablePred P] (i : I)
    (h : ∀ j, P j →
     (Raw.of L _ (hU i)).obj = (Raw.of L _ (hU j)).obj) :
    Realizes ((Raw.of L _ (hU i)).prod (Raw.star a I)) L 0
      (fun x => ∑ j, if P j then U j x else 0) := by
  classical
  let := Fintype.ofFinite X
  have hex (j) : ∃ e : X ≃ X, L.Local L e ∧ (P j → ∀ x, U i x = U j (e x)) := by
    by_cases hj : P j
    · obtain ⟨e, hl, he⟩ := Raw.obj_eq.mp (h _ hj)
      exact ⟨e, hl, fun _ => he⟩
    exact ⟨Equiv.refl _, L.local_id, fun g => (hj g).elim⟩
  choose e hl he using hex
  refine (mux a _ hl (fun j => if P j then 1 else 0) (by intro; split <;> simp)).congr ?_
  intro x
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : P j
  · rw [Finset.sum_eq_single ((e j).symm x)]
    · simpa only [Equiv.apply_symm_apply, hj, ite_true, mul_one, eq_self_iff_true] using
        he j hj ((e j).symm x)
    · intro b _ hb
      apply ite_eq_right
      intro hb'
      exact hb ((e j).injective (hb'.trans ((e j).apply_symm_apply x).symm))
    · simp
  · simp [hj]

def summands [Finite X] (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0) :
    Basket S .strict I where
  letter i := (Raw.of L _ (hT i)).obj
  allowed _ := Obj.allowed_strict _
  weight _ := 1
  pos _ := one_pos

omit [Nonempty S] in
lemma Tx.ordinary_sum [Finite X] [Fintype I] [Nonempty I]
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) (a : S) :
    Tx (ray .strict (Raw.of L _ hs).obj)
      ((summands L T hT).traj * ray .strict (Raw.star a I).obj) := by
  classical
  intro p d hd
  refine ⟨0, ?_⟩
  have hpos : 0 < (2 * (d:ℝ))⁻¹ := by positivity
  filter_upwards [eventually_ge_atTop (2 * d), eventually_bits_types I hpos] with n hn hbits
  rw [zero_mul, ray_atN (Obj.allowed_strict _), ← Raw.power_obj]
  apply Play.singleton
  let r i := Raw.of L _ (hT i)
  let R (f : Fin n → I) := Raw.pi (fun j => r (f j))
  let U (f : Fin n → I) : (Fin n → X) → ℂ := (R f).val
  refine ⟨I → Fin (n + 1), inferInstance,
    (fun c x => ∑ f, if wordType f = c then U f x else 0),
    card_small_of_rate d n hd hn _ ((bits_le_iff _ _).mp hbits), fun c => ?_, ?_⟩

  · let f := Classical.epsilon (fun f => wordType f = c)
    refine ⟨(R f).prod (Raw.star a (Fin n → I)), ?_, Realizes.sum_mux a (L.pow n) U
      (fun g => (R g).ne_zero) (fun g => wordType g = c) f ?_⟩
    · rw [Raw.prod_obj, Traj.mul_atN, ray_atN (Obj.allowed_strict _), Raw.star_pow]
      refine Set.mul_mem_mul ?_ (Set.mem_singleton _)
      unfold R
      rw [Raw.pi_obj]
      apply (summands L T hT).menu_mono _ ((summands L T hT).word_mem Finset.univ f)
      simp [summands]
    · intro g hg
      have hf : wordType f = c := Classical.epsilon_spec (p := fun f => wordType f = c) ⟨g, hg⟩
      obtain ⟨e, he⟩ := perm_of_wordType_eq (hf.trans hg.symm)
      change (R f).obj = (R g).obj
      simp only [R, Raw.pi_obj]
      exact Fintype.prod_equiv e _ _ (fun j => by rw [he])
  · intro x
    change ∏ j, (∑ i, T i) (x j) = _
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq]
    exact Fintype.prod_sum _

def charge (v : Traj S m → ℝ) : ℝ :=
  ∑ b, distOf v (Classical.arbitrary S) b

lemma IsPrice.charge_nonneg (hv : IsPrice Tx v) : 0 ≤ charge v :=
  Finset.sum_nonneg (fun _ _ => hv.nonneg tx_compatible _)

section Strict

variable {w : Traj S .strict → ℝ}

open Classical in
def valOf (w : Traj S .strict → ℝ) [Finite X] (L : Layout S X) (T : X → ℂ) : ℝ :=
  if h : T ≠ 0 then w (ray .strict (Raw.of L T h).obj) else 0

omit [Fintype S] [Nonempty S] in
lemma valOf_ne [Finite X] (L : Layout S X) {T : X → ℂ} (h : T ≠ 0) :
    valOf w L T = w (ray .strict (Raw.of L T h).obj) :=
  dite_eq_left h

omit [Fintype S] [Nonempty S] in
lemma valOf_raw (r : Raw S) :
    valOf w r.lay r.val = w (ray .strict r.obj) :=
  valOf_ne _ r.ne_zero

lemma IsPrice.sum_nonzero [Finite X] [Fintype I] [Nonempty I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) {p : ℝ}
    (h : ∀ i, valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * bits I := by
  simp only [valOf_ne _ (hT _)] at h
  rw [valOf_ne _ hs]
  refine (hw.mono (.ordinary_sum L T hT hs (Classical.arbitrary _))).trans ?_
  rw [hw.mul, hw.star_price]

  refine add_le_add ((summands L T hT).price_le hw ?_ ?_) le_rfl
  · exact (hw.nonneg tx_compatible _).trans (h (Classical.arbitrary I))
  · intro i
    change _ ≤ 1 * p
    rw [one_mul]
    exact h i

lemma IsPrice.sum_val [Finite X] [Fintype I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hs : ∑ i, T i ≠ 0) {p e : ℝ}
    (hc : (Fintype.card I : ℝ) ≤ (2:ℝ) ^ e)
    (h : ∀ i, T i ≠ 0 → valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * e := by
  classical
  let J := {i // T i ≠ 0}
  have eq : ∑ i : J, T i = ∑ i, T i :=
    Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun i hi => not_not.mp (fun g => hi ⟨⟨i, g⟩, rfl⟩)) (fun _ => rfl)
  rw [← eq] at hs ⊢
  have : Nonempty J := not_isEmpty_iff.mp (fun _ => hs (Fintype.sum_empty _))
  refine (hw.sum_nonzero L _ (fun i => i.property) hs
    (fun i => h i i.property)).trans (add_le_add_right ?_ _)
  refine mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr ?_) hw.charge_nonneg
  exact (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hc

omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_res [Finite X] [Finite Y]
    {L : Layout S X} {T} {M : Layout S Y} {U}
    (hw : IsPrice Tx w) (hU : U ≠ 0) (h : L.Res T M U) :
    valOf w M U ≤ valOf w L T := by
  have hT : T ≠ 0 := by
    rintro rfl
    obtain ⟨F, _, he⟩ := h
    exact hU (funext (fun y => by simp [he]))
  rw [valOf_ne _ hU, valOf_ne _ hT]
  exact hw.mono (.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _) h)

omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_pow [Finite X] (hw : IsPrice Tx w)
    (L : Layout S X) {T : X → ℂ} (hT : T ≠ 0) (n : ℕ) :
    valOf w (L.pow n) (tpow T n) = n * valOf w L T :=
  (valOf_raw ((Raw.of L T hT).power n)).trans (by
    rw [Raw.power_obj, ray_pow (Obj.allowed_strict _), hw.pow, valOf_ne _ hT])

def logPrice (hw : IsPrice Tx w) : LogPrice S where
  val := valOf w
  d := distOf w
  penalty := charge w
  penalty_nonneg := hw.charge_nonneg
  restriction := hw.val_res
  prod L M _ _ hT hU :=
    (valOf_raw ((Raw.of L _ hT).prod (Raw.of M _ hU))).trans (by
      rw [Raw.prod_obj, ray_mul (Obj.allowed_strict _) (Obj.allowed_strict _), hw.mul,
        valOf_ne _ hT, valOf_ne _ hU])
  pow := hw.val_pow
  wire a b X _ _ := (valOf_raw (Raw.edge a b X)).trans (hw.edge a b X)
  add L T U hT hU h := by
    let V (i : Bool) := if i then T else U
    have hv : ∀ i, V i ≠ 0 := by
      rintro (_|_)
      · exact hU
      · exact hT
    have he : ∑ i, V i = T + U := by simp [V]
    rw [← he] at h ⊢
    rw [← mul_one (charge _), ← bits_bool]
    apply hw.sum_nonzero L V hv h
    rintro (_|_)
    · exact le_max_right _ _
    · exact le_max_left _ _

end Strict

/-! ### The family for metric geometry -/

lemma IsPrice.wireLaws [PriceGeometry] (hv : IsPrice Tx v) : WireLaws (distOf v) := by
  cases m with
  | strict => exact PriceGeometry.laws (logPrice hv)
  | mod =>
    obtain ⟨w, hw, he⟩ := hv.extend_strict
    have eq : distOf v = distOf w := by
      funext a b
      dsimp only [distOf]
      rw [← he, lift_ray (Raw.edge_allowed a b)]
    rw [eq]
    exact PriceGeometry.laws (logPrice hw)

lemma closed_distOf (P : (Traj S m → ℝ) → Prop) (hP : IsClosed {v|P v}) :
    IsClosed {d | ∃ v, IsPrice Tx v ∧ P v ∧ distOf v = d} := by
  refine isClosed_of_closure_subset fun d hd => ?_
  let a := Classical.arbitrary S
  let g (d : Distance S) := ∑ b, d a b
  let R := g d + 1
  have ho : IsOpen {d' | g d' < R} :=
    isOpen_lt (continuous_finsetSum _ fun b _ => (continuous_apply b).comp
      (continuous_apply a)) continuous_const
  let K := {v | IsPrice Tx v ∧ v (ray m (Raw.star a (Fin 2)).obj) ≤ R} ∩ {v | P v}
  have hk : IsCompact K := (tx_compatible.isCompact_price (star_unit a) R).inter_right hP
  have hc : IsClosed (distOf '' K) := (hk.image (continuous_pi fun _ =>
    continuous_pi fun _ => continuous_apply _)).isClosed
  have hi : d ∈ distOf '' K := by
    refine closure_minimal ?_ hc (ho.inter_closure ⟨lt_add_one (g d), hd⟩)
    rintro _ ⟨h, v, hv, hp, rfl⟩
    refine ⟨v, ⟨⟨hv, ?_⟩, hp⟩, rfl⟩
    rw [hv.star_price, bits_fin_two, mul_one]
    exact le_of_lt h
  obtain ⟨v, ⟨⟨hv, _⟩, hp⟩, eq⟩ := hi
  exact ⟨v, hv, hp, eq⟩

section Geometry
variable [PriceGeometry]

lemma IsPrice.insert (hv : IsPrice Tx v) (a b : S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map some x) = v x) ∧
      (distOf w).pull some = distOf v ∧ Between (distOf w) (some a) (some b) none t := by
  obtain ⟨w, hw, he, h⟩ := hv.site_extend some (fun x => x.getD a) (fun x => x.getD b)
    rfl rfl ht
  have eq : (distOf w).pull some = distOf v := by rw [← distOf_pull, funext he]
  refine ⟨w, hw, he, eq, ?_⟩
  have hd (x y) : distOf w x y ≤
      (1-t) * distOf v (x.getD a) (y.getD a) + t * distOf v (x.getD b) (y.getD b) := by
    apply (h _).trans
    rw [map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge,
      map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge]
    exact le_rfl
  have l := hd (some a) none
  have r := hd none (some b)
  simp only [Option.getD_some, Option.getD_none, hv.wireLaws.self, mul_zero,
    add_zero, zero_add] at l r
  have he' : distOf v a b = distOf w (some a) (some b) := congrFun (congrFun eq.symm a) b
  rw [he'] at l r
  have tri := hw.wireLaws.triangle (some a) none (some b)
  constructor <;> linarith only [l, r, tri]

def wireFamily (m : Mode) : Family where
  good {S} _ _ d := ∃ v : Traj S m → ℝ, IsPrice Tx v ∧ distOf v = d
  closed S _ _ := by
    simpa only [true_and] using closed_distOf
      (fun _ : Traj S m → ℝ => True) isClosed_univ
  pull := by
    rintro _ _ _ _ _ _ _ ⟨v, hv, rfl⟩ f
    exact ⟨_, hv.comap f, distOf_pull f⟩
  smul := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ _ hs
    exact ⟨_, hv.scale hs.le, rfl⟩
  insert := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ a b _ ht
    obtain ⟨w, hw, _, he, hb⟩ := hv.insert a b ht
    exact ⟨_, ⟨w, hw, rfl⟩, he, hb⟩
  laws := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩
    exact hv.wireLaws

def pin (v : Traj S m → ℝ) : Constraint (wireFamily m) S where
  holds f d := ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧ distOf w = d
  closed f := closed_distOf (fun w => ∀ x, w (Traj.map f x) = v x) (by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun x => isClosed_eq (continuous_apply _) continuous_const))
  good := by
    rintro _ _ _ _ _ ⟨w, hw, _, rfl⟩
    exact ⟨w, hw, rfl⟩
  pull := by
    rintro _ _ _ _ _ _ _ f _ ⟨w, hw, he, rfl⟩
    exact ⟨_, hw.comap f, (fun x => by rw [Traj.map_map, he]), distOf_pull f⟩
  insert := by
    rintro _ _ _ _ _ ⟨w, hw, he, rfl⟩ a b _ ht
    obtain ⟨w', hw', he', hr, hb⟩ := hw.insert a b ht
    exact ⟨_, ⟨w', hw', (fun x => by rw [← Traj.map_map, he', he]), rfl⟩, hr, hb⟩

variable [MetricResults]

lemma IsPrice.extend_plane (hv : IsPrice Tx v) [Fintype S'] [Nonempty S']
    (f : S → S') (hf : Function.Injective f) (p : S' → Plane)
    {s : ℝ} (hs : 0 ≤ s) (hd : ∀ a b, distOf v a b ≤ s * dist (p (f a)) (p (f b))) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧
      ∀ a b, distOf w a b ≤ s * dist (p a) (p b) := by
  have h : (pin v).holds id (distOf v) := ⟨v, hv, (fun x => by rw [Traj.map_id]), rfl⟩
  obtain ⟨_, ⟨w, hw, he, rfl⟩, _, hg⟩ := MetricResults.extend _ (pin v) h f hf p hs hd
  exact ⟨w, hw, he, hg⟩

end Geometry

/-! ### Upper bounds from the synthetic predicate -/

abbrev Raw.wires (W : Wires S') : Raw S' :=
  .pi fun i => .edge (W.src i) (W.dst i) (W.alphabet i)

lemma Raw.wires_allowed (W : Wires S') : (Raw.wires W).obj.Allowed m := by
  rw [Raw.wires, Raw.pi_obj]
  exact Obj.allowed_prod _ (fun _ => Raw.edge_allowed _ _)

lemma IsPrice.wires_map (hv : IsPrice Tx v) (W : Wires S') (f : S' → S) :
    v (ray m ((Raw.wires W).map f).obj) =
      ∑ i, distOf v (f (W.src i)) (f (W.dst i)) * bits (W.alphabet i) := by
  rw [Raw.map_obj, Raw.wires, Raw.pi_obj, map_prod]
  simp only [← Raw.map_obj, Raw.map_edge]
  rw [ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge]

/-- A set of all the endpoints. -/
def endpoints (W : Wires S') : Set S' :=
  Set.range W.src ∪ Set.range W.dst

lemma endpoints_finite (W : Wires S') : (endpoints W).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

lemma src_mem (W : Wires S') (i) : W.src i ∈ endpoints W := .inl ⟨_, rfl⟩
lemma dst_mem (W : Wires S') (i) : W.dst i ∈ endpoints W := .inr ⟨_, rfl⟩

/-- Model a finite subset of sites by a finite type, with a retraction onto it. -/
lemma finite_sites (A : Set Plane) (h : A.Finite) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (q : J → Plane) (r : Plane → J),
      Function.Injective q ∧ ∀ x ∈ A, q (r x) = x := by
  let D := insert (0 : Plane) A
  let q : D → Plane := Subtype.val
  have : Nonempty D := ⟨⟨_, Set.mem_insert _ _⟩⟩
  obtain ⟨r, hr⟩ := (Subtype.val_injective (p := (· ∈ D))).hasLeftInverse
  exact ⟨D, (h.insert 0).fintype, inferInstance, q, r, Subtype.val_injective,
    fun x hx => congrArg q (hr ⟨x, Set.mem_insert_of_mem _ hx⟩)⟩

variable [PriceGeometry] [MetricResults] {w : Traj S .strict → ℝ} {p : S → Plane}
variable {s : ℝ} (hw : IsPrice Tx w) (hp : Function.Injective p) (hs : 0 ≤ s)
  (hd : ∀ a b, distOf w a b ≤ s * dist (p a) (p b))
include hw hp hs hd
variable [Finite X] {L : Layout S X} {T : X → ℂ} {c : ℝ}

/-- One wire network, possibly using sites outside the terminals.
Extend the price to all sites used, keeping the Lipschitz bound. -/
lemma IsPrice.val_supply (hT : T ≠ 0) (h : Supply (L.map p) T c) :
    valOf w L T ≤ s * c := by
  obtain ⟨W, hcost, hres⟩ := h
  obtain ⟨J, _, _, q, r, _, hr⟩ := finite_sites _ ((endpoints_finite W).union (Set.finite_range p))
  let f := r ∘ p
  have hf (x) : q (f x) = p x := hr _ (.inr ⟨_, rfl⟩)
  have hi : Function.Injective f :=
    fun _ _ g => hp (by rw [← hf, ← hf, g])
  obtain ⟨u, hu, he, hg⟩ := hw.extend_plane f hi q hs (by simp_rw [hf]; exact hd)
  have hx : Tx (ray .strict ((Raw.of L _ hT).map f).obj)
      (ray .strict ((Raw.wires W).map r).obj) := by
    apply Tx.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _)
    have hk := hres.map r
    rw [← Layout.map_comp] at hk
    exact hk
  rw [valOf_ne _ hT, ← he, map_ray (Obj.allowed_strict _), ← Raw.map_obj]
  refine (hu.mono hx).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hcost hs))
  rw [hu.wires_map, Wires.cost, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hg _ _).trans ?_) (bits_nonneg _)
  rw [hr _ (.inl (src_mem W i)), hr _ (.inl (dst_mem W i))]

theorem IsPrice.val_tp (hT : T ≠ 0) (h : TP (L.map p) T c) :
    valOf w L T ≤ s * c := by
  have step (ε : ℝ) (hε : 0 < ε) : valOf w L T ≤ s * (c+ε) + charge w * ε := by
    obtain ⟨n, ⟨I, _, U, hc, hU, he⟩, hn⟩ := ((h ε hε).and (eventually_gt_atTop 0)).exists
    have hne : ∑ i, U i ≠ 0 := he ▸ ((Raw.of L _ hT).power n).ne_zero
    rw [← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn), mul_comm,
      ← hw.val_pow L hT, he, add_mul, mul_assoc, mul_assoc]
    refine hw.sum_val (L.pow n) U hne hc (fun i hi => hw.val_supply hp hs hd hi ?_)
    rw [Layout.pow, Layout.map_pi]
    exact hU i
  refine le_of_amortized (s + charge w) (fun k hk => ?_)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine (mul_le_mul_of_nonneg_left (step _ (inv_pos.mpr hk')) hk'.le).trans ?_
  exact le_of_eq (by field_simp; ring)

end OAI.NumberTheory.Transcendence.Tensor.Tropical
