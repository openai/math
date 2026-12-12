module

public import OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatSpec
import OAI.NumberTheory.Transcendence.Tensor.Price.Width

/-! # Bounding flat prices by `TP`

Bridge to the flat-price premise in paper 1's two-gate sensor theorem;
see `FlatSpec`.

A binary wire controls each wire via powers. Exact supplies then
control all price values. Direct sums bound ordinary sums, hence short
sums of supplies. This gives TP upper bounds by taking powers while
keeping fixed the finite set for direct sums. Finally use sharing on
polygons around each label.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo

namespace FlatTest

open scoped Classical

variable (h : FlatTest) {X : Type} [Fintype X] [Nonempty X] {p : ℝ}

lemma power (L : Layout Plane X) (t) (n : ℕ) :
    h.ρ (L.pow n) (tpow t n) = h.ρ L t ^ n :=
  (h.prod _ _).trans (by simp)

lemma le_of_pow_eps {x : ℝ}
    (hx : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ x^n ≤ 2 ^ ((p+ε)*n)) :
    x ≤ 2 ^ p := by
  rcases le_or_gt x 0 with h|h
  · exact h.trans (by positivity)
  rw [← Real.logb_le_iff_le_rpow (by norm_num) h]
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨n, hn, hle⟩ := hx ε he
  rw [Real.logb_le_iff_le_rpow (by norm_num) h]
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at hle
  exact le_of_pow_le_pow_left₀ hn.ne' (by positivity) hle

lemma wire_pow_apply {Z : Type} {k : ℕ} (a : Fin k → Z × Z) :
    tpow (wire Z ℂ) k a =
      if Prod.fst ∘ a = Prod.snd ∘ a then 1 else 0 := by
  simp [wire, Finset.prod_boole, funext_iff]

lemma wire_res (x y : Plane) {n m : ℕ} (hm : bits X * n ≤ m) :
    ((Layout.wire x y Bool).pow m).Res (tpow (wire Bool ℂ) m)
      ((Layout.wire x y X).pow n) (tpow (wire X ℂ) n) := by
  obtain ⟨e⟩ : Nonempty ((Fin n → X) ↪ (Fin m → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    have hc := (bits_le_iff (Fin n → X) m).mp (by simpa [bits_fun, mul_comm] using hm)
    rw [Fintype.card_fun (α := Fin m), Fintype.card_bool, Fintype.card_fin]
    rw [Real.rpow_natCast] at hc
    exact_mod_cast hc
  let f (a : Fin n → X × X) (i : Fin m) :=
    (e (Prod.fst ∘ a) i, e (Prod.snd ∘ a) i)
  have hf : ((Layout.wire x y X).pow n).Local ((Layout.wire x y Bool).pow m) f :=
    fun _ _ _ ha i => ⟨
      fun t => congrFun (congrArg e (funext fun j => (ha j).1 t)) i,
      fun t => congrFun (congrArg e (funext fun j => (ha j).2 t)) i⟩
  have eq : tpow (wire X ℂ) n = fun a => tpow (wire Bool ℂ) m (f a) := by
    funext a
    simp only [wire_pow_apply]
    have eiff : Prod.fst ∘ f a = Prod.snd ∘ f a ↔ Prod.fst ∘ a = Prod.snd ∘ a :=
      e.injective.eq_iff
    simp only [eiff]
  rw [eq]
  exact Layout.res_pull _ hf

lemma wire_le (x y : Plane) :
    h.ρ (Layout.wire x y X) (wire X ℂ) ≤ 2 ^ (dist x y * bits X) := by
  apply le_of_pow_eps
  intro ε he
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x y / ε)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  refine ⟨n, by exact_mod_cast hn', ?_⟩
  rw [← h.power]
  refine (h.mono (wire_res x y (Nat.le_ceil _))).trans ?_
  rw [h.power, h.bit, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  refine (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one ?_).le dist_nonneg).trans ?_
  · exact mul_nonneg (bits_nonneg _) hn'.le
  · linarith [(div_lt_iff₀ he).mp hn]

lemma supply_le {L : Layout Plane X} {t} (hs : Supply L t p) : h.ρ L t ≤ 2 ^ p := by
  obtain ⟨W, hc, hr⟩ := hs
  refine (h.mono hr).trans (le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc))
  unfold Wires.layout Wires.tensor Wires.cost
  rw [h.prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2)]
  exact Finset.prod_le_prod₀ (fun _ _ => h.nonneg ..) (fun _ _ => h.wire_le ..)

omit [Nonempty X] in
lemma block_res (s : Finset Plane) (L : Layout Plane X)
    {I : Type} [Fintype I] (t : I → X → ℂ) :
    (L.prod (Layout.shared Subtype.val I)).Res (blockTensor s t) L (∑ i, t i) := by
  have eq : ∑ i, t i = fun x => ∑ y, blockTensor s t (x, y) := by
    funext
    unfold blockTensor
    rw [Finset.sum_comm]
    simp
  rw [eq]
  exact Layout.res_contract ..

lemma short_le (s : Finset Plane) (hs : 2 ≤ s.card) :
    ∃ a : ℝ, 0 < a ∧
      ∀ {Y} [Fintype Y] [Nonempty Y] (L : Layout Plane Y), L.supp ⊆ s →
      ∀ t p r, ShortSupply L t p r → h.ρ L t ≤ 2 ^ (p + a*r) := by
  obtain ⟨a, ha, hsum⟩ := h.directSum s hs
  refine ⟨a, ha, ?_⟩
  rintro Y _ _ L hL t p r ⟨I, _, u, hc, hu, rfl⟩
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, h.zero]
    positivity
  refine (h.mono (block_res s L u)).trans ?_
  rw [← Real.rpow_le_rpow_iff (h.nonneg ..) (by positivity) (inv_pos.mpr ha),
    hsum L hL]
  have hi (i : I) := Real.rpow_le_rpow (h.nonneg ..) (h.supply_le (hu i))
    (inv_pos.mpr ha).le
  refine (Finset.sum_le_sum (fun i _ => hi i)).trans ?_
  have two : (0:ℝ) < 2 := by norm_num
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul two.le, ← Real.rpow_mul two.le, ← Real.rpow_add two]
  congr 1
  field_simp
  ring

/-- Upper bound for flat prices. -/
public theorem tp_le {L : Layout Plane X} {t} (ht : TP L t p) : h.ρ L t ≤ 2 ^ p := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne Plane
  let s := ({x,y} : Finset Plane) ∪ L.finite_supp.toFinset
  have hs : 2 ≤ s.card := by
    simpa [s, hxy] using Finset.card_le_card
      (Finset.subset_union_left (s₁ := {x,y}) (s₂ := L.finite_supp.toFinset))
  obtain ⟨a, ha, short⟩ := h.short_le s hs
  have sub : L.supp ⊆ s := fun z hz => by simp [s, hz]
  apply le_of_pow_eps
  intro ε he
  obtain ⟨n, hn, ht'⟩ :=
    ((Filter.eventually_gt_atTop 0).and (ht (ε/(1+a)) (by positivity))).exists
  refine ⟨n, hn, ?_⟩
  rw [← h.power]
  refine (short _ ((L.supp_pow n).trans sub) _ _ _ ht').trans_eq ?_
  congr 1
  field_simp
  ring

end FlatTest

open Site

namespace point

public section
variable {γ : ℝ}

lemma dist_sq (x y z w : ℝ) :
    dist (!₂[x,y] : Plane) !₂[z,w] ^ 2 = (x-z)^2 + (y-w)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

lemma ht_sq (h : 0 ≤ γ) : ht γ ^ 2 = γ + γ ^ 2 := Real.sq_sqrt (by positivity)

lemma ht_nonneg : 0 ≤ ht γ := Real.sqrt_nonneg _

lemma chord_hub (h : 0 ≤ γ) (i) :
    dist (point γ (chord i)) (point γ hub) = 1/2 + γ := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), point, point, dist_sq,
    zero_sub, neg_sq, ht_sq h]
  split <;> ring

lemma chord_chord (i) :
    dist (point γ (chord i)) (point γ (chord (!i))) = 1 := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), point, point, dist_sq]
  cases i <;> norm_num

lemma rail_rail (i) :
    dist (point γ (rail i)) (point γ (rail (!i))) = 1 := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), point, point, dist_sq]
  cases i <;> norm_num

lemma rail_hub (i) :
    dist (point γ (rail i)) (point γ hub) = 1/2 := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), point, point, dist_sq]
  cases i <;> norm_num

lemma chord_rail (i) :
    dist (point γ (chord i)) (point γ (rail i)) = ht γ := by
  rw [← sq_eq_sq₀ dist_nonneg ht_nonneg, point, point, dist_sq]
  simp

lemma diagonal (i) :
    dist (point γ (chord i)) (point γ (rail (!i))) = √(1 + ht γ ^ 2) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), Real.sq_sqrt (by positivity),
      point, point, dist_sq]
  cases i <;> norm_num

lemma width_all : Width (Set.range (point γ)) (1 + ht γ) := by
  let f : Fin 5 → Site :=
    ![chord false, chord true, rail true, hub, rail false]
  refine ((width_polygon (point γ ∘ f)).subset ?_).mono ?_
  · suffices h : Function.Surjective f by simp [Set.range_comp, h.range_eq]
    rintro ((_ | _) | (_ | _) | _)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  · simp [semiPerim, Fin.sum_univ_succ, f]
    rw [show dist (point γ (chord false)) (point γ (chord true)) = 1 from chord_chord false,
      chord_rail, rail_hub, dist_comm, rail_hub, dist_comm, chord_rail]
    linarith

end

public lemma width_label {γ} (h : 0 ≤ γ) (I : Label) :
    Width (Set.range fun i : Leg I => point γ i.val) (perimeter γ I) := by
  unfold perimeter
  split
  · rename_i hc
    obtain ⟨e, he⟩ : ∃ e : Fin 3 → Leg I, Function.Surjective e := by
      obtain ⟨f⟩ : Nonempty (Leg I ↪ Fin 3) :=
        Function.Embedding.nonempty_of_card_le (by simpa [Leg] using hc)
      exact ⟨_, (Function.leftInverse_invFun f.injective).surjective⟩
    refine ((width_triangle (point γ (e 0).val) (point γ (e 1).val) (point γ (e 2).val)).subset ?_).mono ?_
    · rintro _ ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := he i
      fin_cases j <;> simp
    · exact Finset.le_sup' (fun t : Leg I × Leg I × Leg I =>
        perim3 (point γ t.1.val) (point γ t.2.1.val) (point γ t.2.2.val)) (Finset.mem_univ (e 0, e 1, e 2))
  split
  · rename_i hm
    obtain ⟨i, hi⟩ : ∃ i, chord (!i) ∉ I.val := by
      obtain ⟨j,hj⟩ := hm
      exact ⟨!j, by simpa⟩
    refine ((width_quad (point γ (chord i)) (point γ (rail i))
      (point γ hub) (point γ (rail (!i)))).subset ?_).mono ?_
    · rintro _ ⟨⟨((_ | _) | (_ | _) | _), hx⟩, rfl⟩ <;>
        cases i <;> first | exact (hi hx).elim | simp
    · rw [chord_rail, rail_hub, dist_comm, rail_hub, dist_comm, diagonal]
      linarith
  split
  · rename_i hm
    obtain ⟨i, hi⟩ := hm
    refine ((width_quad (point γ (chord i)) (point γ (chord (!i)))
      (point γ (rail (!i))) (point γ hub)).subset ?_).mono ?_
    · rintro _ ⟨⟨((_ | _) | (_ | _) | _), hx⟩, rfl⟩ <;>
        cases i <;> first | exact (hi hx).elim | simp
    · rw [chord_chord, chord_rail, rail_hub, dist_comm, chord_hub h]
      linarith
  · exact width_all.subset (by rintro _ ⟨i,rfl⟩; exact ⟨_, rfl⟩)

end point

public theorem flatBound : FlatBound := by
  intro p hp s h
  have hg : 0 ≤ p.γ := div_nonneg
    (le_trans (div_nonneg (by unfold Levels.P; positivity) hp.gap.le) hp.gain)
    (Real.logb_nonneg (by norm_num) (le_trans (by norm_num) hp.scale))
  have ne (I) : Nonempty (s.Symbol I) := ⟨⟨0, s.alphabet_pos I⟩⟩
  apply h.tp_le
  let labels (I) := shared (Leg I) (s.Symbol I) ℂ
  have e : s.Y = tpi labels := by funext; simp [Shape.Y, labels, shared]
  rw [e]
  apply TP.tpi
  intro I
  simpa [bits, Shape.Symbol, labels, lg] using
    (point.width_label hg I).tp (fun i : Leg I => point p.γ i.val) (Set.mem_range_self)
      (s.Symbol I)

end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
