module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseMatrix
public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Volume

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

open Presentation Tensor Tensor.Flat
open scoped Classical

variable {X Y : Type}

def size (X : Type) [Fintype X] : ℝ := Real.log (Fintype.card X)

def charge (v : Profile) (L : Layout Plane X) (T : X → ℂ) := Real.log (v.ρ L T)

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
variable {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}

lemma size_prod : size (X × Y) = size X + size Y := by
  unfold size
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

@[simp] lemma size_unit : size Unit = 0 := by simp [size]

lemma charge_le (v : Profile) (h : L.Res T M U) (hne : U ≠ 0) :
    charge v M U ≤ charge v L T :=
  Real.log_le_log (zero_lt_one.trans_le (v.one_le _ hne)) (v.mono h)

lemma charge_mul (v : Profile) (L : Layout Plane X) (M : Layout Plane Y)
    (hT : T ≠ 0) (hU : U ≠ 0) :
    charge v (L.prod M) (tmul T U) = charge v L T + charge v M U := by
  unfold charge
  rw [v.mul, Real.log_mul
    (zero_lt_one.trans_le (v.one_le _ hT)).ne' (zero_lt_one.trans_le (v.one_le _ hU)).ne']

variable {v : Profile}

lemma charge_mix {S : Type} (hc : Score.Conic v) (N : Layout S X) (T : X → ℂ)
    (p q : S → Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    charge v (N.map (fun i => a • p i + b • q i)) T ≤
      a * charge v (N.map p) T + b * charge v (N.map q) T := by
  simp_rw [charge, Score.logρ_eq, ← mul_assoc]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (hc _ _ _ _ ha hb) (Real.log_pos (by norm_num)).le

open Filter Topology

def net (v : Profile) (s : Side) (t : Tile X) (h : ℝ) :=
  charge v (t.gen.portLayout.scene (s.hub h) X) (ThermalPrice.vec t.gen.mat) - h * size X + t.pay

def income (v : Profile) (s : Side) (t : Tile X) := t.gen.coldVolume v s 0 + t.pay

lemma tendsto_net (hv : v.Tight) (s : Side) (t : Tile X) :
    Tendsto (net v s t) atTop (𝓝 (income v s t)) := by
  apply Tendsto.add_const
  refine (t.gen.tendsto_coldVolume hv (.zero _) s).congr (fun h => ?_)
  exact congrArg (· - h * size X) (Score.fee_plain ..)

lemma balanced_iff (hv : v.Tight) (t : Tile X) :
    t.Balanced v ↔ ∀ s, income v s t = 0 :=
  ⟨fun h s => tendsto_nhds_unique (tendsto_net hv s t) (h s),
   fun h s => (h s) ▸ tendsto_net hv s t⟩

lemma Prints.income_le (hv : v.Tight) (s : Side) {t u : Tile X} (h : Prints t u) :
    income v s u ≤ income v s t := by
  refine le_of_tendsto_of_tendsto' (tendsto_net hv s u) (tendsto_net hv s t)
    fun z => add_le_add (sub_le_sub ?_ le_rfl) h.1.symm.le
  exact charge_le v (h.res _) u.gen.vec_ne

lemma income_prod (hv : v.Tight) (s : Side) (t : Tile X) (u : Tile Y) :
    income v s (t.prod u) = income v s t + income v s u := by
  refine tendsto_nhds_unique (tendsto_net hv s _)
    (((tendsto_net hv s t).add (tendsto_net hv s u)).congr
      (fun h => ?_))
  let z := s.hub h
  have e : charge v ((t.prod u).gen.portLayout.scene z (X × Y)) (ThermalPrice.vec (t.prod u).gen.mat) =
      charge v (t.gen.portLayout.scene z X) (ThermalPrice.vec t.gen.mat) +
      charge v (u.gen.portLayout.scene z Y) (ThermalPrice.vec u.gen.mat) := by
    rw [← charge_mul _ _ _ t.gen.vec_ne u.gen.vec_ne]
    change charge v (((t.gen.portLayout.prod u.gen.portLayout)).scene _ _) _ = _
    rw [PortLayout.scene, PortLayout.prod_bank]
    refine congrArg Real.log (v.equiv (Equiv.prodProdProdComm ..) ?_ (fun _ => rfl))
    exact fun _ _ _ p =>
      ⟨⟨fun h => (congrArg (@Prod.fst X Y) (p.1 h)), p.2.1⟩,
       ⟨fun h => (congrArg (@Prod.snd X Y) (p.1 h)), p.2.2⟩⟩
  unfold z at e
  unfold net
  rw [e, size_prod, show (t.prod u).pay = t.pay + u.pay from rfl]
  ring

lemma income_rows (hv : v.Tight) (s : Side) (t : Tile X) (e : Y ≃ X) :
    income v s (t.rows e) = income v s t := by
  refine tendsto_nhds_unique (tendsto_net hv s _)
    ((tendsto_net hv s t).congr fun h => ?_)
  unfold net size
  rw [Fintype.card_congr e]
  symm
  refine congrArg (fun r => Real.log r - h * size X + t.pay)
    (v.equiv (e.prodCongr (.refl _)) ?_ fun _ => rfl)
  exact fun _ _ _ p => ⟨fun h => congrArg e (p.1 h), p.2⟩

lemma income_beside (hv : v.Tight) (s : Side) (t : Tile X) (u : Tile Unit) :
    income v s (t.beside u) = income v s t + income v s u := by
  rw [Tile.beside, income_rows hv, income_prod hv]

omit [Nonempty X] in
lemma income_wing (s : Side) (t : Tile X) (c : Config X) :
    income v s (t.wing c) = income v s t :=
  by simp [income, Tile.wing, Tile.push, Gen.coldVolume_push _ _ (.zero _)]

structure Coupon (v : Profile) (R : ℝ) (t : Tile Unit) : Prop where
  zero : ∀ s, income v s t = 0
  uniform : t.Uniform
  small : t.rad ≤ R

variable {R : ℝ}

lemma Coupon.beside (hv : v.Tight) {t u : Tile Unit}
    (h : Coupon v R t) (k : Coupon v R u) : Coupon v R (t.beside u) :=
  ⟨fun s => by rw [income_beside hv, h.zero, k.zero, add_zero],
    beside_uniform h.uniform k.uniform, small_prod h.small k.small⟩

/-- Certification of generation with zero-income auxiliary resources. -/
def Supply (v : Profile) (R : ℝ) (t p : Tile X) :=
  ∃ w, Coupon v R w ∧ Prints (t.beside w) p

variable {t p : Tile X}

omit [Fintype X] [Nonempty X] in
lemma Supply.more (h : Supply v R t p) {q : Tile X} (k : Prints p q) :
    Supply v R t q := by
  obtain ⟨w,a,b⟩ := h
  exact ⟨w,a,b.trans k⟩

omit [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] in
lemma Supply.prod (hv : v.Tight) (h : Supply v R t p) {u q : Tile Y} (k : Supply v R u q) :
    Supply v R (t.prod u) (p.prod q) := by
  obtain ⟨w,a,b⟩ := h
  obtain ⟨w',a',b'⟩ := k
  exact ⟨_, a.beside hv a', (Prints.zip ..).trans (b.prod b')⟩

omit [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] in
lemma Supply.rows (h : Supply v R t p) (e : Y ≃ X) :
    Supply v R (t.rows e) (p.rows e) := by
  obtain ⟨w,a,b⟩ := h
  exact ⟨w,a,b.rows e⟩

lemma Supply.income_le (hv : v.Tight) (s : Side) (h : Supply v R t p) :
    income v s p ≤ income v s t := by
  obtain ⟨w,a,b⟩ := h
  simpa [income_beside hv, a.zero] using b.income_le hv s

lemma Supply.covers (hv : v.Tight) (h : Supply v R t p)
    (tight : ∀ s, income v s p = 0) (uniform : p.Uniform) (small : p.rad ≤ R) :
    Tile.Covers v R p t := by
  obtain ⟨w,a,b⟩ := h
  exact ⟨(balanced_iff hv p).mpr tight, uniform, small, w, (balanced_iff hv w).mpr a.zero,
    a.uniform, a.small, b.made⟩

/-! MidpointBound convexity of income for any patch. -/

lemma mix_fst (x : Legs) : mix 0 x = x.1 := by simp [mix]

lemma mix_snd (x : Legs) : mix 1 x = x.2 := by simp [mix]

lemma mix_mid (x : Legs) : mix (1/2) x = (x.1+x.2)/2 := by unfold mix; ring

lemma mix_diag (t x : ℝ) : mix t (x,x) = x := by simp only [mix]; ring

lemma mix_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {a b : Legs} (h : a ≤ b) :
    mix t a ≤ mix t b :=
  add_le_add (mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left h.2 ht.1)

lemma mix_bound {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {a : Legs} (h : BoundedLegs R a) :
    |mix t a| ≤ R :=
  abs_le.mpr ⟨(mix_diag t (-R)).symm.trans_le
    (mix_le ht ⟨(abs_le.mp h.1).1, (abs_le.mp h.2).1⟩),
    (mix_diag t R).le.trans' (mix_le ht ⟨(abs_le.mp h.1).2, (abs_le.mp h.2).2⟩)⟩

lemma income_mid (hv : v.Tight) (hc : Score.Conic v) (s : Side) (q : Patch X) :
    income v s (q.tile (1/2)) ≤ (income v s (q.tile 0) + income v s (q.tile 1)) / 2 := by
  refine le_of_tendsto_of_tendsto' (tendsto_net hv s _)
    (((tendsto_net hv s _).add (tendsto_net hv s _)).div_const 2) fun h => ?_
  let F (r : ℝ) (i : Option Legs) := i.elim (s.hub h) (wall ∘ mix r)
  let B := (Layout.atom (none : Option Legs) X).prod (q.net.map some)
  have e (r : ℝ) :
      net v s (q.tile r) h =
        charge v (B.map (F r)) (ThermalPrice.vec q.mat) - h * size X + mix r q.pay := by
    unfold B
    rw [Layout.map_prod, Layout.map_atom, ← Layout.map_comp,
      show F r ∘ some = wall ∘ mix r from rfl, Layout.map_comp]
    rfl
  have j : (fun i => (1/2 : ℝ) • F 0 i + (1/2 : ℝ) • F 1 i) = F (1/2) := by
    funext i
    cases i with
    | none => simp [F, ← add_smul]; norm_num
    | some i =>
      ext k
      fin_cases k <;> simp [F, mix]
      norm_num
  have hh : (0 : ℝ) ≤ 1/2 := by norm_num
  have g := charge_mix hc B (ThermalPrice.vec q.mat) (F 0) (F 1) hh hh
  rw [j] at g
  rw [e, e, e, mix_fst, mix_snd, mix_mid]
  linarith only [g]

/-! ## Exact price for arbitrary presentations of copy tensors -/

variable {I : Type} [Fintype I] [Nonempty I]

lemma relabel_draw (v : Profile) (f : I → X) (g : I → Y)
    (h : ∀ a i j, L.rel a (f i) (f j) → M.rel a (g i) (g j)) :
    charge v M (draw g 1) ≤ charge v L (draw f 1) := by
  have factors (a : Plane) : Function.FactorsThrough (M.coord a ∘ g) (L.coord a ∘ f) := by
    intro i j
    simpa using h a i j
  let e (a : Plane) := Function.extend (L.coord a ∘ f) (M.coord a ∘ g) (Classical.arbitrary _)
  let p x := M.legEquiv.symm fun a => e a (L.coord a x)
  have coord a x : M.coord a (p x) = e a (L.coord a x) := congrFun (M.legEquiv.apply_symm_apply _) a
  refine charge_le v (send p ?_ ?_) (draw_one_ne _)
  · intro a x y hxy
    rw [← Layout.coord_eq_iff] at hxy ⊢
    rw [coord, coord, hxy]
  · have get i : p (f i) = g i := by
      apply M.separate
      intro a
      rw [← Layout.coord_eq_iff, coord]
      exact (factors a).extend_apply _ i
    intro k
    rw [read_emit, read_emit]
    simp [get]

lemma charge_copy' (v : Profile) (s : Finset Plane) (hs : s.Nonempty) (f : I → X)
    (h : ∀ a i j, L.rel a (f i) (f j) ↔ (a ∈ s → i = j)) :
    charge v L (draw f 1) = v.overhead s * size I := by
  have := hs.to_subtype
  let g (i : I) (_ : s) := i
  have rel (a : Plane) (i j : I) :
      L.rel a (f i) (f j) ↔ (sh s I).rel a (g i) (g j) := by
    rw [h]
    constructor
    · exact fun h b hb => h (hb.symm ▸ b.property)
    · exact fun h ha => h ⟨a,ha⟩ rfl
  have emit : draw g 1 = shared s I ℂ := by
    apply read_ext
    intro k
    rw [read_emit]
    exact (Layout.sum_shared_mul k).symm
  calc
    _ = charge v (sh s I) (draw g 1) := le_antisymm
          (relabel_draw v g f (fun _ _ _ => (rel ..).mpr))
          (relabel_draw v f g (fun _ _ _ => (rel ..).mp))
    _ = _ := by
      rw [charge, emit, v.sh_eq_exp, Real.log_rpow (by norm_num), mul_assoc]
      congr 1
      simp [bits, size]
      exact div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne'
