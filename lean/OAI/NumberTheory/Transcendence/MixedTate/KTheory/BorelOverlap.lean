module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.BorelShortest
import Mathlib.Topology.Algebra.Group.Units

/-! # Thin patch overlaps

A patch for a frame `v` and scale `d` consists of points `g` at which
`shape d (g*v)` belongs to a fixed compact. The frame may be changed to
`v*z`. The frame arithmetic permits a fixed denominator and an overall
power of four in `z`. For transitions near a patch, the latter exponent
is bounded and the scale heights are comparable. For actual overlaps,
an adjoint trick gives a further bound on `z` itself, hence finiteness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel.Reduction

open Matrix hiding mul_inv_rev
open scoped Matrix.Norms.Operator


variable {n S : Type} [Fintype n] [Nonempty n] [DecidableEq n]
  [Fintype S] [Nonempty S]

variable {O : Subring (R S)} {M : ℕ}


open scoped Pointwise

variable {K L : Set (G n S)} {v v' z : G n S}

def scaled (d d' : Scale n) (z : G n S) : G n S :=
  d.diag S * z * (d'.diag S)⁻¹

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma scaled_inv (d d' : Scale n) (z : G n S) :
    (scaled d d' z)⁻¹ = scaled d' d z⁻¹ := by simp [scaled, mul_assoc]

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma scaled_mul (d d' d'' : Scale n) (z z' : G n S) :
    scaled d d' z * scaled d' d'' z' = scaled d d'' (z*z') := by simp [scaled, mul_assoc]

omit [Nonempty n] [Nonempty S] in
lemma scaled_entry (d d' : Scale n) (z : G n S) (i j) :
    ‖(scaled d d' z).val i j‖ = d.w i / d'.w j * ‖z.val i j‖ := by
  rw [scaled, Units.val_mul, Units.val_mul, Scale.mul_inv, Scale.diag_mul,
      smul_smul, mul_comm, ← div_eq_mul_inv, norm_smul]
  rw [Real.norm_of_nonneg (div_pos (d.pos i) (d'.pos j)).le]

lemma scaled_compact (hK : IsCompact K) (hL : IsCompact L) :
    ∃ C : Set (G n S), IsCompact C ∧ ∀ d d' b z, shape d b ∈ K → ∀ u ∈ L,
      shape d' (u * b * z) ∈ K → scaled d d' z ∈ C := by
  obtain ⟨P,hP,c⟩ := body_compact hK
  refine ⟨P⁻¹ * L⁻¹ * P, (hP.inv.mul hL.inv).mul hP, fun d d' b z hb u hu hb' ↦ ?_⟩
  have eq : scaled d d' z = (body d b)⁻¹ * u⁻¹ * body d' (u*b*z) := by
    simp [scaled,body,mul_assoc]
  rw [eq]
  exact Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.mpr (c _ _ hb)) (Set.inv_mem_inv.mpr hu)) (c _ _ hb')

def IntegralAt (O : Subring (R S)) (M : ℕ) (k : ℤ) (z : G n S) : Prop :=
  M • (stretch k z).val ∈ O.matrix

def Allowed (O : Subring (R S)) (M : ℕ) (z : G n S) : Prop :=
  ∃ k, IntegralAt O M k z ∧ IntegralAt O M (-k) z⁻¹

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma Allowed.inv (h : Allowed O M z) : Allowed O M z⁻¹ :=
  let ⟨k,a,b⟩ := h
  ⟨-k,b,by simpa⟩

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma Frame.allowed (h : Frame O M v) (h' : Frame O M v') : Allowed O M (v⁻¹*v') := by
  obtain ⟨k,t,rfl,a,b⟩ := h
  obtain ⟨k',t',rfl,a',b'⟩ := h'
  rw [stretch_inv, stretch_mul, mul_stretch, stretch_stretch]
  refine ⟨-(-k+k'), ?_, ?_⟩
  · rw [IntegralAt, stretch_stretch, neg_add_cancel, stretch_zero,
      Units.val_mul, ← smul_mul_assoc]
    exact O.matrix.mul_mem b a'
  · rw [IntegralAt, stretch_inv, stretch_stretch, neg_add_cancel, stretch_zero,
      mul_inv_rev, inv_inv, Units.val_mul, ← smul_mul_assoc]
    exact O.matrix.mul_mem b' a

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma Allowed.of_int (hz : z.val ∈ O.matrix) (hi : z⁻¹.val ∈ O.matrix) :
    Allowed O 1 z := by
  exact ⟨0, by simpa [IntegralAt,stretch_zero], by simpa [IntegralAt,stretch_zero] using hi⟩

lemma Good.gap (h : Good O) (p : 0 < M) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : R S, M • x ∈ O → x ≠ 0 → D ≤ ‖x‖ := by
  let T := {y | y ∈ O ∧ ‖y‖ ≤ 1} \ {0}
  obtain ⟨y, ⟨⟨-,ly⟩,ne⟩, mn⟩ := Set.exists_min_image T (‖·‖) ((h.finite 1).sdiff)
    ⟨1, ⟨O.one_mem, norm_one.le⟩, one_ne_zero⟩
  have pm : 0 < (M : ℝ) := by positivity
  refine ⟨‖y‖ / M, div_pos (norm_pos_iff.mpr ne) pm, fun x hx hn ↦ ?_⟩
  have eq : ‖M • x‖ = M * ‖x‖ := by rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  rw [div_le_iff₀ pm, mul_comm, ←eq]
  rcases le_total ‖M • x‖ 1 with l|l
  · apply mn _ ⟨⟨hx,l⟩, norm_pos_iff.mp (eq ▸ mul_pos pm (norm_pos_iff.mpr hn))⟩
  · exact ly.trans l

omit [Nonempty n] in
lemma col_nz (g : G n S) (j) : ∃ i, g.val i j ≠ 0 := by
  by_contra! h
  exact col_ne g j (funext h)

omit [Nonempty n] in
lemma row_nz (g : G n S) (i) : ∃ j, g.val i j ≠ 0 := by
  simpa using col_nz (star g) i

omit [Nonempty n] in
/-- A scale has a minimal weight 1. This prevents the overall exponent of
a scaled transition from becoming arbitrarily negative. -/
lemma exp_bound (h : Good O) (p : 0 < M) (hK : IsCompact K) :
    ∃ N : ℕ, ∀ d d' z, scaled d d' z ∈ K →
      ∀ k, IntegralAt O M k z → -k ≤ N := by
  obtain ⟨D,hD,gap⟩ := h.gap p
  obtain ⟨B,_,hk⟩ := compact_bound hK
  obtain ⟨N,l⟩ := pow_unbounded_of_one_lt (B / D) (show (1:ℝ) < 4 by norm_num)
  refine ⟨N, fun d d' z hz k hzk ↦ ?_⟩
  obtain ⟨j,hj⟩ := d'.low
  obtain ⟨i,ne⟩ := col_nz (stretch k z) j
  have sm := gap _ (hzk i j) ne
  rw [stretch_val, Matrix.smul_apply, norm_smul, Real.norm_of_nonneg (four_pos k).le] at sm
  have bg := (entry_le _ i j).trans (hk _ hz)
  rw [scaled_entry, show d'.w j = 1 by simp [Scale.w,hj], div_one] at bg
  rw [← zpow_le_zpow_iff_right₀ (show (1:ℝ) < 4 by norm_num), zpow_natCast]
  refine le_trans ((le_div_iff₀ hD).mpr ?_) l.le
  calc
    four (-k) * D ≤ ‖z.val i j‖ := by rw [four_neg]; exact (inv_mul_le_iff₀ (four_pos k)).mpr sm
    _ ≤ B := (le_mul_of_one_le_left (norm_nonneg _) (d.one_le i)).trans bg

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma IntegralAt.den {k} (ha : IntegralAt O M k z) {N : ℕ} (le : k ≤ N) :
    (4^N*M) • z.val ∈ O.matrix := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, (N : ℤ) = m + k := ⟨((N : ℤ) - k).toNat, by omega⟩
  have eq : ((4^N : ℕ):ℝ) = ((4^m : ℕ):ℝ) * four k := by simpa [four] using (congrArg four hm).trans (four_add _ _)
  rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℝ, eq, mul_smul, Nat.cast_smul_eq_nsmul,
    smul_comm (four k)]
  exact O.matrix.nsmul_mem ha _

omit [Nonempty n] in
lemma den_bound (h : Good O) (p : 0 < M) (hK : IsCompact K) :
    ∃ D : ℕ, 0 < D ∧ ∀ d d' z, scaled d d' z ∈ K → Allowed O M z →
      D • z.val ∈ O.matrix := by
  obtain ⟨N,b⟩ := exp_bound h p hK.inv
  refine ⟨4^N*M, by positivity, fun d d' z hz ⟨k,ha,hi⟩ ↦ ?_⟩
  have le := b d' d z⁻¹ (scaled_inv d d' z ▸ Set.inv_mem_inv.mpr hz) (-k) hi
  exact ha.den (by omega)

omit [Nonempty n] in
lemma weight_bound (h : Good O) (p : 0 < M) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ d d' z, scaled d d' z ∈ K → Allowed O M z →
      ∀ i j, z.val i j ≠ 0 → d.w i / d'.w j ≤ C := by
  obtain ⟨D,hD,den⟩ := den_bound h p hK
  obtain ⟨ε,hε,gap⟩ := h.gap hD
  obtain ⟨B,hB,hk⟩ := compact_bound hK
  refine ⟨B/ε, by positivity, fun d d' z hz a i j ne ↦ (le_div_iff₀ hε).mpr ?_⟩
  have hl := gap _ (den _ _ _ hz a i j) ne
  have hb := (entry_le _ i j).trans (hk _ hz)
  rw [scaled_entry] at hb
  exact (mul_le_mul_of_nonneg_left hl (div_pos (d.pos i) (d'.pos j)).le).trans hb

omit [DecidableEq n] in
lemma Scale.high (d : Scale n) : ∃ i, d.e i = d.top := by
  obtain ⟨i,hi⟩ := Finite.exists_max d.e
  exact ⟨i, (Finset.le_sup (Finset.mem_univ _)).antisymm (Finset.sup_le fun j _ ↦ hi j)⟩

omit [Nonempty n] [DecidableEq n] in
lemma Scale.height_one (d : Scale n) : 1 ≤ d.height := one_le_pow₀ (by norm_num)

omit [Nonempty n] [DecidableEq n] in
lemma Scale.height_pos (d : Scale n) : 0 < d.height := zero_lt_one.trans_le d.height_one

lemma height_bound' (h : Good O) (p : 0 < M) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ d d' z, scaled d d' z ∈ K → Allowed O M z →
      d.height ≤ C * d'.height := by
  obtain ⟨C,hC,wt⟩ := weight_bound h p hK
  refine ⟨C,hC,fun d d' z hz a ↦ ?_⟩
  obtain ⟨i,hi⟩ := d.high
  obtain ⟨j,ne⟩ := row_nz z i
  calc
    d.height = d.w i := by rw [Scale.w, hi]; rfl
    _ ≤ C * d'.w j := (div_le_iff₀ (d'.pos j)).mp (wt _ _ _ hz a _ _ ne)
    _ ≤ _ := mul_le_mul_of_nonneg_left (d'.bound j) hC.le

def scaled₂ (d d' : Scale n) (z : G n S) : G n S :=
  scaled d d' (scaled d d' z)

lemma scaled₂_bound (h : Good O) (p : 0 < M) (hK : IsCompact K) :
    ∃ B : ℝ, ∀ d d' z, scaled d d' z ∈ K → Allowed O M z →
      ‖(scaled₂ d d' z).val‖ ≤ B := by
  obtain ⟨C,hC,wt⟩ := weight_bound h p hK
  obtain ⟨B,hB,hk⟩ := compact_bound hK
  refine ⟨_, fun d d' z hz a ↦ bound_entry _ (C*B) (fun i j ↦ ?_)⟩
  rw [scaled₂, scaled_entry]
  by_cases ne : z.val i j = 0
  · rw [scaled_entry, ne, norm_zero, mul_zero, mul_zero]; positivity
  exact mul_le_mul (wt _ _ _ hz a _ _ ne) ((entry_le _ i j).trans (hk _ hz)) (norm_nonneg _) hC.le

lemma scaled₂_compact (h : Good O) (p : 0 < M) (hK : IsCompact K) :
    ∃ C : Set (G n S), IsCompact C ∧ ∀ d d' z, scaled d d' z ∈ K → Allowed O M z →
      scaled₂ d d' z ∈ C := by
  obtain ⟨B,l⟩ := scaled₂_bound h p hK
  obtain ⟨B',l'⟩ := scaled₂_bound h p hK.inv
  obtain ⟨C,hC,c⟩ := bind_compact n S B B'
  refine ⟨C,hC,fun d d' z hz a ↦ c _ (l _ _ _ hz a) ?_⟩
  rw [scaled₂, scaled_inv, scaled_inv]
  exact l' d' d z⁻¹ (scaled_inv d d' z ▸ Set.inv_mem_inv.mpr hz) a.inv

omit [Nonempty n] [Fintype S] [Nonempty S] in
/-- The shape allows recovering the transition from its doubly-scaled version. -/
lemma recover (d d' : Scale n) (b z : G n S) :
    (shape d b)⁻¹ * (star (scaled₂ d d' z))⁻¹ * shape d' (b*z) = z := by
  simp [shape,scaled₂,scaled,Scale.star_diag,mul_assoc]

omit [Nonempty n] [Nonempty S] in
lemma Good.finite_den (h : Good O) (p : 0 < M) (hK : IsCompact K) :
    {z : G n S | z ∈ K ∧ M • z.val ∈ O.matrix}.Finite := by
  obtain ⟨B,_,b⟩ := compact_bound hK
  let f (z : G n S) := M • z.val
  have inj : Function.Injective f := fun _ _ e ↦ Units.ext
    (smul_right_injective _ (show (M:ℝ) ≠ 0 by positivity) (by simpa only [f, Nat.cast_smul_eq_nsmul] using e))
  apply ((h.finite_mat (M * B)).preimage inj.injOn).subset
  rintro z ⟨hz,a⟩
  refine ⟨a, ?_⟩
  unfold f
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_left (b _ hz) (by positivity)

theorem finite_transition (h : Good O) (p : 0 < M) (hK : IsCompact K) :
    ∃ T : Set (G n S), T.Finite ∧
      ∀ d d' b z, shape d b ∈ K → shape d' (b*z) ∈ K → Allowed O M z → z ∈ T := by
  obtain ⟨C,hC,s⟩ := scaled_compact hK (isCompact_singleton (x := 1))
  obtain ⟨D,hD,s₂⟩ := scaled₂_compact h p hC
  obtain ⟨N,hN,den⟩ := den_bound h p hC
  have k := (hK.inv.mul (hD.image continuous_star).inv).mul hK
  refine ⟨_, h.finite_den hN k, fun d d' b z hb hb' a ↦ ?_⟩
  have sc := s d d' b z hb 1 rfl (by simpa)
  refine ⟨?_,den _ _ _ sc a⟩
  rw [←recover d d' b z]
  exact Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.mpr hb)
    (Set.inv_mem_inv.mpr (Set.mem_image_of_mem _ (s₂ _ _ _ sc a)))) hb'

omit [Nonempty n] in
lemma residue_test (hK : IsCompact K) :
    ∃ (N : ℕ) (f : Scale n → (n → Fin N)), ∀ d d',
      scaled d d' (1 : G n S) ∈ K → scaled d' d (1 : G n S) ∈ K → f d = f d' → d = d' := by
  obtain ⟨B,_,b⟩ := compact_bound hK
  obtain ⟨N,l⟩ := pow_unbounded_of_one_lt (max B 1) (show (1:ℝ) < 4 by norm_num)
  have hN : 0 < N := Nat.pos_of_ne_zero <| by rintro rfl; simp at l
  have close (d d') (hs : scaled d d' (1 : G n S) ∈ K) (i) :
      d.e i < N + d'.e i := by
    have lt := ((entry_le _ i i).trans (b _ hs)).trans_lt ((le_max_left B 1).trans_lt l)
    rw [scaled_entry, Units.val_one, one_apply_eq, norm_one, mul_one, div_lt_iff₀ (d'.pos i)] at lt
    exact (pow_lt_pow_iff_right₀ (show (1:ℝ) < 4 by norm_num)).mp (by rw [pow_add]; exact lt)
  refine ⟨N, fun d i ↦ ⟨d.e i % N,Nat.mod_lt _ hN⟩, fun d d' hs hs' e ↦ Scale.ext (funext fun i ↦ ?_)⟩
  have mod : Nat.ModEq N (d.e i) (d'.e i) := congrArg Fin.val (congrFun e i)
  have l₁ := close _ _ hs i
  have l₂ := close _ _ hs' i
  exact mod.eq_of_abs_lt (abs_lt.mpr (by omega))

abbrev Frames (n : Type) [Fintype n] [DecidableEq n] (O : Subring (R S)) (M : ℕ) :=
  {v : G n S // Frame O M v}

abbrev Index (n : Type) [Fintype n] [DecidableEq n] (O : Subring (R S)) (M : ℕ) :=
  Frames n O M × Scale n

def patch (K : Set (G n S)) (i : Index n O M) : Set (G n S) :=
  {g | shape i.2 (g*i.1.val) ∈ K}

def neighbors (K : Set (G n S)) (i : Index n O M) : Set (Index n O M) :=
  {j | (patch K i ∩ patch K j).Nonempty}

theorem neighbors_finite_transition (h : Good O) (p : 0 < M) (hK : IsCompact K) :
    ∃ T : Set (G n S), T.Finite ∧
      ∀ i : Index n O M, ∀ j ∈ neighbors K i, i.1.val⁻¹*j.1.val ∈ T := by
  obtain ⟨T,hT,t⟩ := finite_transition h p hK
  refine ⟨T,hT,fun i j ⟨g,hi,hj⟩ ↦ t i.2 j.2 _ _ hi ?_ (i.1.property.allowed j.1.property)⟩
  rw [mul_assoc, mul_inv_cancel_left]
  exact hj

lemma patch_scaled (hK : IsCompact K) (hL : IsCompact L) :
    ∃ C : Set (G n S), IsCompact C ∧ ∀ i j : Index n O M,
      ∀ g ∈ patch K i, ∀ u ∈ L, u*g ∈ patch K j →
        scaled i.2 j.2 (i.1.val⁻¹*j.1.val) ∈ C := by
  obtain ⟨C,hC,s⟩ := scaled_compact hK hL
  refine ⟨C,hC,fun i j _ hi _ hu hj ↦ s _ _ _ _ hi _ hu ?_⟩
  rw [mul_assoc, mul_assoc, mul_inv_cancel_left, ←mul_assoc]
  exact hj

theorem neighbors_card (h : Good O) (p : 0 < M) (hK : IsCompact K) :
    ∃ B : ℕ, ∀ i : Index n O M, (neighbors K i).encard ≤ B := by
  obtain ⟨C,hC,s⟩ := patch_scaled (O := O) (M := M) hK (isCompact_singleton (x := 1))
  obtain ⟨T,hT,t⟩ := neighbors_finite_transition h p hK
  obtain ⟨N,f,test⟩ := residue_test (hC.inv.mul hC)
  have finite := hT.prod (Set.finite_univ (α := n → Fin N))
  refine ⟨_, fun i ↦ le_trans ?_ finite.cast_ncard_eq.ge⟩
  let z (j : Index n O M) := i.1.val⁻¹ * j.1.val
  have sc (j) (hj : j ∈ neighbors K i) : scaled i.2 j.2 (z j) ∈ C := by
    obtain ⟨g,hi,hj⟩ := hj
    exact s i j g hi 1 rfl (by simpa)
  have close {j k} (hj : j ∈ neighbors K i) (hk : k ∈ neighbors K i) (e : z j = z k) :
      scaled j.2 k.2 (1 : G n S) ∈ C⁻¹ * C := by
    have b := Set.mul_mem_mul (Set.inv_mem_inv.mpr (sc _ hj)) (sc _ hk)
    rwa [scaled_inv, scaled_mul, e, inv_mul_cancel] at b
  refine Set.encard_le_encard_of_injOn (f := fun j ↦ (z j, f j.2)) (fun j hj ↦ ⟨t i j hj, trivial⟩) ?_
  intro j hj k hk e
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  exact Prod.ext (Subtype.ext (mul_left_cancel e₁)) (test _ _ (close hj hk e₁) (close hk hj e₁.symm) e₂)

theorem height_bound (h : Good O) (p : 0 < M) (hK : IsCompact K) (hL : IsCompact L) :
    ∃ B : ℝ, 0 < B ∧ ∀ i j : Index n O M,
      ∀ g ∈ patch K i, ∀ u ∈ L, u*g ∈ patch K j →
        j.2.height ≤ B * i.2.height := by
  obtain ⟨C,hC,s⟩ := patch_scaled (O := O) (M := M) hK hL
  obtain ⟨B,hB,b⟩ := height_bound' h p hC.inv
  refine ⟨B,hB,fun i j g hi u hu hj ↦ b _ _ _ ?_ (i.1.property.allowed j.1.property).inv⟩
  rw [←scaled_inv]
  exact Set.inv_mem_inv.mpr (s i j g hi u hu hj)

/-! ## Arithmetic groups -/

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma stretch_mul_stretch (k l) (x y : G n S) :
    stretch k x * stretch l y = stretch (k+l) (x*y) := by
  rw [stretch_mul, mul_stretch, stretch_stretch]

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma IntegralAt.mul {N : ℕ} {k l : ℤ} (h : IntegralAt O M k v) (h' : IntegralAt O N l v') :
    IntegralAt O (M*N) (k+l) (v*v') := by
  rw [IntegralAt, ←stretch_mul_stretch, Units.val_mul, mul_smul, ←mul_smul_comm, ←smul_mul_assoc]
  exact O.matrix.mul_mem h h'

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma Allowed.mul {N : ℕ} (h : Allowed O M v) (h' : Allowed O N v') :
    Allowed O (M*N) (v*v') := by
  obtain ⟨k,a,b⟩ := h
  obtain ⟨l,c,d⟩ := h'
  exact ⟨_, a.mul c, by rw [mul_comm M, neg_add_rev, mul_inv_rev]; exact d.mul b⟩

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma frame_iff : Frame O M v ↔ ∃ k, IntegralAt O 1 k v ∧ IntegralAt O M (-k) v⁻¹ := by
  simp only [IntegralAt, one_smul, ←stretch_inv]
  constructor
  · rintro ⟨k,t,rfl,a,b⟩
    refine ⟨-k, ?_⟩
    rw [stretch_stretch, neg_add_cancel, stretch_zero]
    exact ⟨a,b⟩
  · rintro ⟨k,a,b⟩
    exact ⟨-k,_, by rw [stretch_stretch, neg_add_cancel, stretch_zero], a,b⟩

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma frame_one : Frame O M (1 : G n S) :=
  ⟨0, 1, (stretch_zero _).symm, O.matrix.one_mem, O.matrix.nsmul_mem (by simp) M⟩

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma Frame.toAllowed (h : Frame O M v) : Allowed O M v := by
  simpa using frame_one.allowed h

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma allowed_one : Allowed O M (1 : G n S) := frame_one.toAllowed

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma Allowed.mul_left (h : Allowed O 1 v) (h' : Allowed O M v') :
    Allowed O M (v*v') := by simpa using h.mul h'

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma Allowed.mul_frame (h : Allowed O 1 v) (h' : Frame O M v') : Frame O M (v*v') := by
  obtain ⟨k,a,b⟩ := h
  obtain ⟨l,c,d⟩ := frame_iff.mp h'
  exact frame_iff.mpr ⟨_, a.mul c, by rw [neg_add_rev, mul_inv_rev]; simpa using d.mul b⟩

variable (n O) in
def Global : Subgroup (G n S) where
  carrier := {z | ∃ M : ℕ, 0 < M ∧ Allowed O M z}
  one_mem' := ⟨1,by decide,allowed_one⟩
  inv_mem' := fun ⟨_,p,h⟩ ↦ ⟨_,p,h.inv⟩
  mul_mem' := fun ⟨_,p,h⟩ ⟨_,q,i⟩ ↦ ⟨_,Nat.mul_pos p q,h.mul i⟩

variable (n O) in
def Gamma : Subgroup (Global n O) where
  carrier := {z | Allowed O 1 z.val}
  one_mem' := allowed_one
  inv_mem' := Allowed.inv
  mul_mem' := Allowed.mul_left

variable (n O) in
abbrev incl : Global n O →* G n S := (Global n O).subtype

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma gamma_allowed (γ : Gamma n O) : Allowed O 1 (incl n O γ) := γ.property

def act (γ : Gamma n O) : Frames n O M ≃ Frames n O M where
  toFun v := ⟨_, (gamma_allowed γ).mul_frame v.property⟩
  invFun v := ⟨_, (gamma_allowed γ).inv.mul_frame v.property⟩
  left_inv _ := Subtype.ext (inv_mul_cancel_left _ _)
  right_inv _ := Subtype.ext (mul_inv_cancel_left _ _)

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma act_val (γ : Gamma n O) (v : Frames n O M) : (act γ v).val = incl n O γ * v.val := rfl

def label (p : 0 < M) (v : Frames n O M) : Global n O :=
  ⟨v.val⁻¹, M,p,v.property.toAllowed.inv⟩

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma label_act (p : 0 < M) (γ : Gamma n O) (v : Frames n O M) :
    label p (act γ v) = label p v * (γ.val)⁻¹ :=
  Subtype.ext (mul_inv_rev _ _)

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma label_injective (p : 0 < M) : Function.Injective (label p : Frames n O M → _) := by
  intro _ _ e
  exact Subtype.ext (inv_injective (congrArg Subtype.val e))

variable (n) in
omit [Nonempty n] [Nonempty S] in
lemma Good.countable_gamma (h : Good O) : Countable (Gamma n O) := by
  have c : {t : G n S | t.val ∈ O.matrix}.Countable := by
    apply (Set.countable_iUnion fun N : ℕ ↦
      ((h.finite_mat N).preimage Units.val_injective.injOn).countable).mono
    intro t ht
    obtain ⟨N,b⟩ := exists_nat_gt ‖t.val‖
    exact Set.mem_iUnion.mpr ⟨N,ht,b.le⟩
  let f (γ : Gamma n O) := incl n O γ
  have cr : (Set.range f).Countable := by
    apply (Set.countable_iUnion fun k ↦ c.image (stretch k)).mono
    rintro _ ⟨γ,rfl⟩
    obtain ⟨k,t,e,a,-⟩ := frame_iff.mpr (gamma_allowed γ)
    exact Set.mem_iUnion.mpr ⟨k,t,a,e.symm⟩
  have : Countable (Set.range f) := cr
  exact Function.Injective.countable (f := Set.rangeFactorization f)
    (fun _ _ e ↦ Subtype.ext (Subtype.ext (congrArg (fun a : Set.range f ↦ a.val) e)))

variable (n) in
omit [Nonempty S] in
lemma Good.mat_cover (h : Good O) :
    ∃ B : ℝ, ∀ x : A n S, ∃ y ∈ O.matrix, ‖x-y‖ ≤ B := by
  obtain ⟨C,_,cov⟩ := h.cover
  refine ⟨Fintype.card n * C, fun x ↦ ?_⟩
  choose y hy b using fun i j ↦ cov (x i j)
  exact ⟨Matrix.of y, hy, bound_entry _ C b⟩

omit [Fintype n] [Nonempty n] [DecidableEq n] [Fintype S] [Nonempty S] in
lemma nscale_inj (p : 0 < M) : Function.Injective (fun x : A n S ↦ M • x) := by
  simpa only [Nat.cast_smul_eq_nsmul] using
    smul_right_injective (A n S) (show (M:ℝ) ≠ 0 by positivity)

variable (n) in
omit [Nonempty S] in
lemma Good.residue (h : Good O) (p : 0 < M) :
    ∃ R : Set (A n S), R.Finite ∧
      ∀ x : A n S, M • x ∈ O.matrix → ∃ r ∈ R, ∃ y ∈ O.matrix, x - M • y = r := by
  obtain ⟨B,cov⟩ := h.mat_cover n
  refine ⟨_, (h.finite_mat (M*(M*B))).preimage (nscale_inj p).injOn, fun x hx ↦ ?_⟩
  obtain ⟨y,hy,b⟩ := cov ((M:ℝ)⁻¹ • x)
  refine ⟨_, ⟨?_,?_⟩, y, hy, rfl⟩
  · dsimp only
    rw [smul_sub]
    exact O.matrix.sub_mem hx (O.matrix.nsmul_mem (O.matrix.nsmul_mem hy _) _)
  · have eq : x - M • y = (M:ℝ) • ((M:ℝ)⁻¹ • x - y) := by
      rw [smul_sub, smul_inv_smul₀ (by positivity), Nat.cast_smul_eq_nsmul]
    dsimp only
    rw [eq, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, norm_smul, Real.norm_natCast]
    gcongr

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma congruent_int (x x' : G n S) (hi : M • x⁻¹.val ∈ O.matrix)
    {y y' : A n S} (hy : y ∈ O.matrix) (hy' : y' ∈ O.matrix)
    (e : x.val - M • y = x'.val - M • y') :
    (x⁻¹*x').val ∈ O.matrix := by
  have : x'.val = x.val + M • (y' - y) := by rw [smul_sub, ←add_sub_assoc, add_sub_right_comm, e, sub_add_cancel]
  rw [Units.val_mul, this, mul_add, Units.inv_mul, mul_smul_comm, ←smul_mul_assoc]
  exact O.matrix.add_mem O.matrix.one_mem (O.matrix.mul_mem hi (O.matrix.sub_mem hy' hy))

omit [Nonempty S] in
lemma Good.cosets (h : Good O) (p : 0 < M) {I : Type} (z : I → Global n O)
    (hz : ∀ i, Allowed O M (z i).val) :
    (Set.range (fun i ↦ (z i : Global n O ⧸ Gamma n O))).Finite := by
  let q (i) := (z i : Global n O ⧸ Gamma n O)
  choose k a b using hz
  let x i := stretch (k i) (z i).val
  obtain ⟨R,hR,res⟩ := h.residue n p
  choose r hr y hy eq using fun i ↦ res (x i).val (a i)
  have aux {i j} (e : r i = r j) :
      IntegralAt O 1 (-k i + k j) ((z i).val⁻¹ * (z j).val) := by
    rw [IntegralAt, ←stretch_mul_stretch, ←stretch_inv, one_smul]
    have bi := b i
    rw [IntegralAt, ←stretch_inv] at bi
    exact congruent_int _ _ bi (hy i) (hy j) ((eq i).trans (e.trans (eq j).symm))
  have eqcos {i j} (e : r i = r j) : q i = q j := by
    apply QuotientGroup.eq.mpr
    change Allowed O 1 ((z i).val⁻¹ * (z j).val)
    exact ⟨_, aux e, by rw [neg_add_rev, neg_neg, mul_inv_rev, inv_inv]; exact aux e.symm⟩
  have : Finite R := hR
  choose t et using show ∀ j : Set.range q, ∃ i, q i = j from fun j ↦ j.property
  suffices Finite (Set.range q) from this
  exact Finite.of_injective (fun j ↦ (⟨r (t j), hr (t j)⟩ : R)) fun i j e ↦
    Subtype.ext ((et i).symm.trans ((eqcos (congrArg Subtype.val e)).trans (et j)))

omit [Nonempty S] in
lemma Good.hecke (h : Good O) (z : Global n O) :
    (Set.range (fun a : Gamma n O ↦ ((a.val*z : Global n O) : Global n O ⧸ Gamma n O))).Finite := by
  obtain ⟨_,p,b⟩ := z.property
  refine h.cosets p (fun a : Gamma n O ↦ a.val*z) ?_
  intro a
  rw [Subgroup.coe_mul]
  exact Allowed.mul_left a.property b

variable (n) in
omit [Nonempty S] in
theorem Good.reps (h : Good O) (p : 0 < M) :
    ∃ (D : Type) (_ : Finite D) (rep : D → Frames n O M),
      Function.Bijective (fun x : Gamma n O × D ↦ act x.1 (rep x.2)) := by
  let q (v : Frames n O M) := (label p v : Global n O ⧸ Gamma n O)
  have qa (γ : Gamma n O) (v : Frames n O M) : q (act γ v) = q v := by
    refine Eq.symm (QuotientGroup.eq.mpr ?_)
    rw [label_act, inv_mul_cancel_left]
    exact (Gamma n O).inv_mem γ.property
  have f : (Set.range q).Finite :=
    h.cosets p (label p) (fun v ↦ v.property.toAllowed.inv)
  choose rep eq using show ∀ j : Set.range q, ∃ v, q v = j from fun j ↦ j.property
  refine ⟨Set.range q, f, rep, ?_, ?_⟩
  · rintro ⟨γ,i⟩ ⟨δ,j⟩ (e : act γ (rep i) = act δ (rep j))
    have ij : i = j := by
      apply Subtype.ext
      rw [←eq, ←eq, ←qa γ, e, qa]
    subst j
    have ee := congrArg (label p) e
    rw [label_act,label_act] at ee
    rw [show γ = δ from Subtype.ext (inv_injective (mul_left_cancel ee))]
  · intro v
    let i : Set.range q := ⟨q v,_,rfl⟩
    let γ : Gamma n O := ⟨_,QuotientGroup.eq.mp (eq i).symm⟩
    refine ⟨(γ,i), label_injective p ?_⟩
    rw [label_act]
    change _ * ((label p v)⁻¹ * label p (rep i))⁻¹ = _
    rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]

omit [Nonempty S] in
lemma Good.clear_inv (h : Good O) (x : G n S) (hx : x.val ∈ O.matrix) :
    ∃ N : ℕ, 0 < N ∧ N • x⁻¹.val ∈ O.matrix := by
  obtain ⟨B,cov⟩ := h.mat_cover n
  choose y hy b using fun r : ℕ ↦ cov (r • x⁻¹.val)
  let e (r : ℕ) := r • x⁻¹.val - y r
  let f r := x.val * e r
  have fin : (Set.range f).Finite := by
    apply (h.finite_mat (‖x.val‖ * B)).subset
    rintro _ ⟨r,rfl⟩
    refine ⟨?_, (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (b r) (norm_nonneg _))⟩
    unfold f e
    rw [mul_sub, mul_smul_comm, Units.mul_inv]
    exact O.matrix.sub_mem (O.matrix.nsmul_mem O.matrix.one_mem _) (O.matrix.mul_mem hx (hy r))
  obtain ⟨i,j,lt,eq⟩ : ∃ i j, i < j ∧ f i = f j := by
    by_contra! bad
    have inj : Function.Injective f := by
      intro i j hf
      exact le_antisymm (not_lt.mp fun l ↦ bad _ _ l hf.symm) (not_lt.mp fun l ↦ bad _ _ l hf)
    exact (Set.infinite_range_of_injective inj) fin
  have ee : e j = e i := x.isUnit.mul_right_inj.mp eq.symm
  unfold e at ee
  have s := sub_eq_zero.mpr ee
  rw [sub_sub_sub_comm] at s
  refine ⟨j-i,by omega,?_⟩
  rw [sub_nsmul _ lt.le, ← sub_eq_add_neg, sub_eq_zero.mp s]
  exact O.matrix.sub_mem (hy j) (hy i)

omit [Nonempty S] in
lemma Good.global_of_int (h : Good O) (x : G n S) (k)
    (hx : (stretch k x).val ∈ O.matrix) : x ∈ Global n O := by
  obtain ⟨N,p,a⟩ := h.clear_inv _ hx
  have f : Frame O N x := ⟨-k,_, by rw [stretch_stretch, neg_add_cancel, stretch_zero], hx,a⟩
  exact ⟨_,p,f.toAllowed⟩

variable (n) in
omit [Nonempty S] in
theorem Good.dense (h : Good O) : DenseRange (incl n O) := by
  obtain ⟨B,cov⟩ := h.mat_cover n
  intro g
  rw [mem_closure_iff]
  intro U hU hg
  have emb : Topology.IsOpenEmbedding (Units.val : G n S → _) := Units.isOpenEmbedding_val
  obtain ⟨ε,hε,b⟩ := Metric.isOpen_iff.mp (emb.isOpenMap U hU) g.val (Set.mem_image_of_mem _ hg)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (B/ε) (show (1:ℝ) < 4 by norm_num)
  let c := four k
  have hc : 0 < c := four_pos _
  have l : B < ε*c := by simpa [c,four,mul_comm] using (div_lt_iff₀ hε).mp hk
  obtain ⟨y,hy,e⟩ := cov (c • g.val)
  let a := c⁻¹ • y
  have ca : c • a = y := smul_inv_smul₀ hc.ne' y
  have m : a ∈ Metric.ball g.val ε := by
    rw [←ca, ←smul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_comm] at e
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact lt_of_mul_lt_mul_right (e.trans_lt l) hc.le
  obtain ⟨x,hx,eq⟩ := b m
  have hxy : (stretch k x).val = y := by rw [stretch_val, eq]; exact ca
  exact ⟨x,hx,⟨x,h.global_of_int x k (hxy.symm ▸ hy)⟩,rfl⟩

/-! ### Relation to matrices over the number field -/

variable {D F : Type} [CommRing D] [Field F] [CharZero F]

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma global_den (z : Global n O) :
    ∃ D : ℕ, 0 < D ∧ D • z.val.val ∈ O.matrix := by
  obtain ⟨M,p,k,a,-⟩ := z.property
  exact ⟨4 ^ k.toNat * M,by positivity,a.den (by omega)⟩

omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma global_mat (f : F →+* R S) (h : O ≤ f.range) (z : Global n O) :
    ∃ x, f.mapMatrix x = z.val.val := by
  obtain ⟨M,p,a⟩ := global_den z
  have im (i j : n) : ∃ x, f x = M • z.val.val i j := h (a i j)
  choose y e using im
  let x := Matrix.of y
  have eq : f.mapMatrix x = M • z.val.val := Matrix.ext e
  refine ⟨(M : F)⁻¹ • x, nscale_inj p ?_⟩
  dsimp only
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul F, smul_inv_smul₀ (Nat.cast_ne_zero.mpr p.ne'), eq]

variable (n) in
omit [Nonempty n] [Fintype S] in
lemma global_map (f : F →+* R S) (h : O ≤ f.range) :
    ∃ φ : Global n O →* GL n F, ∀ z, GeneralLinearGroup.map f (φ z) = z.val := by
  choose x e using global_mat (n := n) f h
  have inj : Function.Injective (f.mapMatrix (m := n)) :=
    fun _ _ eq ↦ Matrix.ext fun i j ↦ f.injective (Matrix.ext_iff.mpr eq i j)
  let m : Global n O →* Matrix n n F := {
    toFun := x
    map_one' := inj (by rw [e,map_one]; rfl)
    map_mul' := fun _ _ ↦ inj (by rw [e,map_mul,e,e]; rfl) }
  exact ⟨m.toHomUnits,fun z ↦ Units.ext (e z)⟩

variable (n) in
omit [Nonempty n] [Fintype S] [Nonempty S] in
lemma gamma_map (j : D →+* R S) (h : j.range ≤ O) :
    ∃ ψ : GL n D →* Gamma n O, ∀ a, incl n O (ψ a) = GeneralLinearGroup.map j a := by
  let g := GeneralLinearGroup.map (n := n) j
  have int (a) : (g a).val ∈ O.matrix := fun _ _ ↦ h ⟨_,rfl⟩
  have al (a) := Allowed.of_int (int a) (by rw [←map_inv]; exact int _)
  let m := g.codRestrict (Global n O) fun a ↦ ⟨1,by decide,al a⟩
  exact ⟨m.codRestrict (Gamma n O) al,fun _ ↦ rfl⟩

variable (n) in
omit [Nonempty n] [Fintype S] in
theorem global_square (f : F →+* R S) (g : D →+* F) (h : (f.comp g).range = O) :
    ∃ (φ : Global n O →* GL n F) (ψ : GL n D →* Gamma n O),
      (∀ a, φ (ψ a) = GeneralLinearGroup.map g a) ∧
      (∀ a, incl n O (ψ a) = GeneralLinearGroup.map (f.comp g) a) := by
  have inc : O ≤ f.range := by
    rw [←h]
    rintro _ ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  obtain ⟨φ,hφ⟩ := global_map n f inc
  obtain ⟨ψ,hψ⟩ := gamma_map n (f.comp g) h.le
  refine ⟨φ,ψ,fun a ↦ ?_,hψ⟩
  have e := (hφ (ψ a)).trans (hψ a)
  exact Units.ext (Matrix.ext fun i j ↦ f.injective (Matrix.ext_iff.mpr (congrArg Units.val e) i j))

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Borel.Reduction
