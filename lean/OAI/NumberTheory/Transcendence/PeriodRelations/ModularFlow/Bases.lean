module

public import OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Basic
public import OAI.NumberTheory.Transcendence.Tensor.Price.Basic

/-!
# Greedy bases, code properties, box, sweep and flux identity

For single tiles we record what we need in sweeping:

* The parameters generating words are unique, with bits counting pivot ports.
* A nonpivot symbol of a word is determined by earlier pivots.
* Symbols at a check are determined by nonpivot symbols and syndrome.

Then we have boxes of many tiles, adding checks. The sweep lemma acts as
injectivity, allowing us to recover boundary symbols from partial data.
The `route` bijection also handles surjectivity: here we allow all possible
syndromes, use sweep at syndrome zero, and conclude by additivity and
counting.

Finally, `flux` is the flux identity of the box (pointwise form).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

open Tensor Tensor.Flat TensorCost
open scoped Classical RealInnerProductSpace

namespace Block

variable (B : Block) (g : Plane)

lemma irrefl (i) : ¬ B.earlier g i i := by simp [earlier]

lemma trans {k j i} : B.earlier g k j → B.earlier g j i → B.earlier g k i := by
  unfold earlier
  grind

lemma dual {j i} (hne : j ≠ i) (h : ¬ B.earlier g i j) : B.earlier g j i := by
  rcases lt_trichotomy ⟪B.site i, g⟫ ⟪B.site j, g⟫ with h1|h1|h1
  · exact .inl h1
  · exact .inr ⟨h1, lt_of_le_of_ne
      (le_of_not_gt fun t => h (.inr ⟨h1.symm, t⟩)) (B.tie.injective.ne hne)⟩
  · exact (h (.inl h1)).elim

/-- Position (lower earlier). -/
def pos (i : Fin B.m) : ℕ := (Finset.univ.filter fun j => B.earlier g j i).card

lemma lt {j i} (h : B.earlier g j i) : B.pos g j < B.pos g i := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j, by simpa, by simp [B.irrefl]⟩
  · intro k
    simpa using fun hk => B.trans g hk h

def pivots : Finset (Fin B.m) := Finset.univ.filter (B.pivot g)

@[simp] lemma mem_pivots (i) : i ∈ B.pivots g ↔ B.pivot g i := by simp [pivots]

open Submodule

lemma indep (S : Finset (Fin B.m)) (hs : S ⊆ B.pivots g) :
    LinearIndepOn ℚ B.col S := by
  induction S using Finset.strongInductionOn with | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  obtain ⟨i, hi, last⟩ := S.exists_max_image (B.pos g) h
  rw [← Finset.insert_erase hi, Finset.coe_insert]
  refine (ih _ (Finset.erase_ssubset hi) ((Finset.erase_subset ..).trans hs)).insert ?_
  intro hw
  refine (B.mem_pivots g i).mp (hs hi)
    (span_mono (Set.image_mono ?_) hw)
  intro j hj
  obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
  exact B.dual g hne fun h => (last j hj).not_gt (B.lt g h)

lemma depend (V : Submodule ℚ (Fin B.k → ℚ)) (i : Fin B.m)
    (h : ∀ j, B.pos g j ≤ B.pos g i → B.pivot g j → B.col j ∈ V) :
    B.col i ∈ V := by
  induction i using (measure (B.pos g)).wf.induction with | _ i ih =>
  by_cases p : B.pivot g i
  · exact h i le_rfl p
  refine (span_le.mpr ?_ : span ℚ (B.col '' {j| B.earlier g j i}) ≤ V) (not_not.mp p)
  rintro _ ⟨j, hj, rfl⟩
  exact ih j (B.lt g hj) fun k hk => h k (hk.trans (B.lt g hj).le)

lemma card : (B.pivots g).card = B.k := by
  let v := fun i : B.pivots g => B.col i
  let M : Matrix (Fin B.k) (Fin B.m) ℚ := .of (fun r i => ↑(B.M r i))
  have e : span ℚ (Set.range M.col) = span ℚ (Set.range v) := by
    apply le_antisymm
    · refine span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact B.depend g _ i (fun j _ p => subset_span ⟨⟨j, by simpa⟩, rfl⟩)
    · exact span_mono (Set.range_comp_subset_range (Subtype.val : B.pivots g → _) M.col)
  have h : LinearIndependent ℚ v := B.indep g _ le_rfl
  have eq := (M.rank_eq_finrank_span_cols).symm.trans M.rank_eq_finrank_span_row
  rw [e, finrank_span_eq_card h,
    finrank_span_eq_card (show LinearIndependent ℚ M.row from B.rank)] at eq
  simpa only [Fintype.card_coe, Fintype.card_fin] using eq

def enum := (B.pivots g).orderIsoOfFin (B.card g)

def colIndex : Fin B.k ↪o Fin B.m :=
  (B.enum g).toOrderEmbedding.trans (OrderEmbedding.subtype _)

lemma pivot_col (r) : B.pivot g (B.colIndex g r) :=
  (B.mem_pivots g _).mp (B.enum g r).prop

lemma exists_col {i} (p : B.pivot g i) : ∃ r, B.colIndex g r = i := by
  obtain ⟨r, e⟩ := (B.enum g).surjective ⟨i, by simpa⟩
  exact ⟨r, congrArg Subtype.val e⟩

def U := B.M.submatrix id (B.colIndex g)

lemma unit : IsUnit (B.U g).det := by
  let M := (Int.castRingHom ℚ).mapMatrix (B.U g)
  have hi : LinearIndependent ℚ M.col :=
    (B.indep g _ le_rfl).linearIndependent.comp _ (B.enum g).injective
  have ne : (B.U g).det ≠ 0 := by
    have h := (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hi)
    intro e
    exact h.ne_zero (by unfold M; rw [← RingHom.map_det, e, map_zero])
  change IsUnit (B.M.submatrix id (B.colIndex g)).det
  rcases B.minors _ ne with e|e <;> rw [e] <;> simp

/-- Reduced generator matrix (pivot columns identity). -/
def R : Matrix (Fin B.k) (Fin B.m) ℤ := (B.U g)⁻¹ * B.M

lemma R_pivot (r s) :
    B.R g r (B.colIndex g s) = if r = s then 1 else 0 := by
  change ((B.U g)⁻¹ * B.U g) r s = _
  rw [Matrix.nonsing_inv_mul _ (B.unit g), Matrix.one_apply]

lemma lt_of_mem {i} (p : ¬ B.pivot g i) (r) (h : B.R g r i ≠ 0) :
    B.pos g (B.colIndex g r) < B.pos g i := by
  let L := (LinearMap.proj r).comp ((B.U g)⁻¹.map (Int.castRingHom ℚ)).mulVecLin
  have e (j) : B.col j ∈ LinearMap.ker L ↔ B.R g r j = 0 := by
    rw [LinearMap.mem_ker, ← Int.cast_eq_zero (α := ℚ)]
    simp only [R, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]; rfl
  suffices earlier : B.earlier g (B.colIndex g r) i from B.lt g earlier
  by_contra late
  have ne : i ≠ B.colIndex g r := by rintro rfl; exact p (B.pivot_col g r)
  have lt := B.lt g (B.dual g ne late)
  apply h
  refine (e i).mp (B.depend g _ _ ?_)
  intro j hj piv
  obtain ⟨s, rfl⟩ := B.exists_col g piv
  rw [e, B.R_pivot, ite_eq_right]
  rintro rfl; exact lt.not_ge hj

section

variable {m k l D : Type} [Fintype k] [Fintype l] [AddCommGroup D]

def act (M : Matrix m k ℤ) : (k → D) →+ (m → D) where
  toFun x i := ∑ j, M i j • x j
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [Finset.sum_add_distrib]

lemma act_apply (M : Matrix m k ℤ) (x : k → D) (i) :
    act M x i = ∑ j, M i j • x j := rfl

lemma act_mul (M : Matrix m k ℤ) (N : Matrix k l ℤ) (x : l → D) :
    act (M * N) x = act M (act N x) := by
  ext
  simp only [act_apply, Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
  exact Finset.sum_comm

lemma act_one [DecidableEq k] (x : k → D) :
    act (1 : Matrix k k ℤ) x = x := by
  ext; simp [act_apply, Matrix.one_apply, ite_smul]

end

open scoped Matrix

def encode : (Fin B.k → B.D) →+ (Fin B.m → B.D) := act B.Mᵀ

lemma ker_encode (q) (h : B.encode q = 0) : q = 0 := by
  have h₁ : act (B.U 0)ᵀ q = 0 := funext (fun r => congrFun h (B.colIndex 0 r))
  rw [← act_one q, ← Matrix.transpose_one,
    ← Matrix.mul_nonsing_inv _ (B.unit 0), Matrix.transpose_mul, act_mul, h₁, map_zero]

lemma encode_dep (q) {i} (p : ¬ B.pivot g i)
    (prev : ∀ j, B.pos g j < B.pos g i → B.encode q j = 0) :
    B.encode q i = 0 := by
  have m : B.M = B.U g * B.R g := by
    rw [R, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (B.unit g), Matrix.one_mul]
  rw [encode, m, Matrix.transpose_mul, act_mul, act_apply]
  apply Finset.sum_eq_zero
  intro r _
  change B.R g r i • B.encode q (B.colIndex g r) = 0
  by_cases h : B.R g r i = 0
  · rw [h, zero_smul]
  rw [prev _ (B.lt_of_mem g p r h), smul_zero]

lemma check (y : Fin B.m → B.D) (h : act B.M y = 0)
    (np : ∀ i, ¬ B.pivot g i → y i = 0) :
    y = 0 := by
  have e : act (B.R g) y = 0 := by rw [R, act_mul, h, map_zero]
  funext i
  by_cases p : B.pivot g i
  · obtain ⟨r, rfl⟩ := B.exists_col g p
    have h₁ := congrFun e r
    rw [act_apply, Finset.sum_eq_single_of_mem (B.colIndex g r) (Finset.mem_univ _)] at h₁
    · rwa [B.R_pivot, ite_eq_left rfl, one_smul] at h₁
    · intro j _ ne
      by_cases pj : B.pivot g j
      · obtain ⟨s, rfl⟩ := B.exists_col g pj
        rw [B.R_pivot, ite_eq_right (by rintro rfl; contradiction), zero_smul]
      rw [np _ pj, smul_zero]
  exact np i p

end Block

namespace Tile

variable (T : Tile) (g : Plane)

abbrev Params := ∀ b, Fin (T.block b).k → (T.block b).D

def encode : T.Params →+ T.X where
  toFun q i := (T.block i.1).encode (q i.1) i.2
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def syn : T.X →+ T.Params where
  toFun x b := Block.act (T.block b).M (fun i => x ⟨b, i⟩)
  map_zero' := funext (fun _ => map_zero _)
  map_add' _ _ := funext (fun _ => map_add _ _ _)

lemma word_iff (x) : T.word x ↔ x ∈ T.encode.range := by
  constructor
  · intro h
    choose p hp using h
    exact ⟨p, funext (fun i => (hp i.1 i.2).symm)⟩
  · rintro ⟨p, rfl⟩ b
    exact ⟨p b, fun _ => rfl⟩

lemma encode_inj : Function.Injective T.encode := by
  rw [injective_iff_map_eq_zero T.encode]
  exact fun _ h => funext (fun b =>
    (T.block b).ker_encode _ (funext fun i => congrFun h ⟨b, i⟩))

def pos (i : T.Port) : ℕ := (T.block i.1).pos g i.2

lemma encode_dep (q) {i} (p : ¬ T.pivot g i)
    (prev : ∀ j, T.pos g j < T.pos g i → T.encode q j = 0) :
    T.encode q i = 0 :=
  (T.block i.1).encode_dep g (q i.1) p fun j => prev ⟨_, j⟩

lemma check (x) (h : T.syn x = 0) (np : ∀ i, ¬ T.pivot g i → x i = 0) :
    x = 0 := by
  funext i
  exact congrFun ((T.block i.1).check g (fun j => x ⟨_, j⟩)
    (congrFun h i.1) (fun j => np ⟨_, j⟩)) i.2

lemma pivot_bits :
    (∑ i, if T.pivot g i then bits (T.D i) else 0) = bits T.Params := by
  rw [Fintype.sum_sigma, bits_pi]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  change (∑ j, if (T.block b).pivot g j then bits (T.block b).D else 0) = _
  rw [bits_fun, ← Finset.sum_filter, Finset.sum_const, ← Block.pivots, Block.card]
  simp

lemma nonpivot_bits :
    (∑ i, if T.pivot g i then 0 else bits (T.D i)) =
      (∑ i, bits (T.D i)) - bits T.Params := by
  rw [← T.pivot_bits g, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

end Tile

/-! ## The box -/

namespace Tile

variable (T : Tile) (R : ℕ)

abbrev Grid := T.Port → Fin R
abbrev Outer := T.Grid (R+1)

variable {T R}

/-- A center z's port-i connection is to z + eᵢ. -/
def step (i : T.Port) (z : T.Grid R) : T.Outer R :=
  fun j => if j = i then (z j).succ else (z j).castSucc

lemma step_inj (i : T.Port) : Function.Injective (step (R := R) i) := by
  intro z z' e
  funext j
  have := congrFun e j
  rw [step, step] at this
  split at this <;> simpa

/-- Map grid with given generator vectors. -/
def loc {E : Type} [AddCommMonoid E] (x : T.Port → E) (z : T.Grid R) : E :=
  ∑ i, (z i).val • x i

lemma loc_step {E : Type} [AddCommMonoid E] (x : T.Port → E)
    (i : T.Port) (z : T.Grid R) :
    loc x (step i z) = loc x z + x i := by
  have h : (∑ j, if j = i then x j else 0) = x i := by simp
  rw [loc, loc, ← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j = i <;> simp [step, hj, add_smul]

variable (T R)

/-- Boundary ports, i.e. unmatched ports of the checks. -/
abbrev Face := Σ i : T.Port, { y : T.Outer R // y ∉ Set.range (step i) }
abbrev Rim := ∀ f : T.Face R, T.D f.1

variable {T R}

/-- Rewire symbols (from tiles and boundary) to checks. -/
def patch (x : T.Grid R → T.X) (b : T.Rim R) (y : T.Outer R) : T.X :=
  fun i => if h : y ∈ Set.range (step i) then x h.choose i else b ⟨i, ⟨y, h⟩⟩

variable {x : T.Grid R → T.X} {b : T.Rim R}

lemma patch_hit (z : T.Grid R) (i : T.Port) :
    patch x b (step i z) i = x z i := by
  unfold patch
  split
  next h => rw [step_inj i h.choose_spec]
  next h => exact (h ⟨z, rfl⟩).elim

lemma patch_out (f : T.Face R) :
    patch x b f.2.val f.1 = b f :=
  dite_eq_right f.2.prop

lemma patch_sub (x x' : T.Grid R → T.X) (b b' : T.Rim R) (y) :
    patch (x-x') (b-b') y = patch x b y - patch x' b' y := by
  ext; simp only [patch, Pi.sub_apply]; split <;> rfl

/-- Check constraints. -/
def ok (x : T.Grid R → T.X) (b : T.Rim R) : Prop :=
  ∀ y, T.syn (patch x b y) = 0

lemma sweep (hx : ∀ z, T.word (x z)) (h : ok x b) (g : Plane)
    (hb : ∀ f : T.Face R, ¬ T.pivot g f.1 → b f = 0) :
    x = 0 ∧ b = 0 := by
  have all (y) : patch x b y = 0 := by
    induction y using (measure (loc (T.pos g))).wf.induction with | _ y ih =>
    refine T.check g _ (h y) (fun i np => ?_)
    by_cases hit : y ∈ Set.range (step i)
    · obtain ⟨z, rfl⟩ := hit
      rw [patch_hit]
      obtain ⟨q, e⟩ := (T.word_iff _).mp (hx z)
      rw [← e]
      apply T.encode_dep g q np
      intro j hj
      rw [e, ← patch_hit (x := x) (b := b), ih]; exact rfl
      change loc (T.pos g) _ < loc (T.pos g) _
      rw [loc_step, loc_step]
      gcongr
    · exact (patch_out ⟨i, y, hit⟩).trans (hb _ np)
  constructor
  · funext z i; rw [← patch_hit (x := x) (b := b), all]; rfl
  · funext f; rw [← patch_out (x := x) (b := b), all]; rfl

lemma sep {x'} (h : ok x b) (h' : ok x' b) (diff : ∀ z, T.word (x z - x' z)) :
    x = x' := by
  have hw : ok (x-x') (b-b) := by intro y; rw [patch_sub, map_sub, h, h', sub_self]
  exact sub_eq_zero.mp (sweep diff hw 0 (by simp)).1

variable (T R)

lemma sum_face (a : T.Port → T.Outer R → ℝ) :
    (∑ f : T.Face R, a f.1 f.2.val) =
    (∑ y, ∑ i, a i y) - ∑ z : T.Grid R, ∑ i, a i (step i z) := by
  rw [Fintype.sum_sigma, Finset.sum_comm (f := fun y i => a i y),
    Finset.sum_comm (f := fun z i => a i (step i z)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ Set.range (step i)) (a i)]
  rw [eq_sub_iff_add_eq, add_comm]
  refine congrArg₂ (·+·) ?_ rfl
  refine @Fintype.sum_bijective _ _ ℝ _
    (Subtype.fintype (fun x => x ∈ Set.range (step i))) _ (fun z => ⟨step i z, z, rfl⟩) ?_ _ _ (fun _ => rfl)
  exact (Equiv.ofInjective _ (step_inj i)).bijective

def vol : ℝ := Fintype.card (T.Grid R)
def skin : ℝ := T.vol (R+1) - T.vol R

lemma sum_face' (a : T.Port → ℝ) :
    (∑ f : T.Face R, a f.1) = T.skin R * ∑ i, a i := by
  simpa [skin, vol, sub_mul] using T.sum_face R (fun i _ => a i)

lemma card_face : (Fintype.card (T.Face R) : ℝ) = T.skin R * Fintype.card T.Port := by
  simpa using T.sum_face' R (fun _ => 1)

def solutions (b : T.Rim R) := ∃ x, (∀ z, T.word (x z)) ∧ ok x b

abbrev Sol := { b // T.solutions R b }

lemma solutions_zero : T.solutions R 0 := by
  refine ⟨0, fun z => (T.word_iff _).mpr (zero_mem _), fun y => ?_⟩
  simpa using congrArg T.syn (patch_sub (T := T) 0 0 0 0 y)

instance : Nonempty (T.Sol R) := ⟨0, T.solutions_zero R⟩

variable (g : Plane)

abbrev Free := ∀ f : {f : T.Face R // ¬ T.pivot g f.1}, T.D f.val.1

def take (b : T.Rim R) : T.Free R g := fun f => b f.val

lemma free_bits :
    bits (T.Free R g) = ∑ f : T.Face R, if T.pivot g f.1 then 0 else bits (T.D f.1) := by
  simp_rw [← ite_not (p := T.pivot g _)]
  rw [bits_pi, ← Finset.sum_filter]
  symm; apply Finset.sum_subtype; simp

def route (p : (T.Grid R → T.Params) × T.Rim R) :
    (T.Outer R → T.Params) × T.Free R g :=
  (fun y => T.syn (patch (fun z => T.encode (p.1 z)) p.2 y), T.take R g p.2)

lemma route_bij : Function.Bijective (T.route R g) := by
  let := Fintype.ofFinite (T.Free R g)
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨p, b⟩ ⟨p', b'⟩ e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    let x := fun z => T.encode (p z)
    let x' := fun z => T.encode (p' z)
    have hx (z) : T.word ((x-x') z) :=
      (T.word_iff _).mpr ⟨_, map_sub T.encode _ _⟩
    have hw : ok (x-x') (b-b') :=
      fun y => by rw [patch_sub, map_sub]; exact sub_eq_zero.mpr (congrFun e₁ y)
    obtain ⟨hz, hb⟩ := sweep hx hw g fun f np => sub_eq_zero.mpr (congrFun e₂ ⟨f, np⟩)
    exact Prod.ext (funext fun z => T.encode_inj (congrFun (sub_eq_zero.mp hz) z))
      (sub_eq_zero.mp hb)
  · rw [← Nat.cast_inj (R := ℝ), ← rpow_bits, ← rpow_bits]
    refine congrArg _ ?_
    rw [bits_prod, bits_prod, free_bits,
      T.sum_face' R (fun i => if T.pivot g i then 0 else bits (T.D i)),
      T.nonpivot_bits g, bits_fun, bits_fun]
    have er : bits (T.Rim R) = _ :=
      (bits_pi _).trans (T.sum_face' R (fun i => bits (T.D i)))
    rw [er]
    simp only [skin, vol, Outer, Nat.card_eq_fintype_card]
    ring

lemma sol_inj (b b' : T.Sol R)
    (h : ∀ f : T.Face R, ¬ T.pivot g f.1 → b.val f = b'.val f) : b = b' := by
  obtain ⟨x, xw, xo⟩ := b.prop
  obtain ⟨y, yw, yo⟩ := b'.prop
  apply Subtype.ext
  apply sub_eq_zero.mp
  refine (sweep (x := x-y) (b := b.val-b'.val) (fun z => ?_) (fun c => ?_) g
    (fun f np => sub_eq_zero.mpr (h f np))).2
  · exact (T.word_iff _).mpr (sub_mem ((T.word_iff _).mp (xw z)) ((T.word_iff _).mp (yw z)))
  · rw [patch_sub, map_sub, xo, yo, sub_self]

lemma sol_bits :
    bits (T.Sol R) = ∑ f : T.Face R, if T.pivot g f.1 then 0 else bits (T.D f.1) := by
  have e : Function.Bijective (fun b : T.Sol R => T.take R g b.val) := by
    refine ⟨fun _ _ e => T.sol_inj R g _ _ (fun f np => congrFun e ⟨f, np⟩), fun u => ?_⟩
    obtain ⟨⟨p, b⟩, e⟩ := (T.route_bij R g).surjective (0, u)
    obtain ⟨sync, out⟩ := Prod.mk.inj e
    exact ⟨⟨b, fun z => T.encode (p z), fun z => (T.word_iff _).mpr ⟨_, rfl⟩,
      fun y => congrFun sync y⟩, out⟩
  rw [← free_bits, bits, bits, Nat.card_congr (Equiv.ofBijective _ e)]

def face (f : T.Face R) := loc T.site f.2.val
def radius := ∑ i, ‖T.site i‖

lemma radius_nn : 0 ≤ T.radius := by unfold radius; positivity

lemma face_bound (f : T.Face R) : ‖T.face R f‖ ≤ R * T.radius := by
  rw [face, radius, loc, Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  apply le_trans (norm_nsmul_le ..)
  gcongr
  exact Nat.lt_succ_iff.mp (f.2.val i).isLt

lemma vol_nn : 0 ≤ T.vol R := by unfold vol; positivity

lemma vol_eq : T.vol R = (R : ℝ) ^ Fintype.card T.Port := by simp [vol, Grid]

lemma skin_nn : 0 ≤ T.skin R := by
  rw [skin, vol_eq, vol_eq, sub_nonneg]
  gcongr; omega

def skinConst : ℝ := 3 ^ Fintype.card T.Port

lemma skin_bound (hr : 1 ≤ R) :
    R * T.skin R ≤ T.vol R * T.skinConst := by
  rw [skin, vol_eq, vol_eq, skinConst, Nat.cast_add, Nat.cast_one]
  generalize Fintype.card T.Port = d
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hr
  induction d with
  | zero => simp
  | succ d ih =>
    have eq (r : ℝ) : r*((r+1)^(d+1) - r^(d+1)) =
        (r+1)*(r*((r+1)^d-r^d)) + r^(d+1) := by ring
    rw [eq]
    apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left ih (by positivity)) _)
    simp only [pow_succ]
    linarith only [
      mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ (R:ℝ)^d * (3:ℝ)^d by positivity),
      mul_le_mul_of_nonneg_left (one_le_pow₀ (show (1:ℝ) ≤ 3 by norm_num) (n := d))
        (show (0:ℝ) ≤ (R:ℝ)^d * R by positivity)]

/-- Boundary flux identity modulo a linear form (of mean zero). -/
lemma flux :
    ∃ e : Plane, ∀ g : Plane,
      (∑ f : T.Face R, (if T.pivot g f.1 then 0 else bits (T.D f.1)) *
        ⟪T.face R f, g⟫) = T.vol R * T.weight g + ⟪e, g⟫ := by
  let openBits := (∑ i, bits (T.D i)) - bits T.Params
  let moment := ∑ i, bits (T.D i) • T.site i
  refine ⟨openBits • ((∑ y : T.Outer R, loc T.site y) -
    ∑ z : T.Grid R, loc T.site z) - T.vol R • moment, fun g => ?_⟩
  let c i := if T.pivot g i then 0 else bits (T.D i)
  have csum : (∑ i, c i) = openBits := T.nonpivot_bits g
  have orig : (∑ i, c i * ⟪T.site i, g⟫) = ⟪moment, g⟫ - T.weight g := by
    rw [weight, show moment = ∑ i, bits (T.D i) • T.site i from rfl, sum_inner, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : T.pivot g i <;> simp [c, h, real_inner_smul_left]
  unfold face
  rw [T.sum_face R (fun i y => c i * ⟪loc T.site y, g⟫)]
  simp_rw [loc_step, inner_add_left, mul_add, Finset.sum_add_distrib]
  simp only [orig, ← Finset.sum_mul, csum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, inner_sub_left, real_inner_smul_left, sum_inner, vol]
  ring

end Tile
end OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow
