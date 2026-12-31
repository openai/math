module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin.Cell

/-! Hard scalar uniqueness at a prime, once tangent image invariant. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin

open ArithmeticIntersections Arith Patch TimeGroup

variable (q : Nat.Primes)

private def count := ⌊125 * logPrime q⌋₊

private def center (k : Fin (count q)) : Z :=
  (Multiplicative.ofAdd (0.008 * (k : ℕ) + 0.004), 1)

private def slab (k : Fin (count q)) : Set Z :=
  (fun z => z.1.toAdd) ⁻¹' Set.Ioo (0.008 * (k : ℕ)) (0.008 * ((k : ℕ)+1))

private theorem opened (k) : IsOpen (slab q k) :=
  isOpen_Ioo.preimage (by fun_prop)

private theorem inside (k) {z} (hz : z ∈ tsupport (s G 0)) :
    z * center q k ∈ slab q k := by
  have h := abs_le.mp ((s_band G 0).supp z hz)
  change (z * _).1.toAdd ∈ Set.Ioo _ _
  rw [Prod.fst_mul, toAdd_mul, center, toAdd_ofAdd]
  constructor <;> linarith

private theorem span {k z} (hz : z ∈ slab q k) :
    z.1.toAdd ∈ Set.Ioo (0:ℝ) (logPrime q) := by
  have hk : ((k:ℕ):ℝ) + 1 ≤ count q := by exact_mod_cast k.isLt
  have hc : (count q:ℝ) ≤ 125 * logPrime q := Nat.floor_le (by linarith [pitch_half q])
  exact ⟨lt_of_le_of_lt (by positivity) hz.1, hz.2.trans_le (by linarith)⟩

private theorem index_eq {k j z u} (hz : z ∈ slab q k) (hu : u ∈ slab q j)
    (hw : u⁻¹ * z ∈ wave (some q)) : k = j := by
  obtain ⟨d,hd⟩ := (wave_p _ _).mp hw
  rw [Prod.fst_mul, Prod.fst_inv, toAdd_mul, toAdd_inv] at hd
  have he : d = 0 := pitch_small q d (by
    rw [← hd, abs_lt]
    obtain ⟨h1,h2⟩ := span q hz
    obtain ⟨h3,h4⟩ := span q hu
    constructor <;> linarith)
  subst d
  rw [Int.cast_zero, zero_mul] at hd
  have hj : (j : ℕ) < (k : ℕ) + 1 := by
    exact_mod_cast (show ((j:ℕ):ℝ) < (k:ℕ) + 1 from by linarith [hu.1,hz.2])
  have hk : (k : ℕ) < (j : ℕ) + 1 := by
    exact_mod_cast (show ((k:ℕ):ℝ) < (j:ℕ) + 1 from by linarith [hz.1,hu.2])
  omega

private theorem many :
    101 * cap (some q) <
      (Fintype.card (Bool × Fin (count q)) : ℝ) * (s G 0).mass := by
  have h : 125 * logPrime q < count q + (1:ℝ) := Nat.lt_floor_add_one _
  simp [cap]
  exact lt_of_lt_of_le (by linarith [pitch_half q])
    (mul_le_mul_of_nonneg_left (s_mass G 0).le (by positivity))

variable {B : Base} [B.Valid] [B.R.Grouping] [B.R.GroupingEval]
    (p : B.Prelim)
local notation "m" => B.artin F

variable [B.R.Ambient] [TotalOnKit B.R]
    {L : ℝ} {t : Tape B.P L} {l : t.Label G} (h : BeamScene l (B.artin F))

variable [SlopeTensor B.R] [EvalPointKit B.R] [HavePointCore] [RectangleTheory]

include p h

theorem prime_unique (x : Bool → (m).Pt)
    (cover : ∀ i (z : Z), ∃ y : (B.compact (some q)).Eval,
        (m).D.restrictSpec y.point = (z • x i).toPoint) :
    ∃ z : Z, z • x false = x true := by
  by_contra! hn
  have stage : (m).Staged := ⟨_,_,_,h.toOrbitScene⟩
  have pitch (i) : OnPitch (some q) (x i) := by
    obtain ⟨y,he⟩ := cover i 1
    rw [one_smul] at he
    exact pitch_lit p stage _ y (lit_prime p stage q y) _ he
  have sep : ∀ (z : Z) (i j : Bool), z • x i = x j → i = j := by
    rintro z (_|_) (_|_) eq
    · rfl
    · exact (hn _ eq).elim
    · exact (hn z⁻¹ (by rw [← eq, inv_smul_smul])).elim
    · rfl
  let pt (i : Bool × Fin (count q)) := center q i.2 • x i.1
  let U (i : Bool × Fin (count q)) :=
    (fun z => z • x i.1) '' slab q i.2
  choose y he using show ∀ i, ∃ y : (B.compact (some q)).Eval,
    (m).D.restrictSpec y.point = (pt i).toPoint from fun _ => cover _ _
  refine (many q).not_ge (cash p h (some q) y pt he
    (U := U) (fun i => h.spec.orbit _ _ (opened q _))
    ?_ ?_ (s_good G 0) ?_ ?_)
  · rintro ⟨i,k⟩ ⟨j,j'⟩ ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨u,hu,eq⟩
    have hd : (u⁻¹ * z) • x i = x j := by
      change u • x j = z • x i at eq
      rw [mul_smul, ← eq, inv_smul_smul]
    obtain rfl := sep _ _ _ hd
    exact ne (Prod.ext rfl (index_eq q hz hu ((pitch _ _).mp hd)))
  · exact fun w hw i => miss p stage hw
      (by rintro _ ⟨z,-,rfl⟩; exact (pitch _).smul z)
  · exact fun i z hz => ⟨_,inside q _ hz,mul_smul ..⟩
  · intro ε hε
    have hen : 100 ≤ 200 * logPrime q := by linarith [pitch_half q]
    refine ⟨_,hen,fun i => (h.fire_single hen ?_).trans hε.le⟩
    rw [depth_lit p stage _ (y i) (lit_prime p stage q _), wave_p]
    exact ⟨200, by norm_num⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin
