module

public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Torus

/-!
# Averaging in residue classes

This module provides, in particular, a convenient normalized
Ramanujan sum `ram ξ` for frequency ξ of finite order:
expectation of the wave over classes coprime to the order.
We show standard basic properties (change of modulus,
multiplicativity, squarefree support).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open CurvePeriods.Pair.Ultra Scales Filter Topology Finset NumberField

variable {F : Type} [Field F] [NumberField F]


variable {m n : ℕ} {E G : Type}

section
omit [NumberField F]

/-- Depends only on residue modulo n. -/
def Periodic (n : ℕ) (f : 𝓞 F → E) : Prop :=
  ∀ ⦃x y : 𝓞 F⦄, (n : 𝓞 F) ∣ x-y → f x = f y

theorem Periodic.up {f : 𝓞 F → E} (hf : Periodic m f) (h : m ∣ n) :
    Periodic n f := fun _ _ h' => hf ((Nat.cast_dvd_cast h).trans h')

/-- Uniform distribution mod n. -/
def Level (n : ℕ) (μ : Law (𝓞 F)) : Prop :=
  ∀ ⦃E : Type⦄ [AddCommMonoid E] [Module ℝ E]
    ⦃f : 𝓞 F → E⦄, Periodic n f → ∀ a,
    μ.avg (fun x => f (x+a)) = μ.avg f

namespace Level
variable {μ ν : Law (𝓞 F)}

theorem lower (hμ : Level n μ) (h : m ∣ n) : Level m μ :=
  fun _ _ _ _ hf => hμ (hf.up h)

theorem avg_eq [AddCommMonoid E] [Module ℝ E] {f : 𝓞 F → E}
    (hμ : Level n μ) (hν : Level n ν) (hf : Periodic n f) :
    μ.avg f = ν.avg f :=
  calc
    _ = ν.avg (fun y => μ.avg (fun x => f (x + y))) := by simp [hμ hf]
    _ = _ := by
      rw [Law.avg_comm]
      simp_rw [show ∀ x, (fun y => f (x + y)) = (fun y => f (y + x)) from
        fun x => funext fun _ => by rw [add_comm], hν hf, Law.avg_const]

theorem bind {A : Type*} (law : Law A) {g : A → Law (𝓞 F)}
    (hg : ∀ x ∈ law.supp, Level n (g x)) : Level n (law.bind g) := by
  intro _ _ _ f hf a
  simp only [Law.avg_bind]
  exact Law.avg_congr fun x hx => hg x hx hf a

theorem shift (hμ : Level n μ) (a : 𝓞 F) :
    Level n (μ.map (· + a)) := by
  intro _ _ _ f hf b
  simp only [Law.avg_map,add_assoc,hμ hf]

theorem multiply (hμ : Level n μ) {a : 𝓞 F}
    (ha : IsCoprime a (n : 𝓞 F)) :
    Level n (μ.map (a * ·)) := by
  obtain ⟨b,c,e⟩ := ha
  intro _ _ _ f hf y
  rw [Law.avg_map, Law.avg_map]
  have hg : Periodic n (fun x => f (a*x)) := fun _ _ h => hf (by
    rw [← mul_sub]; exact dvd_mul_of_dvd_right h _)
  refine (Law.avg_congr ?_).trans (hμ hg (b*y))
  intro x _
  refine hf ⟨c*y,?_⟩
  linear_combination - y*e

theorem avg_mul (hμ : Level (m*n) μ) (h : m.Coprime n)
    [CommSemiring E] [Module ℝ E] [SMulCommClass ℝ E E]
    {f g : 𝓞 F → E} (hf : Periodic m f) (hg : Periodic n g) :
    μ.avg (fun x => f x * g x) = μ.avg f * μ.avg g := by
  obtain ⟨a,b,e⟩ := cop_cast (R := 𝓞 F) h
  let c := a*(m : 𝓞 F)
  have hp : Periodic (m*n) (fun x => f x * g x) := fun _ _ hd =>
    congrArg₂ _ (hf.up (dvd_mul_right m n) hd) (hg.up (dvd_mul_left n m) hd)
  calc
    _ = μ.avg (fun y => μ.avg (fun x => f (x+c*y) * g (x+c*y))) := by
      simp only [hμ hp,Law.avg_const]
    _ = μ.avg (fun x => μ.avg (fun y => f x * g (y+x))) := by
      rw [Law.avg_comm]
      refine Law.avg_congr fun x _ => Law.avg_congr fun y _ => congrArg₂ (· * ·) (hf ?_) (hg ?_)
      · exact ⟨a*y, by dsimp [c]; ring⟩
      · exact ⟨-(b*y), by dsimp [c]; linear_combination y*e⟩
    _ = _ := by
      simp_rw [Law.avg_const_mul,hμ (hg.up (dvd_mul_left n m)),Law.avg_mul_const]

end Level
end

/-! ## A canonical fundamental domain -/
def segment (n : ℕ) : Finset ℤ := Ico 0 n

@[simp] theorem card_segment (n) : #(segment n) = n := by simp [segment]

def reps (F : Type) [Field F] [NumberField F] (n : ℕ) : Finset (𝓞 F) :=
  (Fintype.piFinset (fun _ => segment n)).map coord.symm.toEquiv.toEmbedding

theorem mem_reps {x : 𝓞 F} :
    x ∈ reps F n ↔ ∀ i, 0 ≤ coord x i ∧ coord x i < n := by
  rw [reps, mem_map_equiv,Fintype.mem_piFinset]
  exact forall_congr' fun i => mem_Ico

@[simp] theorem card_reps (n) : #(reps F n) = n ^ dim F := by
  rw [reps,card_map,Fintype.card_piFinset,prod_const,card_univ,card_segment]
  rfl

theorem reps_nonempty (hn : 0 < n) : (reps F n).Nonempty := by
  rw [← card_pos,card_reps]
  positivity

def residue (n : ℕ) (x : 𝓞 F) : 𝓞 F :=
  coord.symm (fun i => coord x i % n)

theorem residue_mem (hn : 0 < n) (x : 𝓞 F) : residue n x ∈ reps F n := by
  rw [mem_reps,residue,coord.apply_symm_apply]
  exact fun _ => ⟨Int.emod_nonneg _ (by positivity),Int.emod_lt_of_pos _ (by positivity)⟩

theorem residue_dvd (n : ℕ) (x : 𝓞 F) : (n : 𝓞 F) ∣ residue n x - x := by
  rw [coord_dvd,residue,map_sub,coord.apply_symm_apply]
  intro i
  rw [Pi.sub_apply,Int.emod_def]
  simp

theorem reps_unique {x y : 𝓞 F} (hx : x ∈ reps F n) (hy : y ∈ reps F n)
    (hd : (n : 𝓞 F) ∣ x-y) : x = y := by
  rw [coord_dvd,map_sub] at hd
  refine coord.injective (funext fun i => sub_eq_zero.mp
    (Int.eq_zero_of_abs_lt_dvd (hd i) ?_))
  have := mem_reps.mp hx i
  have := mem_reps.mp hy i
  rw [abs_lt]
  omega

def Haar (F : Type) [Field F] [NumberField F] (n : ℕ) : Law (𝓞 F) :=
  if hn : 0 < n then Law.uniformOn (reps F n) (reps_nonempty hn) else Law.single 0

theorem supp_Haar (hn : 0 < n) : (Haar F n).supp = reps F n := by
  rw [Haar,dite_eq_left hn,Law.supp_uniformOn]

theorem coord_Haar {x : 𝓞 F} (hx : x ∈ (Haar F n).supp) : ‖coord x‖ ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [Haar] at hx
    simp [hx]
  rw [supp_Haar hn] at hx
  refine (pi_norm_le_iff_of_nonempty _).mpr fun i => ?_
  rw [Int.norm_eq_abs]
  have := mem_reps.mp hx i
  exact_mod_cast abs_le.mpr (by omega)

theorem atom_Haar (hn : 0 < n) (x : 𝓞 F) :
    (Haar F n).weight x ≤ ((n:ℝ)^dim F)⁻¹ := by
  classical
  rw [Haar,dite_eq_left hn,Law.weight_uniformOn,card_reps,Nat.cast_pow]
  split
  · rfl
  · positivity

theorem avg_Haar [AddCommMonoid E] [Module ℝ E] (hn : 0 < n) (f : 𝓞 F → E) :
    (Haar F n).avg f = ((n:ℝ)^dim F)⁻¹ • ∑ x ∈ reps F n, f x := by
  rw [Haar,dite_eq_left hn,Law.avg_uniformOn,card_reps,Nat.cast_pow]

theorem Haar_level (hn : 0 < n) : Level n (Haar F n) := by
  intro _ _ _ f hf a
  have hil (x b : 𝓞 F) (hx : x ∈ reps F n) :
      residue n (residue n (x+b) + -b) = x := by
    refine reps_unique (residue_mem hn _) hx ?_
    convert dvd_add (residue_dvd n (residue n (x+b) + -b)) (residue_dvd n (x+b)) using 1
    abel
  rw [avg_Haar hn,avg_Haar hn]
  congr 1
  exact sum_nbij' (fun x => residue n (x+a)) (fun x => residue n (x + -a))
    (fun _ _ => residue_mem hn _) (fun _ _ => residue_mem hn _)
    (fun x => hil x a) (fun x hx => by simpa using hil x (-a) hx)
    (fun x _ => (hf (residue_dvd n (x+a))).symm)

theorem Level.crt {μ : Law (𝓞 F)}
    (hμ : Level (m*n) μ) (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n)
    [CommSemiring E] [Module ℝ E] [SMulCommClass ℝ E E]
    {f g : 𝓞 F → E} (hf : Periodic m f) (hg : Periodic n g) :
    μ.avg (fun x => f x * g x) = (Haar F m).avg f * (Haar F n).avg g := by
  rw [hμ.avg_mul h hf hg,
    (hμ.lower (dvd_mul_right ..)).avg_eq (Haar_level hm) hf,
    (hμ.lower (dvd_mul_left ..)).avg_eq (Haar_level hn) hg]

/-! ## Unit classes -/

open Classical in
def green (n : ℕ) (x : 𝓞 F) : ℝ := if IsCoprime x (n:𝓞 F) then 1 else 0

section
omit [NumberField F]

theorem green_nonneg (n : ℕ) (x : 𝓞 F) : 0 ≤ green n x := by
  unfold green; split <;> norm_num

theorem green_le (n : ℕ) (x : 𝓞 F) : green n x ≤ 1 := by
  unfold green; split <;> norm_num

@[simp] theorem green_one (x : 𝓞 F) : green 1 x = 1 := by simp [green,isCoprime_one_right]

theorem cop_periodic (n : ℕ) :
    Periodic n (fun x : 𝓞 F => IsCoprime x (n:𝓞 F)) := by
  rintro x y ⟨a,h⟩
  simp [sub_eq_iff_eq_add.mp h]

theorem green_periodic (n : ℕ) : Periodic n (green (F:=F) n) :=
  by classical exact fun _ _ hd => if_congr (cop_periodic n hd).to_iff rfl rfl

theorem green_mul (m n : ℕ) (x : 𝓞 F) :
    green (m*n) x = green m x * green n x := by
  classical
  by_cases IsCoprime x (n : 𝓞 F) <;> simp [green,IsCoprime.mul_right_iff, *]

theorem green_mul_left {a : 𝓞 F} (ha : IsCoprime a (n:𝓞 F)) (x) :
    green n (a*x) = green n x := by
  classical
  simp [green,IsCoprime.mul_left_iff,ha]

theorem green_sq (n : ℕ) (x : 𝓞 F) : green n x ^ 2 = green n x := by
  unfold green; split <;> norm_num

end

theorem cop_all (hn : 0 < n) (x : 𝓞 F) :
    IsCoprime x (n:𝓞 F) ↔ ∀ p ∈ n.primeFactors, ¬ p ∣ Nm x :=
  ⟨fun h _ hp =>
    let ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    (cop_prime hp x).mp (h.of_isCoprime_of_dvd_right (Nat.cast_dvd_cast hd)),
    fun h => (cop_iff_Nm ..).mpr (Nat.coprime_of_dvd fun _ hp hd hd' =>
      h _ (Nat.mem_primeFactors.mpr ⟨hp,hd',hn.ne'⟩) hd)⟩


theorem green_congr (hm : 0 < m) (hn : 0 < n)
    (h : m.primeFactors = n.primeFactors) :
    green (F:=F) m = green n := by
  classical
  ext x
  simp [green,cop_all hm,cop_all hn,h]

/-! ## Wheels (squarefree moduli) -/

/-- The subtype underlying `Nat.Primes`. -/
abbrev PrimeNat := { p : ℕ // p.Prime }

def wheel (s : Finset PrimeNat) : ℕ := ∏ p ∈ s, p.val

theorem wheel_pos (s) : 0 < wheel s :=
  prod_pos fun p _ => p.property.pos

@[simp] theorem wheel_empty : wheel ∅ = 1 := prod_empty

theorem wheel_insert {s p} (h : p ∉ s) :
    wheel (insert p s) = p.val * wheel s :=
  prod_insert h

theorem wheel_mono {s t} (h : s ⊆ t) : wheel s ∣ wheel t :=
  prod_dvd_prod_of_subset _ _ _ h

theorem wheel_primes (s) : (wheel s).primeFactors = s.map (Function.Embedding.subtype _) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [wheel_insert hp,Nat.primeFactors_mul p.property.ne_zero (wheel_pos s).ne',
      p.property.primeFactors,ih,map_insert,singleton_union]
    rfl

theorem mem_wheel_primes (s) (p : PrimeNat) :
    p.val ∈ (wheel s).primeFactors ↔ p ∈ s := by
  rw [wheel_primes]
  exact Finset.mem_map' (Function.Embedding.subtype _)

theorem wheel_cop {s} {p : PrimeNat} (hp : p ∉ s) :
    p.val.Coprime (wheel s) :=
  p.property.coprime_iff_not_dvd.mpr fun hd =>
    hp ((mem_wheel_primes ..).mp (Nat.mem_primeFactors.mpr ⟨p.property,hd,(wheel_pos s).ne'⟩))

theorem wheel_mul {A : Type*} [CommMonoid A] (f : ℕ → A)
    (h₁ : f 1 = 1) (hm : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m*n) = f m * f n)
    (s) : f (wheel s) = ∏ p ∈ s, f p.val := by
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert p s hp ih =>
    rw [wheel_insert hp,hm _ _ p.property.pos (wheel_pos s) (wheel_cop hp), ih,prod_insert hp]


omit [NumberField F] in
theorem green_wheel (s) (x : 𝓞 F) :
    green (wheel s) x = ∏ p ∈ s, green p.val x :=
  wheel_mul (fun n => green n x) (green_one _) (fun _ _ _ _ _ => green_mul ..) s

theorem wheel_radical (n : ℕ) :
    ∃ s, (wheel s).primeFactors = n.primeFactors := by
  refine ⟨n.primeFactors.subtype Nat.Prime, ?_⟩
  rw [wheel_primes, subtype_map_of_mem]
  exact fun _ hp => (Nat.mem_primeFactors.mp hp).1

/-! ## Unit distribution -/

def density (F : Type) [Field F] [NumberField F] (n : ℕ) :=
  (Haar F n).avg (green n)

theorem density_le (n : ℕ) : density F n ≤ 1 := Law.avg_le _ fun _ _ => green_le ..

@[simp] theorem density_one : density F 1 = 1 := by
  unfold density
  simp_rw [show green (F:=F) 1 = (fun _ => 1) from funext green_one,Law.avg_const]

theorem density_pos (hn : 0 < n) : 0 < density F n := by
  classical
  rw [density, Law.avg_pos_iff _ (fun _ _ => green_nonneg ..),supp_Haar hn]
  exact ⟨_,residue_mem hn 1,by rw [green_periodic _ (residue_dvd _ _)]; simp [green,isCoprime_one_left]⟩

theorem density_mul (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n) :
    density F (m*n) = density F m * density F n := by
  rw [density,funext (green_mul m n)]
  exact (Haar_level (mul_pos hm hn)).crt hm hn h (green_periodic _) (green_periodic _)

theorem density_wheel (s) : density F (wheel s) = ∏ p ∈ s, density F p.val :=
  wheel_mul _ density_one (fun _ _ => density_mul) _

theorem density_congr (hm : 0 < m) (hn : 0 < n)
    (h : m.primeFactors = n.primeFactors) :
    density F m = density F n := by
  have hl := Haar_level (F:=F) (mul_pos hm hn)
  rw [density,density,
    (Haar_level hm).avg_eq (hl.lower (dvd_mul_right ..)) (green_periodic _),
    (Haar_level hn).avg_eq (hl.lower (dvd_mul_left ..)) (green_periodic _), green_congr hm hn h]

def unitLaw (F : Type) [Field F] [NumberField F] (n : ℕ) : Law (𝓞 F) :=
  if hn : 0 < n then (Haar F n).tilt (green n) (fun _ _ => green_nonneg ..) (density_pos hn)
  else Law.single 0

theorem supp_unitLaw (hn : 0 < n) {x : 𝓞 F} :
    x ∈ (unitLaw F n).supp ↔ x ∈ reps F n ∧ IsCoprime x (n:𝓞 F) := by
  classical
  erw [unitLaw,dite_eq_left hn,Law.mem_supp_tilt,supp_Haar hn]
  simp [green]

theorem avg_unitLaw (hn : 0 < n) (f : 𝓞 F → ℂ) :
    (density F n : ℂ) * (unitLaw F n).avg f =
      (Haar F n).avg (fun x => green n x * f x) := by
  rw [unitLaw,dite_eq_left hn]
  exact Law.smul_avg_tilt ..


omit [NumberField F] in
theorem Periodic.green_mul {f : 𝓞 F → ℂ} (hf : Periodic n f) :
    Periodic n (fun x => green n x * f x) :=
  fun _ _ hd => congrArg₂ _ (congrArg _ (green_periodic _ hd)) (hf hd)

theorem unit_crt (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n)
    {f g : 𝓞 F → ℂ} (hf : Periodic m f) (hg : Periodic n g) :
    (unitLaw F (m*n)).avg (fun x => f x * g x) =
      (unitLaw F m).avg f * (unitLaw F n).avg g := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (density_pos (F:=F) (mul_pos hm hn)).ne')
  rw [avg_unitLaw (mul_pos hm hn),density_mul hm hn h,Complex.ofReal_mul,
    mul_mul_mul_comm,avg_unitLaw hm, avg_unitLaw hn,
    ← (Haar_level (mul_pos hm hn)).crt hm hn h hf.green_mul hg.green_mul]
  exact Law.avg_congr fun _ _ => by rw [green_mul,Complex.ofReal_mul,mul_mul_mul_comm]

private theorem unit_prime (hm : 0 < m) {p : ℕ} (hp : p.Prime)
    {f : 𝓞 F → ℂ} (hf : Periodic m f) :
    (unitLaw F (m*p)).avg f = (unitLaw F m).avg f := by
  by_cases h : p ∣ m
  · have hn := mul_pos hm hp.pos
    have e : (m*p).primeFactors = m.primeFactors := by
      rw [Nat.primeFactors_mul hm.ne' hp.ne_zero,hp.primeFactors]
      exact union_eq_left.mpr (singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hp,h,hm.ne'⟩))
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (density_pos (F:=F) hn).ne')
    rw [avg_unitLaw hn,density_congr hn hm e,avg_unitLaw hm,green_congr hn hm e]
    exact ((Haar_level hn).lower (dvd_mul_right ..)).avg_eq (Haar_level hm) hf.green_mul
  · simpa using unit_crt hm hp.pos (hp.coprime_iff_not_dvd.mpr h).symm hf
      (g := fun _ => 1) (fun _ _ _ => rfl)

theorem unit_lower (hn : 0 < n) (h : m ∣ n)
    {f : 𝓞 F → ℂ} (hf : Periodic m f) :
    (unitLaw F n).avg f = (unitLaw F m).avg f := by
  obtain ⟨k,rfl⟩ := h
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases eq_or_ne k 1 with rfl|hk
    · simp
    obtain ⟨p,hp,⟨k,rfl⟩⟩ := Nat.exists_prime_and_dvd hk
    obtain ⟨hm,_,hk⟩ := (show 0 < m ∧ 0 < p ∧ 0 < k from by simpa using hn)
    rw [mul_comm p, ← mul_assoc, unit_prime (mul_pos hm hk) hp (hf.up (dvd_mul_right ..))]
    exact ih k (lt_mul_of_one_lt_left hk hp.one_lt) (mul_pos hm hk)

/-- Normalized Ramanujan sum, averaging over unit classes. Off torsion,
define to be zero. -/
def ram (ξ : Freq F) : ℂ :=
  if 0 < addOrderOf ξ then (unitLaw F (addOrderOf ξ)).avg (wave ξ)
  else 0

variable {ξ η : Freq F}

theorem wave_periodic (h : n • ξ = 0) : Periodic n (wave ξ) := by
  intro x y hd
  rw [← sub_add_cancel x y,wave_add,wave_one_of_dvd h hd,one_mul]

theorem ram_eq (hn : 0 < n) (h : n • ξ = 0) :
    ram ξ = (unitLaw F n).avg (wave ξ) := by
  have hd := addOrderOf_dvd_of_nsmul_eq_zero h
  rw [ram,ite_eq_left (Nat.pos_of_dvd_of_pos hd hn)]
  exact (unit_lower hn hd (wave_periodic (addOrderOf_nsmul_eq_zero _))).symm

theorem norm_ram (ξ : Freq F) : ‖ram ξ‖ ≤ 1 := by
  rw [ram]
  split
  · exact Law.norm_avg_le _ fun _ _ => (norm_wave ..).le
  · simp

@[simp] theorem ram_zero : ram (F:=F) 0 = 1 := by
  rw [ram_eq Nat.one_pos (smul_zero _),funext wave_zero_left, Law.avg_const]

theorem ram_add (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n)
    (hξ : m • ξ = 0) (hη : n • η = 0) :
    ram (ξ + η) = ram ξ * ram η := by
  rw [ram_eq (mul_pos hm hn),ram_eq hm hξ,ram_eq hn hη,funext (wave_add_left ξ η)]
  · exact unit_crt hm hn h (wave_periodic hξ) (wave_periodic hη)
  · rw [smul_add,mul_smul,smul_comm m n,hξ,mul_smul,hη]; simp

theorem killed_pull (a : 𝓞 F) (h : n • ξ = 0) : n • pull a ξ = 0 := by
  rw [← map_nsmul,h,map_zero]

theorem Level.ram_eq {μ : Law (𝓞 F)} (hμ : Level n μ)
    (hn : 0 < n) (h : n • ξ = 0) :
    μ.avg (fun x => green n x * wave ξ x) = density F n * ram ξ := by
  rw [_root_.OAI.NumberTheory.Transcendence.MixedTate.Interpolation.ram_eq hn h,avg_unitLaw hn]
  exact hμ.avg_eq (Haar_level hn) (wave_periodic h).green_mul

theorem ram_pull (hn : 0 < n) (h : n • ξ = 0) {a : 𝓞 F} (ha : IsCoprime a (n:𝓞 F)) :
    ram (pull a ξ) = ram ξ := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (density_pos (F:=F) hn).ne')
  rw [← (Haar_level hn).ram_eq hn (killed_pull a h),
    ← ((Haar_level hn).multiply ha).ram_eq hn h, Law.avg_map]
  exact Law.avg_congr fun _ _ => by rw [wave_pull,green_mul_left ha]

theorem Low.ram_rough {r : Fam (Freq F)} (hr : Low r)
    {a : Fam (𝓞 F)} (ha : Ev (Rough a)) :
    Ev (ram (pull a r) = ram r) := by
  filter_upwards [ha,hr.pos,hr.le hugeZ] with i hi ho hz
  exact ram_pull ho (addOrderOf_nsmul_eq_zero _) (hi.cop ho hz)

/-- Fourier support property for functions of shorter period. -/
theorem wave_support {μ : Law (𝓞 F)} (hμ : Level n μ) (h : n • ξ = 0)
    (f : 𝓞 F → ℂ) (hf : Periodic n f) (hm : Periodic m f)
    (hne : μ.avg (fun x => f x * wave ξ x) ≠ 0) :
    m • ξ = 0 := by
  refine freq_zero fun x => mul_left_cancel₀ hne ?_
  rw [mul_one,← pull_nat,wave_pull,← Law.avg_mul_const]
  have hp : Periodic n (fun y => f y * wave ξ y) :=
    fun _ _ hd => congrArg₂ _ (hf hd) (wave_periodic h hd)
  exact (Law.avg_congr fun y _ => by
    have e : f (y + (m:𝓞 F)*x) = f y :=
      hm (by rw [add_sub_cancel_left]; exact dvd_mul_right ..)
    rw [e,wave_add,mul_assoc]).trans (hμ hp ((m:𝓞 F)*x))

theorem wave_vanish {μ : Law (𝓞 F)} (hμ : Level n μ) (h : n • ξ = 0) (hne : ξ ≠ 0) :
    μ.avg (wave ξ) = 0 := by
  by_contra h'
  apply hne
  simpa using wave_support (m:=1) hμ h (fun _ => 1)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by simpa)

/-- In particular the frequency is killed by the radical of n. -/
theorem ram_support (hn : 0 < n) (h : n • ξ = 0)
    (hm : 0 < m) (he : m.primeFactors = n.primeFactors)
    (hne : ram ξ ≠ 0) :
    m • ξ = 0 := by
  refine wave_support (Haar_level hn) h (fun x => (green n x : ℂ))
    (fun _ _ hd => congrArg _ (green_periodic _ hd)) ?_ ?_
  · rw [← green_congr hm hn he]
    exact fun _ _ hd => congrArg _ (green_periodic _ hd)
  · rw [(Haar_level hn).ram_eq hn h]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (density_pos hn).ne') hne

/-! ## Quantitative bounds -/

def red (n : ℕ) (x : 𝓞 F) := 1 - green n x

section
omit [NumberField F]

theorem red_nonneg (n : ℕ) (x : 𝓞 F) : 0 ≤ red n x :=
  sub_nonneg.mpr (green_le ..)

theorem red_le (n : ℕ) (x : 𝓞 F) : red n x ≤ 1 :=
  sub_le_self _ (green_nonneg ..)

theorem red_periodic (n : ℕ) : Periodic n (red (F:=F) n) :=
  fun _ _ hd => congrArg (1 - ·) (green_periodic n hd)

end

variable {p : ℕ}

theorem red_prime (hp : p.Prime) (x : 𝓞 F) :
    red p x = if p ∣ Nm x then 1 else 0 := by
  classical
  by_cases p ∣ Nm x <;> simp [red,green,cop_prime hp, *]

theorem avg_red (n : ℕ) :
    (Haar F n).avg (red n) = 1 - density F n := by
  unfold red
  rw [Law.avg_sub,Law.avg_const,density]

def shortLaw {n : ℕ} (hn : 0 < n) : Law ℕ :=
  Law.uniformOn (range n) ⟨0,mem_range.mpr hn⟩

theorem short_bad (hn : 0 < n) (hp : p.Prime) (h : n ≤ p) (x : 𝓞 F) :
    (shortLaw hn).prob (fun i => p ∣ Nm (x + (i:𝓞 F))) ≤ (dim F : ℝ) / n := by
  erw [shortLaw,Law.prob_uniformOn,card_range]
  gcongr
  exact few_bad hp x _ fun _ hi =>
    let ⟨hi,hd⟩ := mem_filter.mp hi
    ⟨(mem_range.mp hi).trans_le h, hd⟩

theorem density_lower (hp : p.Prime) :
    1 - density F p ≤ (dim F : ℝ) / p := calc
  _ = (shortLaw hp.pos).avg (fun i => (Haar F p).avg (fun x => red p (x + (i:𝓞 F)))) := by
    simp only [(Haar_level hp.pos) (red_periodic p),Law.avg_const,avg_red]
  _ ≤ _ := by
    rw [Law.avg_comm]
    refine Law.avg_le _ fun x _ => ?_
    simpa only [Law.prob_eq, red_prime hp] using short_bad hp.pos hp le_rfl x

theorem ram_off (hn : 0 < n) (h : n • ξ = 0) (hne : ξ ≠ 0) :
    density F n * ‖ram ξ‖ ≤ 1 - density F n := by
  have e : (Haar F n).avg (fun x => (red n x : ℂ) * wave ξ x) =
      -(density F n * ram ξ) := by
    simp only [red,Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,Law.avg_sub]
    rw [wave_vanish (Haar_level hn) h hne, (Haar_level hn).ram_eq hn h,zero_sub]
  rw [← avg_red, ← Complex.norm_of_nonneg (density_pos hn).le,← norm_mul, ← norm_neg, ← e]
  refine (Law.norm_avg ..).trans (Law.avg_mono _ fun _ _ => ?_)
  rw [norm_mul,Complex.norm_of_nonneg (red_nonneg ..),norm_wave,mul_one]

theorem Haar_parseval (hn : 0 < n) (f : 𝓞 F → ℂ) :
    ∑ ξ ∈ mesh F n, ‖(Haar F n).avg (fun x => f x * wave ξ x)‖ ^ 2 =
      (Haar F n).avg (fun x => ‖f x‖ ^ 2) := by
  have h0 : 0 < ((n:ℝ)^dim F)⁻¹ := by positivity
  simp only [avg_Haar hn,norm_smul,Real.norm_of_nonneg h0.le,mul_pow]
  rw [← mul_sum,parseval hn _ (fun _ hx _ hy => reps_unique hx hy),smul_eq_mul]
  field_simp

theorem ram_parseval (hn : 0 < n) :
    density F n * ∑ ξ ∈ mesh F n, ‖ram ξ‖ ^ 2 = 1 := by
  apply mul_left_cancel₀ (density_pos (F:=F) hn).ne'
  rw [mul_one,← mul_assoc,← sq,mul_sum]
  convert Haar_parseval (F:=F) hn (fun x => (green n x : ℂ)) using 1
  · refine sum_congr rfl fun ξ hξ => ?_
    rw [(Haar_level hn).ram_eq hn ((mem_mesh hn).mp hξ),
      norm_mul,Complex.norm_of_nonneg (density_pos hn).le,mul_pow]
  · rw [density]
    exact Law.avg_congr fun _ _ => by rw [Complex.norm_of_nonneg (green_nonneg ..),green_sq]

open Classical in
theorem ram_off_cube (hn : 0 < n) :
    ∑ ξ ∈ (mesh F n).erase 0, ‖ram ξ‖ ^ 3 ≤ ((1-density F n) / density F n)^2 := by
  let r := (1-density F n) / density F n
  have hd := density_pos (F:=F) hn
  have he := ram_parseval (F:=F) hn
  rw [← add_sum_erase _ _ (zero_mem_mesh hn),ram_zero,norm_one,one_pow] at he
  have eq : ∑ ξ ∈ (mesh F n).erase 0, ‖ram ξ‖ ^ 2 = r := by
    rw [show r = _ from rfl,eq_div_iff hd.ne']
    linarith
  rw [sq]
  change _ ≤ r*r
  conv_rhs => rhs; rw [← eq]
  rw [mul_sum]
  refine sum_le_sum fun ξ hξ => ?_
  obtain ⟨hne,hξ⟩ := mem_erase.mp hξ
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hd).mpr
    (ram_off hn ((mem_mesh hn).mp hξ) hne)) (sq_nonneg _)

theorem density_ratio :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime →
      (1-density F p)/density F p ≤ C/p := by
  let k := dim F
  have hk : (0:ℝ) < k := Nat.cast_pos.mpr dim_pos
  obtain ⟨c,hc⟩ := (range (2*k)).finite_toSet.image (fun p =>
    (1-density F p)/density F p * p) |>.bddAbove
  refine ⟨max c (2*k), by positivity, fun p hp => ?_⟩
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [le_div_iff₀ hp0]
  rcases lt_or_ge p (2*k) with h|h
  · exact le_max_of_le_left (hc (Set.mem_image_of_mem _ (mem_range.mpr h)))
  apply le_max_of_le_right
  rw [div_mul_eq_mul_div, div_le_iff₀ (density_pos hp.pos)]
  have hd := (le_div_iff₀ hp0).mp (density_lower (F:=F) hp)
  apply hd.trans
  have h2 : 1/2 ≤ density F p := by
    have h' : 2*(dim F:ℝ) ≤ p := by exact_mod_cast h
    apply le_of_mul_le_mul_right _ hp0
    linarith
  exact (show (dim F:ℝ) = 2*k*(1/2) by dsimp [k]; ring).trans_le (by gcongr)


end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
