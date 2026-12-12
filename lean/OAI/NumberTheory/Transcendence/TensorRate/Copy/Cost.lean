module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.LabelMask
public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Readings
public import OAI.NumberTheory.Transcendence.TensorRate.PriceLaws

/-!
# Exact and approximate copying

Separable masks bound the cost of copying over infinite fields and under Euclidean perturbations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical

namespace Copy.LabelMask

variable {K S X J A B : Type} [Field K]

lemma extract [Nonempty J] (L : Layout S X) (s : S) (P : X → J → Prop)
    (h : ∀ x y j k, P x j → P y k → L.rel s x y → j = k) :
    ∃ r, L.At s r ∧ ∀ x j, P x j → r x = j := by
  obtain ⟨r,f,g,-⟩ := readable S X J L s Classical.ofNonempty P h
  exact ⟨r,f,g⟩

/-- Remove affine errors. -/
lemma homogenize (c : ℝ) {x y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, ∀ n : ℕ, n*x ≤ n*(y+ε*c) + d) : x ≤ y := by
  by_contra! hx
  obtain ⟨ε,hε,e⟩ : ∃ ε : ℝ, 0 < ε ∧ ε*c < x-y := by
    obtain ⟨ε,hε,e⟩ := exists_between (div_pos (sub_pos.mpr hx)
      (show 0 < |c|+1 by positivity))
    exact ⟨ε,hε,(mul_le_mul_of_nonneg_left
      (show c ≤ |c|+1 by linarith only [le_abs_self c]) hε.le).trans_lt <|
        (lt_div_iff₀ (by positivity)).mp e⟩
  obtain ⟨d,hd⟩ := h ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (d/(x-y-ε*c))
  linarith only [(div_lt_iff₀ (by linarith only [e])).mp hn, hd n]

lemma many [Infinite K] [Finite X] [Fintype A] [Fintype B] [Nonempty A]
    [Fintype J] [Nonempty J]
    (p : Price K S) (a : A → S) (b : B → S)
    (L : Layout S X) (t : X → K) (j : X → J)
    (read : ∀ i x y, t x ≠ 0 → t y ≠ 0 → L.rel (a i) x y → j x = j y) :
    let M := L.prod (Layout.shared b J)
    let y (z : X × (B → J)) := if ∀ k, z.2 k = j z.1 then t z.1 else 0
    p (tensorObj M y) ≤ p (tensorObj L t) + (p.width (Sum.elim a b) - p.width a)*bits J := by
  intro M y
  by_cases hy : tensorObj M y = 0
  · simp only [hy, Price.zero]
    refine add_nonneg (p.nonneg _) (mul_nonneg (sub_nonneg.mpr <| p.width_mono ?_)
      (bits_nonneg _))
    rintro _ ⟨i,rfl⟩
    exact ⟨Sum.inl i, rfl⟩
  choose r hr er using fun i => extract L (a i) (fun x k => t x ≠ 0 ∧ j x = k)
    (by rintro x z _ _ ⟨hx,rfl⟩ ⟨hz,rfl⟩; exact read i x z hx hz)
  apply homogenize (p.width (Sum.elim a b)*bits J)
  intro ε hε
  obtain ⟨c,hc⟩ := masks K a b hε
  refine ⟨p.width (Sum.elim a b)*c, fun n => ?_⟩
  obtain ⟨P,chk,hP⟩ := hc (Fin n → J)
  let s := Finset.univ.image (Sum.elim a b)
  have ha (i) : a i ∈ s := Finset.mem_image.mpr ⟨Sum.inl i,Finset.mem_univ _,rfl⟩
  have hb (i) : b i ∈ s := Finset.mem_image.mpr ⟨Sum.inr i,Finset.mem_univ _,rfl⟩
  have affineBudget := Fits.mul ((fits_self p (tensorObj L t)).pow n) (hP.cost (sites_supp ha hb) p)
  rw [← width_value p (g := Sum.elim a b) (by simp [s])] at affineBudget
  let catalyst := (Raw.label K a (Fin n → J)).obj
  have get : (((tensorObj L t)^n) *
      tensorObj (sites a b _) (fun z => if P z then (1:K) else 0)).Res
      ((tensorObj M y)^n * catalyst) := by
    change Obj.Res _ (_ * tensorObj (Layout.shared a _) (shared A (Fin n → J) K))
    rw [← tensorObj_power, ← tensorObj_power, ← tensorObj_prod, ← tensorObj_prod]
    apply res_pull (f := fun z => ((fun d => (z.1 d).1),
      (fun i d => r i (z.1 d).1), (fun k d => (z.1 d).2 k), z.2))
    · intro s x x' h
      refine ⟨fun d => (h.1 d).1, ?_, ?_, h.2⟩
      · rintro i rfl
        exact funext fun d => hr i _ _ (h.1 d).1
      exact fun k e => funext fun d => (h.1 d).2 k e
    · rintro ⟨z,u⟩
      simp only [tmul_apply, tpow_apply]
      by_cases nz : ∀ d, t (z d).1 ≠ 0
      · simp only [er _ _ _ ⟨nz _,rfl⟩, chk, shared, y]
        simp [Finset.prod_ite_zero, funext_iff, forall_comm (α := B) (β := Fin n)]
        rw [← ite_and]
        congr 1
        exact propext and_comm
      · obtain ⟨d,hd⟩ := not_forall.mp nz
        have h := not_ne_iff.mp hd
        have h' : y (z d) = 0 := by simp [y,h]
        rw [Finset.prod_eq_zero (Finset.mem_univ d) h',
          Finset.prod_eq_zero (Finset.mem_univ d) h, zero_mul, zero_mul]
  have pay := ((affineBudget.res get).cancel (Raw.label_ne _ _ _)) (pow_ne_zero _ hy)
  dsimp only [catalyst] at pay
  rw [p.pow, p.label, bits_fun, Nat.card_fin] at pay
  linarith only [pay]

end Copy.LabelMask

theorem LabelCopyBound.of_prerequisites : LabelCopyBound where
  copy {K S X J A B} _ _ _ _ _ _ _ _ p L t a b read := by
    let := Fintype.ofFinite A
    let := Fintype.ofFinite B
    obtain ⟨o⟩ := ‹Nonempty A›
    obtain ⟨j,_,e⟩ := Copy.LabelMask.extract L (a o) (fun x k => t k x ≠ 0)
      (fun x y j k => read o j k x y)
    let v := ∑ k, t k
    have off x k (h : k ≠ j x) : t k x = 0 :=
      not_ne_iff.mp fun g => h (e x k g).symm
    have hv x : v x = t (j x) x := by
      unfold v
      rw [Finset.sum_apply,Fintype.sum_eq_single (j x)]
      exact off x
    have h := Copy.LabelMask.many p a b L v j fun i x y hx hy =>
      read i _ _ x y ((hv x) ▸ hx) ((hv y) ▸ hy)
    refine le_trans (p.res ?_) h
    unfold stamp
    apply Copy.res_pull (Layout.local_id _)
    intro z
    rw [Finset.sum_apply, Fintype.sum_eq_single (j z.1)]
    · simp [funext_iff,hv]
    · intro k hk
      simp [off _ _ hk]

namespace Copy.LabelMask

lemma compress {X J : Type} [Fintype X] [Fintype J] [Nonempty J] (j : X → J) :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (f : J → D),
      bits D ≤ bits X ∧ bits D ≤ bits J ∧ Set.InjOn f (Set.range j) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ => (), ?_⟩
    simp [bits_subsingleton,bits_nonneg]
    rintro _ ⟨x,_⟩; exact isEmptyElim x
  | inr h =>
    have : Nonempty (Set.range j) := (Set.range_nonempty j).to_subtype
    obtain ⟨f,hf⟩ := Subtype.val_injective (p := fun y => y ∈ Set.range j) |>.hasLeftInverse
    have size (I : Type) [Fintype I] [Nonempty I]
        (e : Fintype.card (Set.range j) ≤ Fintype.card I) : bits (Set.range j) ≤ bits I :=
      (bits_le_iff ..).mpr (by rw [rpow_bits]; exact_mod_cast e)
    refine ⟨_,inferInstance,inferInstance,f,
      size X (Fintype.card_range_le _), size J (Fintype.card_subtype_le _), ?_⟩
    intro x hx y hy e
    exact congrArg Subtype.val <| show (⟨x,hx⟩ : Set.range j) = ⟨y,hy⟩ by
      rw [← hf ⟨x,hx⟩, ← hf ⟨y,hy⟩]; exact e

variable (K E : Type) [RCLike K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Interpolation

theorem approx {s a : Finset E} {y : E} (ha : a.Nonempty) (hsa : a ⊆ s) (hy : y ∈ s)
    {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, ∀ R cap u : ℝ, 0 ≤ cap → R ≤ cap → 0 ≤ u → W s*(η*R+d) ≤ u →
      CopyAtSite K s a y R cap u := by
  have := ha.to_subtype
  let α : a → E := fun i => i.val
  let b : Unit → E := fun _ => y
  obtain ⟨d,hd⟩ := masks K α b hη
  use |d|
  intro R cap u hcap hc hpos hu
  have ha' := Finset.insert_subset hy hsa
  by_cases g : y ∈ a ∨ a.card = 1
  · exact simple K ha' g hcap hpos
  intro X J _ _ _ hX j
  obtain ⟨D,_,_,f,len,bitsD,inj⟩ := compress j
  obtain ⟨P,chk,hP⟩ := hd D
  let r := Bundle.single α D
  have h₁ := (le_min len bitsD).trans hX
  have rr : Returned s cap r :=
    ⟨Bundle.single_on _ _ (fun i => hsa i.property), fun _ => Subtype.val_injective,
      (Bundle.single_load _ _).trans_le (h₁.trans hc)⟩
  have supp : (sites α b D).supp ⊆ (↑(insert y a) : Set E) :=
    sites_supp (fun i => Finset.mem_insert_of_mem i.property) (fun _ => Finset.mem_insert_self ..)
  obtain ⟨F,t,n,cost,res⟩ := hP.supply supp
  let read (v : ((a → J) × J) × r.Index) : Table a Unit D :=
    ((fun i => f (v.1.1 i)),(fun _ => f v.1.2), Bundle.unwrap α D v.2)
  let m v := decide (P (read v) ∧ v.1.2 ∈ Set.range j)
  have ie : Finset.univ.image α = a := by ext; simp [α]
  refine ⟨r,m,F,t,n, MaskBounds.slip ?_ ha'⟩
  refine {
    returned := rr
    at_readers _ := ie
    good := ?_
    sparse _ h := (of_decide_eq_true h).2
    supply := res.trans ?_
    charge := ?_
    local_case h := (g (.inl h)).elim
    wire_case h := (g (.inr h)).elim
  }
  · intro x l k
    simp only [m,read,decide_eq_true_eq,chk]
    constructor
    · rintro ⟨⟨h,agree⟩,hl⟩
      exact ⟨inj hl ⟨_,rfl⟩ (h ()), fun i => agree⟩
    rintro ⟨rfl,agree⟩
    exact ⟨⟨fun _ => rfl, agree ()⟩,⟨_,rfl⟩⟩
  · refine restrict (f := read) ?_
      (m := fun v => if v.1.2 ∈ Set.range j then 1 else 0) ?_ ?_
    · intro z v w e
      refine ⟨?_,?_, Bundle.unwrap_local α D z e.2⟩
      · rintro i rfl
        exact congrArg f (e.1.1 i rfl)
      · rintro i rfl
        exact congrArg f (e.1.2 rfl)
    · apply Layout.At.pure (s := y)
      intro v w e
      simp only [e.1.2 rfl]
    · intro v
      by_cases hv : P (read v) <;> simp [m,hv]
  rw [Bundle.single_charge,ie]
  have hR := (bits_nonneg D).trans h₁
  have pay : W (insert y a) * (η * bits D + d) ≤ u := by
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ hη.le)
      (le_abs_self d)) (W_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (W_mono ha') (by positivity)).trans hu)
  linarith only [pay,mul_le_mul_of_nonneg_left cost (W_nonneg (insert y a)),
    mul_le_mul_of_nonneg_left bitsD
      (sub_nonneg.mpr (W_mono (Finset.subset_insert y a)))]

open Filter

theorem clone : CopyBound K E := by
  intro s R ε hε
  obtain ⟨η,hη,e⟩ := exists_between (div_pos hε (show 0 < |W s * R|+1 by positivity))
  have pos : 0 < ε-η*(W s * R) := by
    linarith only [(lt_div_iff₀ (by positivity)).mp e, hη,
      mul_le_mul_of_nonneg_left (le_abs_self (W s * R)) hη.le]
  use ⌈R⌉₊
  apply eventually_atTop.1
  simp_rw [show ∀ a : Finset E, ∀ P : Prop, (a.Nonempty → a ⊆ s → P) =
      (a ∈ s.powerset.filter Finset.Nonempty → P) from by
        intro a P; simp [and_comm, and_imp]]
  apply (eventually_all_finset _).mpr
  intro a ha
  simp only [Finset.mem_filter,Finset.mem_powerset] at ha
  apply (eventually_all_finset _).mpr
  intro y hy
  obtain ⟨d,h⟩ := approx K E ha.2 ha.1 hy hη
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ)
    (eventually_ge_atTop (W s*d/(ε-η*(W s*R))))] with n hn
  apply h
  · positivity
  · exact mul_le_mul_of_nonneg_right (Nat.le_ceil R) (by positivity)
  · positivity
  linarith only [(div_le_iff₀ pos).mp hn]

end Copy.LabelMask

end OAI.NumberTheory.Transcendence.TensorRate
