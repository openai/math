module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.SplitSeries
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.SplitExtract
public import Mathlib.LinearAlgebra.Vandermonde


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.FF.Split

variable {p : ℕ} [Fact p.Prime]

open Matrix

variable {M : Model p} {h k : ℕ} [NeZero k]

/-! ### A separating constant -/

lemma fixed_norm {x : M.F} (hx : fr p k x = x) : x = 0 ∨ ‖x‖ = 1 := by
  by_cases h : x = 0
  · exact .inl h
  right
  have hp : 1 < p^k := one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne k)
  have e : x^(p^k-1) * x = x := by rwa [← pow_succ, Nat.sub_add_cancel hp.le, ← fr_nat]
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.sub_pos_of_lt hp).ne').mp
  rw [← norm_pow, show x^(p^k-1) = 1 from mul_right_cancel₀ h (e.trans (one_mul _).symm),
    norm_one]

lemma fixed_le {x : M.F} (hx : fr p k x = x) : ‖x‖ ≤ 1 := by
  rcases fixed_norm hx with h | h <;> simp [h]

lemma carry_bound {x y : M.F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖M.lo (M.teich x) + M.lo (M.teich y) - M.lo (M.teich (x+y))‖ < 1 := by
  refine lt_of_le_of_lt ?_ (Padic.norm_p_lt_one (p := p))
  refine generated_le (closed_disk M.L (norm_nonneg (p : ℚ_[p]))) ?_ (M.carry x y)
  rintro _ ⟨n,a,hn,ha,rfl⟩
  change ‖(p : M.L)^n * _‖ ≤ _
  rw [← p_act, norm_smul, norm_zpow, M.norm_teich]
  have ha' := ha.trans (max_le hx hy)
  refine (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one (norm_nonneg _) ha' M.r_pos.le)).trans ?_
  exact (zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr (NeZero.ne _))
    Padic.norm_p_lt_one.le hn).trans_eq (zpow_one _)

lemma fixed_teich_inj {x y : M.F} (hx : fr p k x = x) (hy : fr p k y = y)
    (he : M.teich x = M.teich y) : x = y := by
  have hxy : fr p k (x-y) = x-y := by rw [map_sub,hx,hy]
  rcases fixed_norm hxy with h | h
  · exact sub_eq_zero.mp h
  · have := carry_bound (fixed_le hxy) (fixed_le hy)
    rw [sub_add_cancel, he, add_sub_cancel_right, M.norm_teich, h, Real.one_rpow] at this
    exact (lt_irrefl _ this).elim

lemma separating_constant (M : Model p) (k : ℕ) [NeZero k] :
    ∃ c : Patches M k, start c = stop c ∧ Function.Injective c := by
  have hp := (Fact.out : p.Prime).one_lt
  have hq := one_lt_pow₀ hp (NeZero.ne k)
  have hq' := Nat.sub_pos_of_lt hq
  have : NeZero (↑(p^k-1 : ℕ) : M.F) := by
    rw [Nat.cast_sub hq.le, Nat.cast_pow, CharP.cast_eq_zero M.F, zero_pow (NeZero.ne k),
      Nat.cast_one, zero_sub]
    exact ⟨neg_ne_zero.mpr one_ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot M.F (p^k-1)
  have f : fr p k ζ = ζ := by
    rw [fr_nat, ← Nat.sub_add_cancel hq.le, pow_succ, hζ.pow_eq_one, one_mul]
  have fi (i : ℤ) : fr p k (fr p i ζ) = fr p i ζ := by
    rw [← fr_add, add_comm, fr_add, f]
  have lt (i : ZMod k) : p^i.val-1 < p^k-1 := by
    have : p^i.val < p^k := pow_right_strictMono₀ hp i.val_lt
    omega
  refine ⟨fun i => M.teich (fr p i.val ζ), ?_, fun i j he => ?_⟩
  · ext i
    have e : fr p 1 (fr p i.val ζ) = fr p (i+1).val ζ := by
      rw [← fr_add, add_comm 1]
      conv_lhs => rw [show (i.val : ℤ)+1 = (i+1).val + k * (if i+1=0 then 1 else 0) by
        rw [next_val, sub_add_cancel]]
      split
      · rw [mul_one, fr_add, f]
      · rw [mul_zero, add_zero]
    simp only [start_apply, stop_apply, M.hi_teich, ← fr_one, e]
  · have e := fixed_teich_inj (fi i.val) (fi j.val) he
    rw [fr_nat, fr_nat] at e
    have hi : 1 ≤ p^i.val := Nat.one_le_pow _ _ hp.le
    have hj : 1 ≤ p^j.val := Nat.one_le_pow _ _ hp.le
    have hij : p^i.val-1 = p^j.val-1 := by
      apply hζ.pow_inj (lt i) (lt j)
      apply mul_right_cancel₀ (hζ.ne_zero hq'.ne')
      rwa [← pow_succ, ← pow_succ, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj]
    exact ZMod.val_injective k ((pow_right_strictMono₀ hp).injective
      (show p^i.val = p^j.val by omega))

/-! ### Push-forward matrix -/

namespace Bundle
variable (π : ZMod k →+* ZMod h)

def transition (L : Line M k) (i : ZMod h) : Matrix (Sheet π) (Sheet π) M.L :=
  .of fun a b => if nextSheet π i a = b then L (lift π i a) else 0

lemma transition_left (L : Line M k) (i : ZMod h) {n : Type}
    (X : Matrix (Sheet π) n M.L) (a b) :
    (transition π L i * X) a b =
      (L (lift π i a) : M.L) * X (nextSheet π i a) b := by
  simp [mul_apply, transition]

lemma transition_right (L : Line M k) (i : ZMod h) {n : Type}
    (X : Matrix n (Sheet π) M.L) (b a) :
    (X * transition π L i) b (nextSheet π i a) =
      X b a * (L (lift π i a) : M.L) := by
  simp [mul_apply, transition]

lemma transition_unit (L : Line M k) (i : ZMod h) : IsUnit (transition π L i) := by
  apply (onto_iff_unit _).mp
  refine ⟨.of fun b a => if nextSheet π i a = b then (L (lift π i a) : M.L)⁻¹ else 0, ?_⟩
  ext a a'
  by_cases a = a'
  · subst a'; simp [transition_left]
  · simp [transition_left, *, Ne.symm]

def push (L : Line M k) : Bundle M h (Sheet π) where
  mat := pack (transition π L)
  det_unit := by
    rw [← isUnit_iff_isUnit_det, slice_unit]
    exact transition_unit π L

lemma push_slice (L : Line M k) (i) : slice (push π L).mat i = transition π L i := rfl

/-- The matrix with one column for each sheet. -/
def gather {n : Type} (x : Col M k n) : Matrix n (Sheet π) (Patches M h) :=
  .of fun b a i => x b () (lift π i a)

omit [NeZero k] in
lemma gather_zero_iff {n : Type} (x : Col M k n) : gather π x = 0 ↔ x = 0 := by
  constructor
  · intro e
    ext b ⟨⟩ j
    rw [← lift_label π j]
    exact congrArg (fun T => T b (label π j) (π j)) e
  · rintro rfl; rfl

omit [NeZero k] in
lemma gather_surj {n : Type} (X : Matrix n (Sheet π) (Patches M h)) :
    ∃ x, gather π x = X := by
  refine ⟨.of fun b _ j => X b (label π j) (π j), ?_⟩
  ext
  simp [gather, label_lift, proj_lift]

variable {L : Line M k} {n : Type} [Fintype n] [DecidableEq n]

lemma mor_gather (E : Bundle M h n) (x : Col M k n) :
    (push π L).Mor E (gather π x) ↔ (line L).Mor (E.pull π) x := by
  rw [mor_iff_slices, mor_iff_slices]
  have key (i : ZMod h) (a : Sheet π) (b : n) :
      let j := lift π i a
      let a' := nextSheet π i a
      ((slice (gather π x) i).map M.hi * slice (push π L).mat i) b a' =
        ((slice x j).map M.hi * slice (line L).mat j) b () ∧
      (slice E.mat i * (slice (gather π x) (i+1)).map M.lo) b a' =
        (slice (E.pull π).mat j * (slice x (j+1)).map M.lo) b () := by
    dsimp only
    constructor
    · rw [push_slice, transition_right, mul_apply, Fintype.sum_unique]
      rfl
    · simp only [slice_pull, proj_lift, mul_apply, map_apply, slice_apply, gather,
        of_apply, lift_nextSheet]
  constructor
  · intro he j
    ext b ⟨⟩
    rw [← lift_label π j, ← (key _ _ _).1, ← (key _ _ _).2, he]
  · intro he i
    ext b a'
    obtain ⟨a, rfl⟩ := (nextSheet π i).surjective a'
    rw [(key i a b).1, (key i a b).2, he]

lemma push_vanish (hd : 0 < L.degree) (X) (hX : (push π L).Mor (line 1) X) : X = 0 := by
  obtain ⟨x, rfl⟩ := gather_surj π X
  rw [mor_gather] at hX
  rw [gather_zero_iff]
  by_contra! ne
  have hle := has_line.mp (show (line 1).Has L from ⟨_,hX,ne⟩)
  rw [Line.degree_one] at hle
  exact hd.not_ge hle

/-- Transfer a section, placing entries from corresponding sheets. -/
def distribute (z : Patches M k) : Col M h (Sheet π) :=
  .of fun a _ i => z (lift π i a)

omit [NeZero k] in
lemma distribute_ne {z : Patches M k} (hz : z ≠ 0) : distribute π z ≠ 0 := by
  intro e; apply hz
  ext j
  rw [← lift_label π j]
  exact congrArg (fun T => T (label π j) () (π j)) e

lemma distribute_section {z : Patches M k} (hz : L.Section z) :
    (line 1).Mor (push π L) (distribute π z) := by
  rw [mor_section]
  refine slice_ext fun i => ?_
  rw [slice_mul, push_slice]
  ext a ⟨⟩
  rw [transition_left]
  change M.hi (z (lift π i a)) = _ * M.lo (z (lift π (i+1) (nextSheet π i a)))
  rw [lift_nextSheet, hz]

lemma moments_zero {R I : Type*} [CommRing R] [IsDomain R] [Fintype I] {f v : I → R}
    (hf : Function.Injective f) (h : ∀ m : ℕ, ∑ a, v a * f a ^ m = 0) (a : I) : v a = 0 := by
  let e := (Fintype.equivFin I).symm
  have h0 : v ∘ e = 0 := eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (hf.comp e.injective) fun j =>
      (e.sum_comp (fun a => v a * f a ^ j.val)).trans (h _)
  obtain ⟨i, rfl⟩ := e.surjective a
  exact congrFun h0 i

lemma push_spans (hd : 0 ≤ L.degree) : (push π L).Spans 1 := by
  obtain ⟨z,hz,nz⟩ := Line.exists_section hd
  obtain ⟨c,hc,ic⟩ := separating_constant M k
  intro i r hr
  let v a := r () a * z (lift π i a)
  have h (t : ℕ) : (1 : Line M k).Section (c^t) := by
    intro j
    simpa [start_apply, stop_apply] using congrFun (show start (c^t) = stop (c^t) by simp [hc]) j
  have moment (t : ℕ) : ∑ a, v a * (c ∘ lift π i) a ^ t = 0 := by
    have s : L.Section (z*c^t) := by simpa using hz.mul (h t)
    have := congrArg (fun Y => Y () ()) (hr _ (distribute_section π s))
    simpa [mul_apply, slice_apply, distribute, v, mul_assoc] using this
  ext ⟨⟩ a
  exact (mul_eq_zero.mp (moments_zero (ic.comp (Function.LeftInverse.injective
    (label_lift π i))) moment a)).resolve_right (hz.nowhere nz _)

variable [NeZero h]

lemma expression_sheet (r : Matrix Unit (Sheet π) (Edges M h)) (z : Patches M k)
    (i : ZMod h) :
    (r * (distribute π z).map stop) () () i =
      ∑ j, (if π j = i+1 then r () (label π j) i else 0) * M.lo (z j) := by
  conv_rhs => rw [← (sheets π).sum_comp, Fintype.sum_prod_type]
  simp only [sheets, Equiv.coe_fn_mk, proj_lift, label_lift]
  rw [Finset.sum_eq_single (i+1)]
  · simp [mul_apply, distribute, stop_apply]
  · intro i' _ ne; simp [ne]
  · simp

lemma push_kernel : (push π (standard M k 1)).Kernel := by
  intro r
  obtain ⟨z,nz,hz,y,hy⟩ := analytic_kernel (M := M)
    (fun i j => if π j = i+1 then r () (label π j) i else 0)
  refine ⟨_,distribute_ne π nz,distribute_section π hz,box y,?_⟩
  ext ⟨⟩ ⟨⟩ i
  change M.hi (y i) = (standard M h (-1) i : M.L) * M.lo (y (i+1)) + _
  rw [expression_sheet, ← hy, add_sub_cancel]

lemma provides (M : Model p) : Provides M := by
  intro h k _ _ π n _ _ E he
  obtain ⟨x,hx,nx⟩ := he
  have hd : 0 < (standard M k 1).degree := by simp
  exact ⟨_, ⟨push_spans π hd.le, push_vanish π hd⟩, push_kernel π, gather π x,
    (mor_gather ..).mpr hx, fun e => nx ((gather_zero_iff ..).mp e)⟩

/-- Existence of sections in nonnegative degree. -/
theorem has_section [Nonempty n] {E : Bundle M h n} (hm : E.Mer) (hd : 0 ≤ E.degree) :
    E.Has 1 :=
  effective_section (provides M) hm hd

/-! ## Splitting -/

variable {m : Type} [Fintype m] [DecidableEq m]
variable {E : Bundle M h n} {F : Bundle M h m}

lemma diag_unit {R : Type} [CommRing R] (a : n → R) (ha : ∀ i, IsUnit (a i)) :
    IsUnit (diagonal a).det := by
  rw [det_diagonal]
  generalize (Finset.univ : Finset n) = s
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi]; exact (ha i).mul ih

def lines (L : n → Line M h) : Bundle M h n :=
  ⟨diagonal (fun i => (L i).values), diag_unit _ (fun i => (L i).unit)⟩

def Splits (E : Bundle M h n) := ∃ L : n → Line M h, (lines L).Iso E

omit [NeZero h] in
lemma lines_mat (L : n → Line M h) :
    (lines L).mat = diagonal (fun i => (L i).values) := rfl

lemma lines_degree (L : n → Line M h) :
    (lines L).degree = ∑ i, (L i).degree := by
  have aux (s : Finset n) :
      (Line.values (∏ i ∈ s, L i) = ∏ i ∈ s, (L i).values) ∧
      Line.degree (∏ i ∈ s, L i) = ∑ i ∈ s, (L i).degree := by
    induction s using Finset.induction with
    | empty => simp; rfl
    | @insert i s hi ih => simp [hi,values_mul,ih]
  rw [← (aux Finset.univ).2, degree]
  exact congrArg Line.degree (values_injective (by
    rw [det_values, (aux _).1, lines_mat, det_diagonal]))

section
omit [NeZero h]

lemma lines_reindex (L : n → Line M h) (e : m ≃ n) :
    (lines (L ∘ e)).Iso (lines L) := by
  refine ⟨Fintype.card_congr e, .of fun i j => if i = e j then 1 else 0,
    ?_, .of fun j i => if j = e.symm i then 1 else 0, ?_⟩
  · rw [Mor, lines_mat, lines_mat]
    ext i j : 1
    rw [diagonal_mul,mul_diagonal]
    by_cases h : i = e j <;> simp [h]
  · ext : 1
    simp [mul_apply, one_apply]

lemma Splits.transport (he : E.Splits) (hiso : E.Iso F) : F.Splits := by
  obtain ⟨L,hL⟩ := he
  exact ⟨_, (lines_reindex L (Fintype.equivOfCardEq hiso.card.symm)).trans (hL.trans hiso)⟩

lemma Splits.empty [IsEmpty n] : E.Splits := ⟨1, iso_empty ..⟩

lemma lines_summand (L : n → Line M h) (i : n) : (lines L).Summand (L i) := by
  refine ⟨.of fun j _ => if j=i then 1 else 0, .of fun _ j => if j=i then 1 else 0,
    ?_, ?_, ?_⟩
  · rw [mor_from_line, lines_mat]
    ext j _ : 1
    rw [diagonal_mul]
    by_cases j=i <;> simp [*]
  · rw [Mor, line_mat, lines_mat, box_mul]
    ext _ j : 1
    rw [mul_diagonal]
    by_cases j=i <;> simp [*]
  · ext : 1; simp [mul_apply]

lemma Splits.twist (he : E.Splits) (K : Line M h) : (E.twist K).Splits := by
  obtain ⟨L,hL⟩ := he
  have e : lines (fun i => K * L i) = (lines L).twist K := by
    apply Bundle.ext
    rw [lines_mat,twist_mat,lines_mat]
    ext i j : 1
    by_cases i=j <;> simp [*, values_mul]
  exact ⟨_, e.symm ▸ hL.twist K⟩

lemma Splits.upper_zero (he : E.Splits) (K : Line M h) : (upper K E 0).Splits := by
  obtain ⟨L,hL⟩ := he
  obtain ⟨V,hV,oV⟩ := hL.projects
  let U (j : Unit ⊕ n) := Sum.elim (fun _ => K) L j
  have e : lines U = upper K (lines L) 0 := by
    apply Bundle.ext
    rw [lines_mat, upper_mat, lines_mat]
    ext (i|i) (j|j) : 1 <;> simp [diagonal_apply, U, box_apply]
  refine ⟨U, ?_⟩
  rw [e]
  exact upper_iso _ _ _ rfl (mor_id _) onto_one hV oV (by simp)

end

lemma Splits.small_summand [Nonempty n] (he : E.Splits) (hd : E.degree ≤ 0) :
    ∃ K, E.Summand K ∧ K.degree ≤ 0 := by
  obtain ⟨L,hL⟩ := he
  rw [← hL.degree, lines_degree] at hd
  obtain ⟨i,hi⟩ : ∃ i, (L i).degree ≤ 0 := by
    by_contra! hn
    exact hd.not_gt (Finset.sum_pos (fun i _ => hn i) Finset.univ_nonempty)
  exact ⟨_,(lines_summand L i).transport hL,hi⟩

def Potential (E : Bundle M h n) :=
  ∃ k : ℕ, ∃ _ : NeZero k, ∃ π : ZMod k →+* ZMod h, (E.pull π).Splits

lemma Splits.potential (he : E.Splits) : E.Potential :=
  ⟨h, inferInstance, RingHom.id _, he⟩

section
omit [NeZero h] [NeZero k]

lemma Potential.of_pull (he : (E.pull π).Potential) : E.Potential := by
  obtain ⟨l,hl,g,hg⟩ := he
  exact ⟨l,hl,π.comp g,hg⟩

lemma Potential.transport (he : E.Potential) (hiso : E.Iso F) : F.Potential := by
  obtain ⟨l,hl,g,hg⟩ := he
  exact ⟨l,hl,g,hg.transport (hiso.pull g)⟩

lemma Potential.twist (he : E.Potential) (K : Line M h) : (E.twist K).Potential := by
  obtain ⟨l,hl,g,hg⟩ := he
  exact ⟨l,hl,g,hg.twist (K.pull g)⟩

lemma Potential.upper_zero (he : E.Potential) (K : Line M h) : (upper K E 0).Potential := by
  obtain ⟨l,hl,g,hg⟩ := he
  refine ⟨l,hl,g,?_⟩
  rw [pull_upper, Matrix.map_zero _ (map_zero _)]
  exact hg.upper_zero _

end

omit [NeZero h] in
lemma split_line (K : Line M h) : (line K).Splits := by
  have e : line K = lines (fun _ : Unit => K) :=
    Bundle.ext (by ext ⟨⟩ ⟨⟩ : 1; rw [lines_mat, line_mat, box_apply, diagonal_apply_eq])
  rw [e]
  exact ⟨_,Iso.refl _⟩

def PotentialBelow (M : Model p) (b : ℕ) : Prop :=
  ∀ {h : ℕ} [NeZero h] {n : Type} [Fintype n] [DecidableEq n] (E : Bundle M h n),
    Fintype.card n < b → E.Mer → E.Potential

lemma potential_deg_zero [Nonempty n] (ih : PotentialBelow M (Fintype.card n))
    (hm : E.Mer) (hd : E.degree = 0) : E.Potential := by
  obtain ⟨K,hK,Q,r,e⟩ := (has_section hm hd.ge).extract
  rw [Line.degree_one] at hK
  rcases isEmpty_or_nonempty (TailIndex n) with hempty | hn
  · exact ((split_line K).transport (e.trans (upper_empty ..)).symm).potential
  obtain ⟨k,hk,π,hs⟩ := ih Q (tail_lt n) (hm.projects (e.projects.trans (upper_projects ..)))
  rw [e.degree, degree_upper] at hd
  obtain ⟨L,sL,hL⟩ := hs.small_summand (by
    rw [degree_pull]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega))
  have hle : L.degree ≤ (K.pull π).degree :=
    hL.trans (by rw [Line.degree_pull]; positivity)
  have ep := e.pull π
  rw [pull_upper] at ep
  obtain ⟨W,ew⟩ := ((sL.lift_upper hle _).transport ep.symm).extract
  have pw := ih W (tail_lt n) ((hm.pull π).projects (ew.projects.trans (upper_projects ..)))
  exact Potential.of_pull π ((pw.upper_zero L).transport ew.symm)

lemma potential_step (ih : PotentialBelow M (Fintype.card n)) (hm : E.Mer) :
    E.Potential := by
  rcases isEmpty_or_nonempty n with h | hne
  · exact Splits.empty.potential
  obtain ⟨k, hk, π, hπ⟩ := sheet_cover (h := h) _ (Fintype.card_pos (α := n))
  let K := standard M k (-E.degree)
  have hd : ((E.pull π).twist K).degree = 0 := by
    rw [degree_twist, Line.degree_standard, degree_pull, hπ, mul_neg, neg_add_cancel]
  have hs := potential_deg_zero ih ((hm.pull π).twist K) hd
  apply Potential.of_pull π
  rw [← twist_inv (E.pull π) K]
  exact hs.twist K⁻¹

lemma potential_all (M : Model p) (b : ℕ) : PotentialBelow M b := by
  induction b with
  | zero =>
    intro _ _ _ _ _ _ lt
    exact (Nat.not_lt_zero _ lt).elim
  | succ b ih =>
    intro _ _ _ _ _ E lt
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with lt|rfl
    · exact ih E lt
    · exact potential_step ih

theorem potential (hm : E.Mer) : E.Potential :=
  potential_all M (Fintype.card n + 1) E (Nat.lt_succ_self _) hm

/-! ### Putting lines in standard form -/

lemma iso_lines_diag (L K : n → Line M h) (hd : ∀ i, (L i).degree = (K i).degree) :
    (lines L).Iso (lines K) := by
  have h0 (i) : Line.degree (K i / L i) = 0 := by simp [hd]
  choose x hx sx using fun i => Line.unit_section (h0 i)
  refine ⟨rfl, diagonal x, ?_, ?_⟩
  · rw [Mor, lines_mat, lines_mat, diagonal_map (map_zero _), diagonal_map (map_zero _),
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i j
    have e := sx i j
    rw [Pi.div_apply, Units.val_div_eq_div_val, div_mul_eq_mul_div, eq_div_iff (L i j).ne_zero] at e
    exact e
  · rw [onto_iff_unit, isUnit_iff_isUnit_det]
    exact diag_unit _ fun i => Pi.isUnit_iff.mpr (hx i)

def stdDiag (w : n → ℤ) (i : ZMod h) : Matrix n n M.L :=
  diagonal fun j => (p : M.L) ^ (if i+1 = 0 then w j else 0)

omit [NeZero h] in
lemma stdDiag_mul_neg (w : n → ℤ) (i : ZMod h) :
    stdDiag (M := M) w i * stdDiag (-w) i = 1 := by
  rw [stdDiag,stdDiag,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext j
  rw [← zpow_add₀ (NeZero.ne _)]
  split <;> simp

lemma splitting_standard (hs : E.Splits) :
    ∃ (w : n → ℤ) (X : ZMod h → GL n M.A),
      ∀ i, (X i).val.map M.hi =
        slice E.mat i * (X (i+1)).val.map M.lo * stdDiag (-w) i := by
  obtain ⟨L,e⟩ := hs
  let w (j) := (L j).degree
  let K (j) := standard M h (w j)
  obtain ⟨Y,hY,oY⟩ := ((iso_lines_diag K L (fun _ => Line.degree_standard _)).trans e).projects
  rw [onto_iff_unit, slice_unit] at oY
  refine ⟨w, fun i => (oY i).unit, fun i => ?_⟩
  change (slice Y i).map _ = _ * (slice Y (i+1)).map _ * _
  have eK : slice (lines K).mat i = stdDiag w i := by
    rw [slice, lines_mat, diagonal_map (map_zero _)]
    rfl
  rw [← hY.slice_eq, eK, Matrix.mul_assoc, stdDiag_mul_neg, Matrix.mul_one]

/-! ### The single initial transition -/

def initial (D : GL n M.L) : Bundle M 1 n where
  mat := pack (fun _ => D⁻¹.val)
  det_unit := by
    rw [← isUnit_iff_isUnit_det, slice_unit]
    exact fun _ => D⁻¹.isUnit

lemma initial_mat (D : GL n M.L) (i) : slice (initial D).mat i = D⁻¹.val := rfl

lemma initial_mer (D : GL n M.L) (F : Matrix n n M.A) (d : ℤ) (hdet : F.det ≠ 0)
    (he : D.val * F.map M.hi = ((p : M.L)^d) • F.map M.lo) :
    (initial D).Mer := by
  have eq : (p : M.L)^(-d) • F.map M.hi = D⁻¹.val * F.map M.lo := by
    have hz : F.map M.lo = ((p : M.L)^d)⁻¹ • (D.val * F.map M.hi) := by
      rw [he, inv_smul_smul₀ (zpow_ne_zero _ (NeZero.ne _))]
    rw [hz, Matrix.mul_smul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, zpow_neg]
  let L := standard M 1 (-d)
  let x (j : n) : Col M 1 n := .of fun a _ _ => F a j
  have sx (j) : (line L).Mor (initial D) (x j) := by
    rw [mor_from_line]
    refine slice_ext fun i => ?_
    rw [slice_smul, slice_mul, initial_mat]
    have hl : L.values i = (p : M.L)^(-d) :=
      (standard_apply ..).trans (by rw [ite_eq_left (Subsingleton.elim _ _)])
    rw [hl]
    ext a b
    exact congrArg (fun Y => Y a j) eq
  refine ⟨L, fun i r hr => ?_⟩
  ext a b
  have zero : r a = 0 :=
    eq_zero_of_vecMul_eq_zero hdet (funext fun j => congrArg (fun Y => Y a ()) (hr _ (sx j)))
  exact congrFun zero b

end Bundle
end OAI.NumberTheory.Transcendence.FF.Split

namespace OAI.NumberTheory.Transcendence.FF
open Split.Bundle

theorem Splitting.assemblyStep : Splitting := by
  intro p hp M n fn dn D F d hdet he
  obtain ⟨h, hn, π, hs⟩ := potential (initial_mer D F d hdet he)
  obtain ⟨w,X,hX⟩ := splitting_standard hs
  refine ⟨h,NeZero.pos _, w,X,fun i => ?_⟩
  rw [hX, slice_pull, initial_mat, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rfl

end OAI.NumberTheory.Transcendence.FF
