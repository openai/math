module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import OAI.NumberTheory.Transcendence.Curves.Paths.Matrices
public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsTopology
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Intertwine

/-!
# Magnus-coordinate operations for the arithmetic Hoffman argument

We work mostly in principal units of the noncommutative series ring on
two letters. This file collects some substitution calculus, and proves
uniqueness and recovery of normalized conjugators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic

open Curves Series Function

abbrev PowS (R : Type) [CommRing R] := Words R Bool
abbrev U (R : Type) [CommRing R] := ↥(principal R Bool .top)

variable {R S : Type} [CommRing R] [CommRing S]

/-- The candidate generators in Betti coordinates. -/
def x (i : Bool) : U R := ⟨1 + X i, by simp⟩

theorem x_val (i : Bool) : (x i : U R).val = 1 + X i := rfl

@[simp] theorem x_letter (i j : Bool) :
    (x i : U R).val [j] = if i = j then 1 else 0 := by
  simp [x_val, one_apply, X_apply, eq_comm]

/-- Substitute series for `x`. -/
def send (a : Bool → U R) : PowS R →ₐ[R] PowS R :=
  subst (fun i => (a i).val - 1) (by simp)

@[simp] theorem aug_send (a : Bool → U R) (f : PowS R) : aug (send a f) = aug f :=
  aug_subst ..

def runU (a : Bool → U R) : U R →* U R :=
  ((send a).toMonoidHom.comp (principal R Bool .top).subtype).codRestrict _ (fun f => by
    change aug (send a f.val) = 1
    simp)

theorem val_runU (a : Bool → U R) (f : U R) :
    (runU a f).val = send a f.val := rfl

@[simp] theorem send_X (a : Bool → U R) (i : Bool) :
    send a (X i) = (a i).val - 1 :=
  subst_X ..

@[simp] theorem runU_x (a : Bool → U R) (i : Bool) : runU a (x i) = a i :=
  Subtype.ext (by simp [val_runU, x_val])

theorem runU_runU (a b : Bool → U R) (f : U R) :
    runU a (runU b f) = runU (fun i => runU a (b i)) f := by
  apply Subtype.ext
  rw [val_runU, val_runU, val_runU, ← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  exact alg_ext_aug (by simp [val_runU]) (by simp)

@[simp] theorem runU_id (f : U R) : runU x f = f :=
  Subtype.ext (DFunLike.congr_fun (f := send x) (g := AlgHom.id R _)
    (alg_ext_aug (by simp [x_val]) (by simp)) f.val)

/-- Map coefficients. -/
def carry (φ : R →+* S) : U R →* U S :=
  ((map φ).toMonoidHom.comp (principal R Bool .top).subtype).codRestrict _ (fun f => by
    change aug (map φ f.val) = 1
    simp)

theorem val_carry (φ : R →+* S) (f : U R) :
    (carry φ f).val = map φ f.val := rfl

theorem carry_inj {φ : R →+* S} (hφ : Injective φ) : Injective (carry φ) :=
  fun _ _ h => Subtype.ext (map_injective hφ (congrArg Subtype.val h))

theorem exists_carry (φ : R →+* S) (hφ : Injective φ) (f : U S)
    (h : ∀ w, f.val w ∈ Set.range φ) :
    ∃ g, carry φ g = f := by
  obtain ⟨g, hg⟩ := (exists_map_iff φ f.val).mpr h
  refine ⟨⟨g, show aug g = 1 from hφ ?_⟩, Subtype.ext hg⟩
  rw [← aug_map, hg, map_one]
  exact f.property

theorem carry_runU (φ : R →+* S) (a : Bool → U R) (f : U R) :
    carry φ (runU a f) = runU (fun i => carry φ (a i)) (carry φ f) := by
  apply Subtype.ext
  simp [val_carry, val_runU, send, map_subst]

@[simp] theorem carry_x (φ : R →+* S) (i : Bool) : carry φ (x i) = x i :=
  Subtype.ext (by simp [val_carry, x_val])

/-- Leading coefficient criterion also at infinite level. -/
theorem bijective_subst_words {R α β : Type*} [CommRing R] [Fintype α] [Finite β]
    (g : α → Words R β) (hg : ∀ i, aug (g i) = 0)
    (h : Bijective (Matrix.of fun j i => g i [j]).mulVec) :
    Bijective (subst g hg) := by
  have hb (n : ℕ) : Bijective (subst (fun i => cut n (g i)) (by simp [cut, hg])) := by
    apply bijective_subst
    intro hn
    have ht (j i) : cut n (g i) [j] = g i [j] := trunc_apply _ _ hn
    simpa only [ht]
  constructor
  · intro f f' he
    refine trunc_ext fun n hn => (hb n).1 ?_
    simpa only [cut, trunc_subst] using congrArg (trunc hn) he
  · intro f
    choose k hk using fun n => (hb n).2 (cut n f)
    have hc (m n : ℕ) (h : Bound.fin m ≤ Bound.fin n) (_ : Bound.fin n ≤ .top) :
        trunc h (k n) = k m := by
      apply (hb m).1
      rw [hk]
      simpa only [cut, trunc_subst, trunc_trunc] using congrArg (trunc h) (hk n)
    refine ⟨ofTrunc (fun n _ => k n), trunc_ext fun n hn => ?_⟩
    rw [trunc_subst, trunc_ofTrunc _ hc]
    exact hk n

def Leading (a : Bool → U R) (t : R) : Prop :=
  ∀ i j, (a i).val [j] = if i = j then t else 0

namespace Leading

variable {a : Bool → U R} {t : R} (h : Leading a t)
include h

theorem run (f : U R) (j : Bool) :
    (runU a f).val [j] = t * f.val [j] := by
  rw [val_runU, send, subst_single]
  simp [h _, one_apply]

theorem bijective (ht : IsUnit t) : Bijective (runU a) := by
  have hb : Bijective (send a) := by
    apply bijective_subst_words
    convert (ht.smul_bijective (β := Bool → R)) using 1
    ext v j
    simp [Matrix.mulVec, dotProduct, h _, one_apply]
  constructor
  · intro f g he
    exact Subtype.ext (hb.1 (congrArg Subtype.val he))
  · intro f
    obtain ⟨g, hg⟩ := hb.2 f.val
    refine ⟨⟨g, show aug g = 1 from ?_⟩, Subtype.ext hg⟩
    rw [←aug_send a, hg]
    exact f.property

end Leading

/-! ## Coordinate projections -/

def mask (i j : Bool) : U R := if j = i then x j else 1

def axis (i : Bool) : U R →* U R := runU (mask i)

@[simp] theorem axis_x (i j : Bool) :
    axis i (x j : U R) = if j = i then x j else 1 :=
  runU_x _ _

theorem carry_axis (φ : R →+* S) (i : Bool) (f : U R) :
    carry φ (axis i f) = axis i (carry φ f) := by
  simp [axis, carry_runU, mask, apply_ite]
  rfl

theorem axis_val (i : Bool) (f : U R) (w : List Bool) :
    (axis i f).val w = if ∀ j ∈ w, j = i then f.val w else 0 := by
  have hm (v : List Bool) :
      (v.map (fun j => (mask i j : U R).val - 1)).prod =
        if ∀ j ∈ v, j = i then W v else 0 := by
    induction v with
    | nil => simp
    | cons j v ih =>
      rw [List.map_cons, List.prod_cons, ih]
      by_cases e : j = i
      · simp [mask, e, x_val, W_cons, mul_ite]
      · simp [mask, e]
  rw [axis, val_runU, send, subst_apply, Finset.sum_eq_single (⟨w, le_rfl⟩ : Word Bool w.length)]
  · rw [hm]
    dsimp only
    split <;> simp [W_apply]
  · intro v _ h
    have : v.val ≠ w := fun e => h (by ext : 1; exact e)
    rw [hm]
    split <;> simp [W_apply, this]
  · simp

@[simp] theorem axis_replicate (i : Bool) (f : U R) (n : ℕ) :
    (axis i f).val (List.replicate n i) = f.val (List.replicate n i) := by
  simp [axis_val]

theorem axis_eq (i : Bool) (f g : U R)
    (h : ∀ n, f.val (List.replicate n i) = g.val (List.replicate n i)) :
    axis i f = axis i g := by
  refine Subtype.ext (Series.ext fun w _ => ?_)
  rw [axis_val, axis_val]
  split
  · rename_i e; rw [List.eq_replicate_of_mem e, h]
  · rfl

@[simp] theorem axis_twice (i : Bool) (f : U R) :
    axis i (axis i f) = axis i f :=
  axis_eq _ _ _ (by simp)

theorem axis_other {i j : Bool} (h : i ≠ j) (f : U R) :
    axis i (axis j f) = 1 := by
  rw [← map_one (axis i)]
  refine axis_eq _ _ _ ?_
  rintro (_|n)
  · exact (aug_principal (axis j f)).trans (aug_principal (1 : U R)).symm
  · rw [axis_val, ite_eq_right (fun e => h (e i (by simp)))]
    simp [List.replicate_succ, one_apply]

/-- Algebra conjugation. -/
def ad (d : U R) : PowS R →ₐ[R] PowS R :=
  (MulSemiringAction.toAlgEquiv R (PowS R) (ConjAct.toConjAct
    ((principal R Bool .top).subtype.toHomUnits d))).toAlgHom

theorem ad_apply (d : U R) (a : PowS R) :
    ad d a = d.val * a * (d⁻¹).val :=
  rfl

@[simp] theorem aug_ad (d : U R) (a : PowS R) :
    aug (ad d a) = aug a := by
  rw [ad_apply, map_mul, map_mul, aug_principal, aug_principal]
  simp

theorem runU_conj (d : U R) (a : Bool → U R) (f : U R) :
    runU (fun i => d * a i * d⁻¹) f = d * runU a f * d⁻¹ := by
  apply Subtype.ext
  rw [val_runU]
  change send _ _ = ((ad d).comp (send a)) f.val
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · intro i
    rw [send_X, AlgHom.comp_apply, send_X, map_sub, map_one, ad_apply]
    rfl
  · simp

/-- An intertwiner of two substitutions on `x i` works on the whole axis. -/
theorem intertwine_axis (a b : Bool → U R) (i : Bool) (d : U R)
    (h : d * a i = b i * d)
    (f : U R) (hf : axis i f = f) :
    d * runU a f = runU b f * d := by
  rw [← mul_inv_eq_iff_eq_mul, ← runU_conj, ←hf, axis, runU_runU, runU_runU]
  congr 2
  funext j
  unfold mask
  split
  · subst j; simp [h]
  · simp

theorem commute_axis (i : Bool) (f g : U R)
    (hf : axis i f = f) (hg : axis i g = g) : f * g = g * f := by
  have e : x i * f = f * x i := by
    simpa using intertwine_axis x x i (x i) rfl f hf
  simpa using intertwine_axis x x i f e.symm g hg

/-- Diagonal substitution = substitute the diagonal projection of each series. -/
def dia (a : Bool → U R) : Bool → U R :=
  fun i => axis i (a i)

theorem Leading.dia {a : Bool → U R} {t : R} (h : Leading a t) : Leading (dia a) t := by
  intro i j
  rw [Arithmetic.dia, axis_val, h]
  by_cases e : i = j <;> simp [e]

/-- A normalized pair of conjugators putting both series into single-letter form.
Normalization: the pure-letter coefficients of one conjugator are those of
the other, and both have augmentation 1 (already enforced by the type). -/
structure Solution (b a : Bool → U R) : Prop where
  inter (i : Bool) : b i * dia a i = a i * b i
  norm (i j k : Bool) : axis i (b j) = axis i (b k)

namespace Solution

variable {b a : Bool → U R}

theorem of_inter (e : Bool → U R)
    (hint : ∀ i, b i * e i = a i * b i)
    (he : ∀ i, axis i (e i) = e i) (i : Bool) :
    dia a i = e i := by
  have h := congrArg (axis i) (hint i)
  rw [map_mul, map_mul, he,
    commute_axis i _ _ (axis_twice ..) (he i)] at h
  exact (mul_right_cancel h).symm

variable (h : Solution b a)
include h

theorem proj_other {i j : Bool} (hne : i ≠ j) : axis i (a j) = 1 := by
  have e := congrArg (axis i) (h.inter j)
  rw [map_mul, map_mul, dia, axis_other hne, mul_one] at e
  exact (mul_eq_right.mp e.symm)

theorem axis_run (i : Bool) (f : U R) :
    axis i (runU a f) = runU (dia a) (axis i f) := by
  rw [axis, runU_runU, runU_runU]
  congr 2
  funext j
  change axis i (a j) = runU _ (mask i j)
  by_cases e : i = j
  · simp [mask, e, dia]
  · simp [h.proj_other e, mask, Ne.symm e]

theorem axis_inter (i : Bool) (f : U R) (hf : axis i f = f) :
    b i * runU (dia a) f = runU a f * b i :=
  intertwine_axis _ _ _ _ (h.inter i) _ hf

theorem dia_comp (z : Bool → U R) (i : Bool) :
    dia (fun j => runU a (z j)) i = runU (dia a) (dia z i) :=
  h.axis_run i _

theorem comp {b' a' : Bool → U R} (h' : Solution b' a') :
    Solution (fun i => runU a (b' i) * b i) (fun i => runU a (a' i)) where
  norm i j k := by
    rw [map_mul, map_mul, h.norm i j k, h.axis_run, h.axis_run, h'.norm i j k]
  inter i := by
    rw [mul_assoc, h.dia_comp, h.axis_inter i (dia a' i) (axis_twice ..),
      ← mul_assoc, ← map_mul, h'.inter, map_mul, mul_assoc]

theorem of_carry {φ : S →+* R} (hφ : Injective φ)
    {b' a' : Bool → U S}
    (hb : ∀ i, carry φ (b' i) = b i)
    (ha : ∀ i, carry φ (a' i) = a i) :
    Solution b' a' where
  norm i j k := carry_inj hφ (by rw [carry_axis, carry_axis, hb, hb, h.norm i j k])
  inter i := carry_inj hφ (by rw [map_mul, map_mul, dia, carry_axis, hb, ha]; exact h.inter i)

omit h in
theorem one : Solution (fun _ => 1) (x (R := R)) where
  norm _ _ _ := rfl
  inter i := by simp [dia]

private def reduced (b : Bool → U R) (i : Bool) : U R :=
  b i * (axis i (b i))⁻¹

omit h in
private theorem reduced_rep (i : Bool) (n : ℕ) :
    (reduced b i).val (List.replicate n i) = (1 : PowS R) (List.replicate n i) := by
  rw [←axis_replicate, reduced, map_mul, map_inv, axis_twice, mul_inv_cancel]
  rfl

private theorem reduced_inter (i : Bool) :
    (reduced b i).val * (dia a i).val = (a i).val * (reduced b i).val := by
  have hcomm := commute_axis i (axis i (b i))⁻¹ (dia a i) (by simp) (axis_twice ..)
  exact congrArg Subtype.val (show reduced b i * dia a i = _ by
    rw [reduced, mul_assoc, hcomm, ←mul_assoc, h.inter, mul_assoc])

private theorem restore (i : Bool) :
    reduced b i * axis i (reduced b (!i)) = b i := by
  simp [reduced, axis_other (show i ≠ (!i) by simp), h.norm i (!i) i]

theorem unique {b' : Bool → U R} (h' : Solution b' a)
    (hu : ∀ i, IsUnit ((dia a i).val [i])) : b = b' := by
  have e (i : Bool) : reduced b i = reduced b' i :=
    Subtype.ext (Series.ext fun w _ =>
      intertwine_unique (h.reduced_inter i) (h'.reduced_inter i)
        (by simp) (hu i) w (by simp) (by intros; rw [reduced_rep, reduced_rep]))
  funext i
  rw [← h.restore i, ← h'.restore i, e, e]

theorem recover {T : Type*} [SetLike T R] [SubringClass T R] (M : T)
    (ha : ∀ i w, (a i).val w ∈ M)
    (hu : ∀ i, ∃ z ∈ M, (dia a i).val [i] * z = 1)
    (i : Bool) (w) : (b i).val w ∈ M := by
  have ax (j : Bool) (f : U R) (hf : ∀ l, f.val l ∈ M) (l) : (axis j f).val l ∈ M := by
    rw [axis_val]
    split
    · exact hf _
    · exact zero_mem _
  have hred (j l) : (reduced b j).val l ∈ M :=
    recover_ring M (h.reduced_inter j) (by simp) (ha j) (ax j _ (ha j)) (hu j)
      l (by simp) (by
        intros; rw [reduced_rep, one_apply]; split
        · exact one_mem _
        · exact zero_mem _)
  rw [←h.restore i]
  exact mul_mem_coeff M (hred i) (ax _ _ (hred (!i))) w

theorem descend {φ : S →+* R} (hφ : Injective φ)
    {a' : Bool → U S}
    (ha : ∀ i, carry φ (a' i) = a i)
    (hu : ∀ i, IsUnit ((dia a' i).val [i])) :
    ∃ b', Solution b' a' ∧ ∀ i, carry φ (b' i) = b i := by
  have hb (j : Bool) : ∃ g, carry φ g = b j := by
    apply exists_carry φ hφ
    refine h.recover φ.range ?_ ?_ j
    · intro i w
      rw [←ha, val_carry, map_apply]
      exact ⟨_, rfl⟩
    · intro i
      obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (hu i)
      refine ⟨φ z, ⟨_, rfl⟩, ?_⟩
      rw [dia, ←ha, ←carry_axis, val_carry, map_apply, ←map_mul]
      rw [dia] at hz
      rw [hz, map_one]
  choose b' hb' using hb
  exact ⟨_, h.of_carry hφ hb' ha, hb'⟩

end Solution

section

variable [TopologicalSpace R] [IsTopologicalRing R]

theorem continuous_runU (a : Bool → U R) : Continuous (runU a) := by
  apply continuous_induced_rng.mpr
  exact continuous_subst continuous_subtype_val continuous_const (by simp)

@[fun_prop] theorem continuous_axis (i : Bool) : Continuous (axis i (R := R)) :=
  continuous_runU _

variable [T2Space R] [CompactSpace R]

/-- Normalized solutions over compact rings vary continuously. -/
theorem solution_continuous {X : Type*} [TopologicalSpace X]
    {a b : X → Bool → U R} (h : ∀ s, Solution (b s) (a s))
    (hu : ∀ s i, IsUnit ((dia (a s) i).val [i]))
    (hc : Continuous a) : Continuous b := by
  let G : Set (X × (Bool → U R)) := {p | Solution p.2 (a p.1)}
  have hd : IsClosed G := by
    have e : G =
        (⋂ i, {p | p.2 i * dia (a p.1) i = a p.1 i * p.2 i}) ∩
        (⋂ i, ⋂ j, ⋂ k, {p | axis i (p.2 j) = axis i (p.2 k)}) := by
      ext p
      simp only [G, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun w => ⟨w.inter, w.norm⟩, fun w => ⟨w.1, w.2⟩⟩
    rw [e]
    unfold dia
    exact IsClosed.inter
      (isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop))
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop))
  rw [continuous_iff_isClosed]
  intro s hs
  have e : b ⁻¹' s = Prod.fst '' (G ∩ Prod.snd ⁻¹' s) := by
    ext t
    refine ⟨fun ht => ⟨(t, b t), ⟨h t, ht⟩, rfl⟩, ?_⟩
    rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    change b t ∈ s
    rw [(h t).unique ht (hu t)]
    exact hy
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (hd.inter (hs.preimage continuous_snd))

end

theorem Solution.uncomp {b a b' z : Bool → U R} {t : R} (h : Solution b a)
    (h' : Solution b' (fun i => runU a (z i)))
    (hl : Leading a t) (ht : IsUnit t) :
    ∃ d, Solution d z ∧ ∀ i, b' i = runU a (d i) * b i := by
  choose d hd using fun i => (hl.bijective ht).2 (b' i * (b i)⁻¹)
  have e (i) : b' i = runU a (d i) * b i := by rw [hd, inv_mul_cancel_right]
  refine ⟨d, ⟨?_, ?_⟩, e⟩
  · intro i
    apply (hl.bijective ht).1
    apply mul_right_cancel (b := b i)
    rw [map_mul, map_mul, mul_assoc, ← h.axis_inter i (dia z i) (axis_twice ..),
      ← mul_assoc, ←e, mul_assoc (runU a (z i)), ←e, ← h.dia_comp]
    exact h'.inter i
  · intro i j k
    apply (hl.dia.bijective ht).1
    rw [← h.axis_run, ← h.axis_run, hd, hd]
    rw [map_mul, map_mul, map_inv, map_inv, h'.norm i j k, h.norm i j k]

theorem letter_mul (f g : U R) (j : Bool) :
    (f*g).val [j] = f.val [j] + g.val [j] := by
  rw [Submonoid.coe_mul, mul_single_letter]
  simp [add_comm]

theorem letter_inter {b y z : U R} (h : b * z = y * b) (j : Bool) :
    y.val [j] = z.val [j] := by
  have e := congrArg (fun v : U R => v.val [j]) h
  rw [letter_mul, letter_mul, add_comm] at e
  exact add_right_cancel e.symm

theorem carry_dia (φ : R →+* S) (a : Bool → U R) (i : Bool) :
    carry φ (dia a i) = dia (fun j => carry φ (a j)) i :=
  carry_axis ..

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic
