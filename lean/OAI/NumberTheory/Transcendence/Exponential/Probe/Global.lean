module

public import OAI.NumberTheory.Transcendence.Exponential.Probe.Spec
import OAI.NumberTheory.Transcendence.Exponential.Probe.Local
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# From packets to the lift obstruction

We show how an abundance of residue packets would violate `Lift.NoLift`.
By averaging, the padding symmetry wins a positive fraction of the time on
a positive fraction of test coordinates. For the numeric setup we use a
separate budget assertion `Supply`, proved elsewhere.

Here we work directly with the final board (including modulus, cells, etc.).
We construct both reference and masking certificates, the latter whenever
the local win indicators are numerous enough (subject to some size conditions).
We also verify the Chinese remaindering for carrier covariance: all identities
needed by the lift can be checked one prime at a time. No independence (of
Galois images, win events, etc.) is needed.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe

/-! ### Shift-surjectivity and uniform fibers -/

namespace Shiftable

variable {X Y : Type*} [AddGroup Y] {f : X → Y}

theorem uniform [Finite X] [Finite Y] (h : Shiftable f) :
    ∃ e : X ≃ Y × Fin (Nat.card X / Nat.card Y), ∀ x, (e x).1 = f x := by
  let Z := {x // f x = 0}
  choose g hg using fun y => h (-y)
  let s (y : Y) : {x // f x = y} ≃ Z :=
    (g y).subtypeEquiv fun x => by rw [hg, ← sub_eq_add_neg, sub_eq_zero]
  let t := (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaEquivProdOfEquiv s)
  have hc : Nat.card X = Nat.card Y * Nat.card Z := (Nat.card_congr t).trans (Nat.card_prod _ _)
  rw [Nat.div_eq_of_eq_mul_right Nat.card_pos hc]
  exact ⟨t.trans (.prodCongr (.refl _) (Finite.equivFin Z)), fun _ => rfl⟩

theorem reference {B : Board} {pad : B.Pad}
    (h : ∀ k, Shiftable fun z i => B.reads pad i k z) : B.Reference pad := by
  choose e he using fun k => uniform (h k)
  exact ⟨_, Nat.zero_lt_of_lt (e 0 0).2.isLt, fun k => ⟨e k, fun z i => congrFun (he k z) i⟩⟩

end Shiftable

namespace Board

variable {I : Type}

structure CRT (B : Board) (p : I → Nat.Primes) where
  iso : ZMod B.n ≃+* ((i : I) → ZMod (p i))

namespace CRT

variable {B : Board} {p : I → Nat.Primes} (R : B.CRT p)

def red (i : I) : ZMod B.n →+* ZMod (p i) :=
  (Pi.evalRingHom _ i).comp R.iso.toRingHom

theorem ext_red (x y) (h : ∀ i, R.red i x = R.red i y) : x = y :=
  R.iso.injective (funext h)

theorem red_symm (i : I) (x) : R.red i (R.iso.symm x) = x i :=
  congrFun (R.iso.apply_symm_apply x) i

theorem lift_unit (u : (i : I) → (ZMod (p i))ˣ) :
    ∃ v : (ZMod B.n)ˣ, ∀ i, R.red i v = u i := by
  let w : ((i : I) → ZMod (p i))ˣ :=
    ⟨fun i => u i, fun i => (u i).inv, funext fun i => (u i).mul_inv, funext fun i => (u i).inv_mul⟩
  exact ⟨Units.mapEquiv R.iso.symm.toMulEquiv w, fun i => R.red_symm i w⟩

theorem exists_crt [Fintype I] (hp : Function.Injective p)
    (hn : B.n = ∏ i, (p i : ℕ)) : Nonempty (B.CRT p) := by
  refine ⟨⟨(ZMod.ringEquivCongr hn).trans (ZMod.prodEquivPi _ ?_)⟩⟩
  intro i j hij
  exact (Nat.coprime_primes (p i).2 (p j).2).mpr fun h => hij (hp (Subtype.ext h))

/-! ### Chinese remaindering the tests -/

def split : B.Label ≃ ((i : I) → B.Tag (p i)) where
  toFun z i := (R.red i ∘ z.1, R.red i ∘ z.2)
  invFun t := (fun a => R.iso.symm (fun i => (t i).1 a), fun a => R.iso.symm (fun i => (t i).2 a))
  left_inv _ := Prod.ext (funext fun _ => R.iso.symm_apply_apply _)
    (funext fun _ => R.iso.symm_apply_apply _)
  right_inv _ := funext fun _ => Prod.ext (funext fun _ => R.red_symm ..)
    (funext fun _ => R.red_symm ..)

def decomp : B.Sig ≃ (B.Cell → (i : I) → B.Tag (p i)) :=
  Equiv.piCongrRight fun _ => R.split

variable {Γ : Type} [One Γ] (P : (i : I) → B.Packet (p i) Γ)

def pad (σ : Γ) : B.Pad :=
  fun j t a => R.iso.symm (fun i => (P i).foam σ j (R.red i ∘ t) a)

theorem red_pad (σ i j t) :
    R.red i ∘ R.pad P σ j t = (P i).foam σ j (R.red i ∘ t) :=
  funext fun _ => R.red_symm ..

theorem red_reads (σ i j k z c a) :
    R.red i (B.reads (R.pad P σ) j k z c a) =
      (P i).tests σ k (R.decomp z c i) j a := by
  rw [reads, probe, Pi.add_apply, map_add, RingHom.map_vecMul]
  simp only [Matrix.map_map, Function.comp_def, map_intCast]
  exact congrArg₂ _ rfl (R.red_symm ..)

theorem reference : B.Reference (R.pad P 1) := by
  apply Shiftable.reference
  intro k y
  choose e he using fun c i =>
    (P i).tests_shiftable k (fun j a => R.red i (y j c a))
  let f := Equiv.piCongrRight fun c => Equiv.piCongrRight (e c)
  let g := R.decomp.trans (f.trans R.decomp.symm)
  refine ⟨g, fun z => ?_⟩
  funext j c a
  apply R.ext_red
  intro i
  have hg : R.decomp (g z) = f (R.decomp z) := R.decomp.apply_symm_apply _
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, map_add, red_reads, red_reads, hg]
  exact congrFun (congrFun (he c i _) j) a

/-! ### Packing the follower digits -/

open Braid Packet

include R in
theorem pack_digs (hc : Even (Nat.card B.Cell)) (e : ℕ) :
    ∃ (j : ℕ) (_ : (B.Cell → (i : I) → Rack (p i) e) ≃+ Digs B.n j),
      logCard (Digs B.n j) = Nat.card B.Cell * (e * Real.log B.n) := by
  obtain ⟨m,hm⟩ := hc
  let j := m * e
  let vals := (i : I) → ZMod (p i)
  let swap : ((i : I) → Rack (p i) e) ≃+ (Fin e → vals) :=
    { Equiv.piComm _ with map_add' := fun _ _ => rfl }
  let uncurry : (B.Cell → Fin e → vals) ≃+ (B.Cell × Fin e → vals) :=
    { (Equiv.curry ..).symm with map_add' := fun _ _ => rfl }
  let reindex : (B.Cell × Fin e) ≃ (Fin j × Bool) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, hm, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
      dsimp [j]; ring)
  let pair : (Fin j × Bool → ZMod B.n) ≃+ Digs B.n j :=
    { (Equiv.curry ..).trans (.piCongrRight fun _ => Equiv.boolArrowEquivProd _) with
      map_add' := fun _ _ => rfl }
  refine ⟨j, (.trans (.piCongrRight fun _ => swap) (.trans uncurry
    (.trans (.arrowCongr reindex R.iso.symm.toAddEquiv) pair))), ?_⟩
  rw [logCard_digs, hm]
  dsimp [j]; push_cast; ring

end CRT

variable [Fintype I]

/-- Joint numeric checks, including room for controller padding and the
saving assuming a `1/(2C)` fraction of wins. -/
public structure Budget (B : Board) (p : I → Nat.Primes) (C f : ℕ) : Prop where
  valid : B.Valid
  even_cells : Even (Nat.card B.Cell)
  prime_low (i) : max 2 B.L < (p i : ℕ)
  width : f + Nat.card B.M ≤ Nat.card B.W
  padding :
    (Nat.card B.Cell : ℝ) * (∑ i, Nat.card B.M * ((2 : ℝ) / (p i : ℕ))) ≤
      (B.s : ℝ) ^ (-30 : ℤ)
  follower :
    (Nat.card B.Cell : ℝ) * ((Nat.card B.M + (f : ℝ)) * Real.log B.n) ≤
      B.payloadA + B.N / (B.s : ℝ)^30
  saving :
    B.N / (B.s : ℝ)^2 ≤ Nat.card B.Cell *
      ((Nat.card I * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) * Real.log 2)
  cover : (B.s : ℝ)⁻¹ ≤ (C : ℝ)⁻¹ / 2

namespace CRT

open Braid Packet

variable {B : Board} {p : I → Nat.Primes} (R : B.CRT p)
variable {Γ : Type} [One Γ] (P : (i : I) → B.Packet (p i) Γ)

theorem logCard_cell (B : Board) (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    logCard (B.Cell → (i : I) → X i) = Nat.card B.Cell * ∑ i, logCard (X i) := by
  rw [logCard_fun, logCard_pi]

theorem masked {C f : ℕ} (h : B.Budget p C f)
    (hf : ∀ i, (P i).F.card = f) (σ : Γ)
    (hw : (Nat.card I * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) ≤
      ∑ i, ∑ x, (P i).win σ x) :
    B.Masked (R.pad P σ) := by
  classical
  obtain ⟨j,u,hu⟩ := R.pack_digs h.even_cells (Nat.card B.M)
  obtain ⟨l,v,hv⟩ := R.pack_digs h.even_cells f
  let L i := Classical.choice ((P i).codec (h.prime_low i) rfl (hf i) h.width σ)
  let M : Mask B.n B.Sig B.Slot := {
    C := B.Cell → (i : I) → (L i).C
    D := B.Cell → (i : I) → (L i).D
    e := j
    f := l
    c z a i := (L i).c (R.decomp z a i)
    d z a i := (L i).d (R.decomp z a i)
    E z := u (fun a i => (L i).E (R.decomp z a i))
    F z := v (fun a i => (L i).F (R.decomp z a i))
    μ k s := u (fun a i => (L i).μ k (s a i))
    ν k s t := v (fun a i => (L i).ν k (s a i) (t a i))
    inj := by
      intro z z' hz
      simp only [Prod.mk.injEq] at hz
      obtain ⟨hc,hd,he,hf'⟩ := hz
      apply R.decomp.injective
      funext a i
      exact (L i).inj (congrFun (congrFun hc a) i) (congrFun (congrFun hd a) i)
        (congrFun (congrFun (u.injective he) a) i)
        (congrFun (congrFun (v.injective hf') a) i)
  }
  refine ⟨M, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- padding
    dsimp only [M]
    rw [← logCard_congr u.toEquiv, ← logCard_congr v.toEquiv, logCard_congr R.decomp]
    simp only [logCard_cell, ← mul_add, ← Finset.sum_add_distrib]
    refine le_trans ?_ (add_le_add le_rfl h.padding)
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (L i).cost) (Nat.cast_nonneg _)
  · -- follower
    dsimp only [M]
    rw [hu, hv, ← mul_add, ← add_mul]
    exact h.follower
  · -- saving
    dsimp only [M]
    rw [logCard_cell]
    simp only [Codec.hidden, ← Finset.sum_mul]
    refine h.saving.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact mul_le_mul_of_nonneg_right hw (Real.log_nonneg (by norm_num))
  · -- front
    intro k z z' hz
    funext a b
    apply R.ext_red
    intro i
    rw [red_reads, red_reads]
    simp only [Mask.front, M, Prod.mk.injEq, ← map_add] at hz
    exact congrFun ((L i).front k _ _
      (congrFun (congrFun (u.injective hz.1) a) i)
      (congrFun (congrFun (v.injective hz.2) a) i)) b
  · -- back
    intro m k z z' hz
    funext a b
    apply R.ext_red
    intro i
    rw [red_reads, red_reads]
    simp only [Mask.back, M, Prod.mk.injEq] at hz
    exact congrFun ((L i).back m k _ _
      (congrFun (congrFun hz.1 a) i)
      (congrFun (congrFun (u.injective hz.2) a) i)) b

end CRT
end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe

namespace OAI.NumberTheory.Transcendence.Exponential.Probe

open Filter Arith

/-! ### Elementary averaging over clopens -/

section

open MeasureTheory
open scoped Often

variable {I : Type} [Fintype I] [Nonempty I]

/-- Simultaneous success some positive fraction of the time. -/
theorem simultaneous {δ : ℝ} (hδ : 0 < δ)
    (s : I → Set GQ) (hs : ∀ i, IsClopen (s i)) (hm : ∀ i, δ ≤ haarGQ.real (s i)) :
    Often (δ / 2) fun g =>
      (Nat.card I : ℝ) * (δ / 2) ≤ ∑ i, (s i).indicator (1 : GQ → ℝ) g := by
  let m : ℝ := Nat.card I
  have hp : 0 < m := Nat.cast_pos.mpr Nat.card_pos
  let F (g : GQ) : ℝ := ∑ i, (s i).indicator 1 g
  let a := m * (δ / 2)
  let U := {g | a ≤ F g}
  have hU : IsClopen U := by
    let N (g : GQ) : ℕ := ∑ i, (s i).indicator 1 g
    have hN : Continuous N :=
      continuous_finsetSum _ fun i _ => (hs i).continuous_indicator continuous_const
    have hNF g : (N g : ℝ) = F g := by simp [N, F, Set.indicator]
    have hEq : U = N ⁻¹' {n | a ≤ (n : ℝ)} := by ext; simp [U, hNF]
    rw [hEq]
    exact (isClopen_discrete _).preimage hN
  refine ⟨U, hU, ?_, fun _ => id⟩
  have hsum : m*δ ≤ a + m*haarGQ.real U := by
    have hi i : Integrable ((s i).indicator (1 : GQ → ℝ)) haarGQ :=
      (integrable_const _).indicator (hs i).isOpen.measurableSet
    have ht : Integrable (fun g => m * U.indicator 1 g) haarGQ :=
      ((integrable_const _).indicator hU.isOpen.measurableSet).const_mul _
    calc
      _ = ∑ _i : I, δ := by simp [m, Nat.card_eq_fintype_card]
      _ ≤ ∫ g, F g ∂haarGQ := by
        unfold F
        rw [integral_finsetSum _ fun i _ => hi i]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_indicator_one (hs i).isOpen.measurableSet]
        exact hm i
      _ ≤ ∫ g, a + m * U.indicator 1 g ∂haarGQ := by
        refine integral_mono (integrable_finsetSum _ fun i _ => hi i)
          ((integrable_const a).add ht) ?_
        intro g
        change F g ≤ a + _
        by_cases h : g ∈ U
        · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
          apply le_trans _ (le_add_of_nonneg_left (show 0 ≤ a by unfold a; positivity))
          have : m = ∑ _i : I, (1 : ℝ) := by simp [m, Nat.card_eq_fintype_card]
          rw [this]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : g ∈ s i <;> simp [h]
        · rw [Set.indicator_of_notMem h, mul_zero, add_zero]
          exact le_of_not_ge h
      _ = _ := by
        rw [integral_add (integrable_const a) ht, integral_const, integral_const_mul,
          integral_indicator_one hU.isOpen.measurableSet]
        simp
  apply le_of_mul_le_mul_left _ hp
  unfold a at hsum
  linarith only [hsum]

end

namespace Board

open PolyAction
open scoped Matrix

variable {B : Board}

/-! ### Covariance: local pads -/

theorem foam_covariant {Γ : Type} [One Γ] {q : ℕ} [NeZero q] {P : B.Packet q Γ}
    {S : Lift.Seed B} {g : GK S.F} {τ : (ZMod q)ˣ} {σ : Γ}
    (h : ∀ x,
      S.Rel g τ none (P.d 1 x) (P.d σ x) ∧
      S.Rel g τ none (P.b 1 x) (P.b σ x)) (j t) :
    S.Rel g τ j (P.foam 1 j t) (P.foam σ j t) := by
  intro a
  cases j with
  | some j => simp [Packet.foam]
  | none =>
    simp only [Packet.foam, Matrix.sum_vecMul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Packet.tooth, Matrix.add_vecMul, Matrix.smul_vecMul,
      (h x).1 a, (h x).2 a, smul_add]
    rw [smul_comm (t x), smul_comm (t x ^ 2)]

namespace CRT

variable {I : Type} {p : I → Nat.Primes} (R : B.CRT p) (S : Lift.Seed B)

theorem red_int {A D : Type} (M : Matrix A D ℤ) (i : I) :
    (M.map (Int.castRingHom (ZMod B.n))).map (R.red i) =
      M.map (Int.castRingHom (ZMod (p i))) := by
  ext a d
  exact map_intCast (R.red i) _

include R in
theorem activates (h : ∀ i, ∃ κ : (ZMod (p i))ˣ, S.Activates κ) :
    ∃ κ : (ZMod B.n)ˣ, S.Activates κ := by
  choose u hu using h
  obtain ⟨κ,hκ⟩ := R.lift_unit u
  refine ⟨κ, ?_⟩
  intro j a
  funext b
  apply R.ext_red
  intro i
  rw [RingHom.map_mulVec, red_int]
  simp only [Function.comp_def, map_evalVec, map_intCast]
  rw [hu i j a]
  by_cases he : b = a
  · rw [he, Pi.single_eq_same, Pi.single_eq_same, hκ]
  · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he, map_zero]

theorem red_gal (g : GK S.F) (i) :
    (S.V.galMod B.n g)⁻¹.val.map (R.red i) = (S.V.galMod (p i) g)⁻¹.val := by
  ext a b
  exact DFunLike.congr_fun (ZHat.eq_mod _ ((R.red i).comp (ZHat.mod B.n)))
    ((S.V.gal g)⁻¹.val a b)

theorem pad_covariant {Γ : Type} [One Γ]
    {P : (i : I) → B.Packet (p i) Γ} {σ : Γ} {g : GK S.F}
    (h : ∀ i, ∃ τ : (ZMod (p i))ˣ, ∀ x,
      S.Rel g τ none ((P i).d 1 x) ((P i).d σ x) ∧
      S.Rel g τ none ((P i).b 1 x) ((P i).b σ x)) :
    ∃ τ : (ZMod B.n)ˣ, ∀ j t, S.Rel g τ j (R.pad P 1 j t) (R.pad P σ j t) := by
  choose u hu using h
  obtain ⟨τ,hτ⟩ := R.lift_unit u
  refine ⟨τ, ?_⟩
  intro j t a
  funext m
  apply R.ext_red
  intro i
  have inner (y) :
      R.red i ∘ (R.pad P y j t ᵥ* (S.M j a).map (Int.castRingHom (ZMod B.n))) =
        (P i).foam y j (R.red i ∘ t) ᵥ*
          (S.M j a).map (Int.castRingHom (ZMod (p i))) := by
    funext a'
    rw [Function.comp_apply, RingHom.map_vecMul, red_pad, red_int]
  rw [RingHom.map_vecMul, inner, map_affMat_linear, red_gal, Pi.smul_apply, smul_eq_mul,
    map_mul, hτ, ← Function.comp_apply (f := R.red i), inner]
  exact congrFun (foam_covariant (hu i) j _ a) m

/-! ### Lift data from budget and packets -/

variable [Fintype I] {C f : ℕ} {Γ : Subgroup GQ}

theorem wins (h : B.Budget p C f) (P : (i : I) → B.Packet (p i) Γ)
    (hp : ∀ i x, Often (C : ℝ)⁻¹ fun g => ∃ hg : g ∈ Γ, (P i).Good ⟨g,hg⟩ x) :
    Often (B.s : ℝ)⁻¹ fun g => ∃ hg : g ∈ Γ,
      (Nat.card I * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) ≤
        ∑ i, ∑ x, (P i).win ⟨g,hg⟩ x := by
  have hspos : 0 < (B.s : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hδ : 0 < (C : ℝ)⁻¹ :=
    by linarith only [h.cover, inv_pos.mpr hspos]
  have : Nonempty (I × B.M) := by
    rw [← Finite.card_pos_iff]
    by_contra! e
    have ez : (Nat.card I : ℝ) * Nat.card B.M = 0 := by
      rw [← Nat.cast_mul, ← Nat.card_prod, Nat.eq_zero_of_le_zero e, Nat.cast_zero]
    have hs := h.saving
    rw [ez, zero_mul, zero_mul, mul_zero] at hs
    exact (div_pos h.valid.N_pos (by positivity)).not_ge hs
  choose s hs hm hgood using fun w : I × B.M => hp w.1 w.2
  refine (simultaneous hδ s hs hm).mono h.cover fun g hg => ?_
  have hΓ : g ∈ Γ := by
    by_contra hbad
    have hzero w : g ∉ s w := by
      intro hx
      obtain ⟨hΓ,-⟩ := hgood w g hx
      exact hbad hΓ
    rw [Finset.sum_eq_zero fun w _ => Set.indicator_of_notMem (hzero w) _] at hg
    exact (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (half_pos hδ)).not_ge hg
  refine ⟨hΓ, ?_⟩
  rw [Nat.card_prod, Nat.cast_mul, Fintype.sum_prod_type] at hg
  refine hg.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_)
  by_cases e : g ∈ s (i,x)
  · obtain ⟨hΓ',hok⟩ := hgood _ _ e
    rw [Set.indicator_of_mem e, Pi.one_apply, Packet.win, ite_eq_left hok]
  · rw [Set.indicator_of_notMem e, Packet.win]
    split <;> norm_num

include R in
theorem lift (h : B.Budget p C f) (hF : Γ ≤ GK S.F) (hK : Γ ≤ GK S.K)
    (ha : ∀ i, Admits S Γ hF (p i) C f) :
    (∃ κ : (ZMod B.n)ˣ, S.Activates κ) ∧ ∃ pad, B.Reference pad ∧ S.Saves pad := by
  choose P hf hp hrel using fun i => (ha i).2
  refine ⟨R.activates S (fun i => (ha i).1), R.pad P 1, R.reference P, ?_⟩
  refine (wins h P hp).mono le_rfl ?_
  rintro g ⟨hg,hw⟩
  obtain ⟨τ,hτ⟩ := R.pad_covariant S (fun i => hrel i ⟨g,hg⟩)
  exact ⟨hK hg, hF hg, _, τ, R.masked P h hf ⟨g,hg⟩ hw, hτ⟩

end CRT
end Board

/-! ### The numeric setup -/

/-- Updating a board with modulus, rails and cells. -/
public structure Kit where
  n : ℕ
  m : ℕ
  U : ℕ
  r : ℕ
  c : ℕ
  [nz_n : NeZero n]
  [nz_m : NeZero m]
  [nz_U : NeZero U]
  [nz_r : NeZero r]
  [nz_c : NeZero c]

attribute [instance] Kit.nz_n Kit.nz_m Kit.nz_U Kit.nz_r Kit.nz_c

@[expose] public def Board.expand (B : Board) (K : Kit) : Board :=
  { B with
    n := K.n
    m := K.m
    U := K.U
    r := K.r
    c := K.c
    nz_n := inferInstance
    nz_m := inferInstance
    nz_U := inferInstance
    nz_r := inferInstance
    nz_c := inferInstance }

/-- Bookkeeping before the split primes are chosen. -/
@[expose] public def Supply : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (C : ℕ),
    ∃ᶠ s : ℕ in atTop,
      ∀ (B : Board), B.s = s → ∀ e d d', B.Model C e d d' →
        ∃ (I : Type) (_ : Fintype I) (p : I → Nat.Primes) (K : Kit),
          Function.Injective p ∧
          (∀ i, Real.log (p i : ℕ) ∈ Set.Icc (s : ℝ) (2 * s) ∧
            Nonempty (E →+* ℚ_[p i])) ∧
          K.n = ∏ i, (p i : ℕ) ∧
          (B.expand K).Budget p C (e*d')

/-- Technical obstruction to packets (probe/circuit interface). -/
public theorem NoPacket.assemblyStep (setup : Supply) (lift : Lift.NoLift) : NoPacket := by
  intro E _ C
  refine ((setup E C).and_eventually lift).mono ?_
  rintro s ⟨hs,hl⟩ B hs' e d d' hm S Γ hF hK ha
  obtain ⟨I,_,p,K,hp,hpr,hn,h⟩ := hs B hs' e d d' hm
  obtain ⟨R⟩ := Board.CRT.exists_crt (B := B.expand K) hp hn
  let S' : Lift.Seed (B.expand K) := { S with }
  have ha' (i : I) : Admits S' Γ hF (p i) C (e*d') := by
    obtain ⟨act,P,hP⟩ := ha _ (hpr i).1 (hpr i).2.some
    exact ⟨act, { P with }, hP⟩
  obtain ⟨⟨κ,hκ⟩,pad,hpad,hsave⟩ := R.lift S' h hF hK ha'
  exact hl (B.expand K) hs' h.valid S' κ hκ pad hpad hsave

end OAI.NumberTheory.Transcendence.Exponential.Probe
