module

public import OAI.NumberTheory.Transcendence.Exponential.Probe.Packet
public import OAI.NumberTheory.Transcendence.Shared.LogCard
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

/-!
# Nonlinear pads

This is the heart of the finite probe construction. At every Galois place we use
a quadratic pad coordinate per marker. At the reference place the teeth are
linear modulo the F-image, and only the quadratic part is absorbed by F. Away,
on success, entire teeth can coincide modulo that image: the quadratic has
a reflection symmetry. Although we save just one bit here, we profit by being
able to use success criteria of positive density rather than divisor density.

Everything here is local to a prime and a cell.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe

open Function

/-! ### Shift-surjectivity -/

@[expose] public def Shiftable {X Y : Type*} [Add Y] (f : X → Y) : Prop :=
  ∀ y, ∃ e : Equiv.Perm X, ∀ x, f (e x) = f x + y

namespace Board

section
variable (B : Board)

/-- Single-cell label at one modulus. -/
public abbrev Tag (q : ℕ) := (B.W → ZMod q) × (B.M → ZMod q)

def pL (q : ℕ) (k : B.Slot) (i : B.Island) :
    (B.W → ZMod q) →ₗ[ZMod q] (B.I i → ZMod q) :=
  Matrix.vecMulLinear ((B.T i k).map (fun a => (a : ZMod q)))
end

namespace Packet

variable {B : Board} {q : ℕ} {Γ : Type} [One Γ] (P : B.Packet q Γ)

@[expose] public def tooth (σ : Γ) (x : B.M) (r : ZMod q) : B.I none → ZMod q :=
  r • P.d σ x + r ^ 2 • P.b σ x

/-- Pad only on A. -/
@[expose] public def foam (σ : Γ) (i : B.Island) (t : B.M → ZMod q) : B.I i → ZMod q :=
  Option.rec (motive := fun j => B.I j → ZMod q)
    (∑ x, P.tooth σ x (t x)) (fun _ => 0) i

@[expose] public def tests (σ : Γ) (k : B.Slot) (z : B.Tag q) (i : B.Island) :
    B.I i → ZMod q :=
  B.push i k z.1 + P.foam σ i z.2

def fRows : Submodule (ZMod q) (B.W → ZMod q) :=
  Submodule.pi {w | w ∉ P.F} (fun _ => ⊥)

def imageF (k : B.Slot) := P.fRows.map (B.pL q k none)

theorem inF {k} {r : B.I none → ZMod q} (h : B.InF P.F k r) : r ∈ P.imageF k :=
  h

def lin : (B.M → ZMod q) →ₗ[ZMod q] (B.I none → ZMod q) where
  toFun t := ∑ x, t x • P.d 1 x
  map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a b := by simp only [RingHom.id_apply, Pi.smul_apply, smul_assoc, Finset.smul_sum]

theorem foam_mod (k) (t : B.M → ZMod q) :
    P.foam 1 none t - P.lin t ∈ P.imageF k := by
  change (∑ x, (t x • P.d 1 x + _)) - ∑ x, t x • P.d 1 x ∈ _
  rw [Finset.sum_add_distrib, add_sub_cancel_left]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (P.inF (P.absorbed_A k x))

public theorem tests_shiftable (k : B.Slot) : Shiftable (P.tests 1 k) := by
  intro y
  obtain ⟨w, hw⟩ := P.surj_B k (fun i => y (some i))
  let r := y none - B.pL q k none w
  obtain ⟨t, ht⟩ := P.fill_A k r
  have ht' : r - P.lin t ∈ P.imageF k := P.inF ht
  have corr (s) : r + P.foam 1 none s - P.foam 1 none (s+t) ∈ P.imageF k := by
    convert (P.imageF k).sub_mem ((P.imageF k).add_mem ht' (P.foam_mod k s))
      (P.foam_mod k (s+t)) using 1
    rw [map_add]
    abel
  choose v hv hc using corr
  refine ⟨{
    toFun z := (z.1 + (w + v z.2), z.2+t)
    invFun z := (z.1 - (w + v (z.2-t)), z.2-t)
    left_inv _ := by simp
    right_inv _ := by simp
  }, ?_⟩
  rintro ⟨a,s⟩
  funext i
  change B.pL q k i (a + (w + v s)) + P.foam 1 i (s+t) =
    B.pL q k i a + P.foam 1 i s + y i
  rw [map_add, map_add]
  cases i with
  | none =>
    rw [hc]
    unfold r
    abel
  | some i =>
    have hc₁ : B.pL q k (some i) w = _ := hw i
    have hc₂ : B.pL q k (some i) (v s) = 0 := P.zero_B k _ (hv s) i
    rw [hc₁, hc₂]
    simp only [foam, add_zero]

/-! ### Choosing complementary follower digits -/

section linear
open Submodule
open Module (finrank)

variable {K V A I : Type*} [Field K] [Finite K] [Fintype I]
  [AddCommGroup V] [Module K V] [Finite V]
  [AddCommGroup A] [Module K A] [Finite A]

theorem avoid (p : I → Submodule K V) (hp : ∀ i, p i ≠ ⊤) (hK : Nat.card I < Nat.card K) :
    ∃ v : V, ∀ i, v ∉ p i := by
  by_contra! h
  have low : Nat.card V ≤ Nat.card ((i : I) × p i) := by
    apply Nat.card_le_card_of_surjective (fun x => x.2.1)
    intro v
    obtain ⟨i, hi⟩ := h v
    exact ⟨⟨i, v, hi⟩, rfl⟩
  rw [Nat.card_sigma] at low
  exact lt_irrefl _ (calc
    Nat.card V * Nat.card K ≤ ∑ i, Nat.card (p i) * Nat.card K := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ low
    _ ≤ ∑ _ : I, Nat.card V := Finset.sum_le_sum fun i _ => by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := p i),
        Module.natCard_eq_pow_finrank (K := K) (V := V), ← pow_succ]
      exact Nat.pow_le_pow_right Nat.card_pos (finrank_lt (hp i))
    _ = Nat.card V * Nat.card I := by simp [Nat.card_eq_fintype_card, mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left hK Nat.card_pos)

/-- Greedy growth. Enlarge the common F subspace to one whose images on A
are full at every slot. -/
theorem grow [Nonempty I]
    (g : I → V →ₗ[K] A) (hg : ∀ i, Surjective (g i)) (hK : Nat.card I < Nat.card K)
    (F : Submodule K V) (m : ℕ) (hV : finrank K F + m ≤ finrank K V)
    (hA : ∀ i, finrank K A ≤ finrank K (F.map (g i)) + m) :
    ∃ D ≥ F, finrank K D = finrank K F + m ∧ ∀ i, D.map (g i) = ⊤ := by
  classical
  induction m generalizing F with
  | zero =>
    exact ⟨F, le_rfl, rfl, fun i =>
      eq_top_of_finrank_eq ((finrank_le _).antisymm (hA i))⟩
  | succ m ih =>
    have hF : F ≠ ⊤ := by intro e; rw [e, finrank_top] at hV; omega
    let p i := if F.map (g i) = ⊤ then F else (F.map (g i)).comap (g i)
    have hp i : p i ≠ ⊤ := by
      unfold p; split
      · exact hF
      · rename_i e
        intro h
        apply e
        have t := map_comap_eq_of_surjective (hg i) (F.map (g i))
        rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr (hg i)] at t
        exact t.symm
    obtain ⟨v, hv⟩ := avoid p hp hK
    have hvF : v ∉ F := by
      obtain ⟨i⟩ := ‹Nonempty I›
      have hFi : F ≤ p i := by
        unfold p; split
        · exact le_rfl
        · exact map_le_iff_le_comap.mp le_rfl
      exact fun h => hv i (hFi h)
    have hdim : finrank K ↥(F ⊔ K ∙ v) + m = finrank K F + (m+1) := by
      rw [finrank_sup_span_singleton hvF]; omega
    have hu i : finrank K A ≤ finrank K ((F ⊔ K ∙ v).map (g i)) + m := by
      rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
      by_cases e : F.map (g i) = ⊤
      · rw [e, top_sup_eq, finrank_top]
        exact Nat.le_add_right _ _
      · have h := hv i
        rw [show p i = _ from ite_eq_right e] at h
        have h' : g i v ∉ F.map (g i) := h
        rw [finrank_sup_span_singleton h']
        specialize hA i
        omega
    obtain ⟨D, hD, hd, h⟩ := ih _ (hdim.trans_le hV) hu
    exact ⟨D, le_trans le_sup_left hD, hd.trans hdim, h⟩

omit [Finite K] in
theorem splitFlag (F D : Submodule K V) (h : F ≤ D)
    (e f : ℕ) (hf : finrank K F = f) (hd : finrank K D = finrank K F + e) :
    ∃ (R : Submodule K V) (l : (R × (Fin e → K) × (Fin f → K)) ≃ₗ[K] V),
      (∀ v ∈ D, ∃ a b, l (0,a,b) = v) ∧
      (∀ v, v ∈ F ↔ ∃ b, l (0,0,b) = v) := by
  let F' := F.comap D.subtype
  have hf' : finrank K F' = f := (comapSubtypeEquivOfLe h).finrank_eq.trans hf
  obtain ⟨E, hE⟩ := Submodule.exists_isCompl F'
  have he : finrank K E = e := by
    have := finrank_add_eq_of_isCompl hE
    omega
  obtain ⟨R, hR⟩ := Submodule.exists_isCompl D
  let r : (Fin e → K) ≃ₗ[K] E := .ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin, he])
  let s : (Fin f → K) ≃ₗ[K] F' := .ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin, hf'])
  let t := (r.prodCongr s).trans (prodEquivOfIsCompl E F' hE.symm)
  let l := ((LinearEquiv.refl K R).prodCongr t).trans (prodEquivOfIsCompl R D hR.symm)
  have lt a b : l (0,a,b) = (t (a,b) : V) := zero_add _
  have ts b : t (0,b) = (s b : D) := by
    change (r 0 : D) + (s b : D) = _
    rw [map_zero, coe_zero, zero_add]
  refine ⟨R, l, ?_, ?_⟩
  · intro v hv
    obtain ⟨⟨a,b⟩, heq⟩ := t.surjective ⟨v,hv⟩
    exact ⟨a, b, by rw [lt, heq]⟩
  · intro v; constructor
    · intro hv
      obtain ⟨b, heq⟩ := s.surjective ⟨⟨v,h hv⟩, hv⟩
      exact ⟨b, by rw [lt, ts, heq]⟩
    · rintro ⟨b,rfl⟩
      rw [lt, ts]
      exact (s b).2

end linear

theorem rank_fRows [Fact q.Prime] : Module.finrank (ZMod q) P.fRows = P.F.card := by
  let e : P.fRows ≃ₗ[ZMod q] (P.F → ZMod q) := {
    toFun v x := v.1 x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    invFun a := ⟨fun w => if h : w ∈ P.F then a ⟨w,h⟩ else 0, by
      intro w hw
      exact dite_eq_right hw⟩
    left_inv v := by
      ext w
      by_cases h : w ∈ P.F
      · exact dite_eq_left h
      · exact (dite_eq_right h).trans (Eq.symm (v.2 w h))
    right_inv a := funext fun w => dite_eq_left w.2
  }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

public abbrev Rack (q n : ℕ) := Fin n → ZMod q

open Module (finrank) in
theorem grow_F [Fact q.Prime] {e f : ℕ} (hq : B.L < q)
    (he : Nat.card B.M = e) (hf : P.F.card = f)
    (hV : f + e ≤ Nat.card B.W) :
    ∃ (R : Submodule (ZMod q) (B.W → ZMod q))
      (l : (R × Rack q e × Rack q f) ≃ₗ[ZMod q] (B.W → ZMod q)),
      (∀ k y, ∃ a b, B.pL q k none (l (0,a,b)) = y) ∧
      (∀ v, v ∈ P.fRows ↔ ∃ b, l (0,0,b) = v) := by
  have hq' : Nat.card B.Slot < Nat.card (ZMod q) := by rwa [Nat.card_fin, Nat.card_zmod]
  have hf' := P.rank_fRows.trans hf
  have hV' : finrank (ZMod q) P.fRows + e ≤ finrank (ZMod q) (B.W → ZMod q) := by
    rwa [hf', Module.finrank_pi, ← Nat.card_eq_fintype_card]
  have hA k : finrank (ZMod q) (B.I none → ZMod q) ≤
      finrank (ZMod q) (P.imageF k) + e := by
    have h : P.imageF k ⊔ P.lin.range = ⊤ := by
      apply top_unique
      intro y _
      obtain ⟨t,ht⟩ := P.fill_A k y
      exact Submodule.mem_sup.mpr
        ⟨y - P.lin t, P.inF ht, P.lin t, ⟨_,rfl⟩, sub_add_cancel ..⟩
    have hsum := (P.imageF k).finrank_sup_add_finrank_inf_eq P.lin.range
    rw [h, finrank_top] at hsum
    have hle := P.lin.finrank_range_le
    rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, he] at hle
    omega
  obtain ⟨D,hD,hd,hg⟩ := grow (fun k => B.pL q k none) P.surj_A hq' P.fRows e hV' hA
  obtain ⟨R,l,hl,hl'⟩ := splitFlag _ _ hD e f hf' hd
  refine ⟨R,l,fun k y => ?_,hl'⟩
  have : y ∈ D.map (B.pL q k none) := by rw [hg]; exact trivial
  obtain ⟨v,hv,rfl⟩ := this
  obtain ⟨a,b,rfl⟩ := hl v hv
  exact ⟨a,b,rfl⟩

/-! ### The reflection saving -/

open scoped Classical in
@[expose] public def win (σ : Γ) (x : B.M) : ℝ := if P.Good σ x then 1 else 0

structure SplitBit (σ : Γ) (x : B.M) where
  C : Type
  D : Type
  [finC : Fintype C]
  [finD : Fintype D]
  [neC : Nonempty C]
  [neD : Nonempty D]
  dec : C → D → ZMod q
  surj (y) : ∃ c d, dec c d = y
  diff (c d d' k) :
    P.tooth σ x (dec c d) - P.tooth σ x (dec c d') ∈ P.imageF k
  cost : logCard C + logCard D ≤ logCard (ZMod q) + 2 / q
  hidden : logCard D = P.win σ x * Real.log 2

attribute [local instance] SplitBit.finC SplitBit.neC SplitBit.finD SplitBit.neD

theorem tooth_transfer (σ : Γ) (x : B.M) (a r r' : ZMod q) (k : B.Slot)
    (ha : B.InF P.F k (P.d σ x + a • P.b σ x)) (hr : r = r' ∨ r+r' = a) :
    P.tooth σ x r - P.tooth σ x r' ∈ P.imageF k := by
  rcases hr with rfl | rfl
  · rw [sub_self]; exact Submodule.zero_mem _
  convert (P.imageF k).smul_mem (r - r') (P.inF ha) using 1
  rw [tooth, tooth, smul_add, smul_smul, mul_comm (r-r'), ← sq_sub_sq,
    sub_smul, sub_smul]
  abel

def branch (b : ZMod q) (i : Fin (q/2+1)) (d : Bool) : ZMod q :=
  if d then b + i.val else b - i.val

theorem branch_surj [NeZero q] (b y : ZMod q) : ∃ i d, branch b i d = y := by
  by_cases h : (y-b).val < q/2+1
  · exact ⟨⟨_,h⟩, true, by simp [branch]⟩
  have : NeZero (y-b) := ⟨by intro e; simp [e] at h⟩
  have h' : (-(y-b)).val < q/2+1 := by rw [ZMod.val_neg_of_ne_zero]; omega
  exact ⟨⟨_,h'⟩, false, by simp [branch]⟩

theorem branch_cost [NeZero q] :
    logCard (Fin (q/2+1)) + logCard Bool ≤ logCard (ZMod q) + 2 / q := by
  rw [← logCard_prod, logCard_zmod, logCard_eq_log_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  calc
    _ ≤ Real.log (q+2) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast (show (q/2+1)*2 ≤ q+2 by omega)
    _ ≤ _ := by
      rw [← sub_le_iff_le_add', ← Real.log_div (by positivity) hq.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [add_div, div_self hq.ne', add_sub_cancel_left]

theorem branch_flip (b : ZMod q) (i : Fin (q/2+1)) (d d' : Bool) :
    branch b i d = branch b i d' ∨ branch b i d + branch b i d' = b+b := by
  cases d <;> cases d'
  · exact Or.inl rfl
  · right; change b - _ + (b + _) = _; abel
  · right; change b + _ + (b - _) = _; abel
  · exact Or.inl rfl

theorem splitBit [Fact q.Prime] (hq : 2 < q) (σ : Γ) (x : B.M) :
    Nonempty (P.SplitBit σ x) := by
  by_cases h : P.Good σ x
  · obtain ⟨a, ha⟩ := id h
    have : NeZero (2 : ZMod q) := ⟨by
      have := ZMod.val_natCast_of_lt hq
      rw [Nat.cast_ofNat] at this
      intro e
      simp [e] at this⟩
    exact ⟨{
      C := Fin (q/2+1)
      D := Bool
      dec := branch (a/2)
      surj := branch_surj _
      diff c d d' k := P.tooth_transfer _ _ a _ _ k (ha k) (by
        exact (branch_flip (a/2) c d d').imp_right fun ht => ht.trans (add_halves a))
      cost := branch_cost
      hidden := by rw [win, ite_eq_left h, logCard_eq_log_fintype_card]; simp
    }⟩
  · exact ⟨{
      C := ZMod q
      D := Unit
      dec c _ := c
      surj y := ⟨y, (), rfl⟩
      diff _ _ _ _ := by rw [sub_self]; exact Submodule.zero_mem _
      cost := by rw [logCard_unit]; gcongr; positivity
      hidden := by rw [win, ite_eq_right h, zero_mul, logCard_unit]
    }⟩

/-! ### Single-prime codec -/

/-- Local mask for the test outcomes. See the global `Mask` format in Braid.
A follower at this level consists of a rack of digits; we'll pair up digits
after taking products over primes and cells. -/
public structure Codec (e f : ℕ) (σ : Γ) where
  C : Type
  D : Type
  [finC : Fintype C]
  [finD : Fintype D]
  [neC : Nonempty C]
  [neD : Nonempty D]
  c : B.Tag q → C
  d : B.Tag q → D
  E : B.Tag q → Rack q e
  F : B.Tag q → Rack q f
  μ : B.Slot → C → Rack q e
  ν : B.Slot → C → D → Rack q f
  inj {z z'} : c z = c z' → d z = d z' → E z = E z' → F z = F z' → z = z'
  front (k z z') :
    E z + μ k (c z) = E z' + μ k (c z') →
    F z + ν k (c z) (d z) = F z' + ν k (c z') (d z') →
    P.tests σ k z none = P.tests σ k z' none
  back (i k z z') :
    c z = c z' → E z = E z' →
    P.tests σ k z (some i) = P.tests σ k z' (some i)
  cost :
    logCard C + logCard D + logCard (Rack q e) + logCard (Rack q f) ≤
      logCard (B.Tag q) + Nat.card B.M * (2 / q)
  hidden : logCard D = (∑ x, P.win σ x) * Real.log 2

attribute [instance] Codec.finC Codec.neC Codec.finD Codec.neD

public theorem codec [Fact q.Prime] {e f : ℕ} (hq : max 2 B.L < q)
    (he : Nat.card B.M = e) (hf : P.F.card = f)
    (hV : f + e ≤ Nat.card B.W) (σ : Γ) :
    Nonempty (P.Codec e f σ) := by
  classical
  obtain ⟨R,l,hD,hF⟩ := P.grow_F (max_lt_iff.mp hq).2 he hf hV
  let L x := Classical.choice (P.splitBit (max_lt_iff.mp hq).1 σ x)
  let C' := (x : B.M) → (L x).C
  let C := R × C'
  let D := (x : B.M) → (L x).D

  -- Encoding labels.
  choose code bit section_eq using fun x => (L x).surj
  let c (z : B.Tag q) : C := ((l.symm z.1).1, fun x => code x (z.2 x))
  let d (z : B.Tag q) : D := fun x => bit x (z.2 x)
  let E (z : B.Tag q) := (l.symm z.1).2.1
  let F (z : B.Tag q) := (l.symm z.1).2.2
  let dec (s : C) (t : D) := fun x => (L x).dec (s.2 x) (t x)
  have tag₁ z : l ((c z).1, E z, F z) = z.1 := l.apply_symm_apply _
  have tag₂ z : dec (c z) (d z) = z.2 := funext fun x => section_eq x _

  -- Masking. Baseline term, then offsets invisible modulo imageF.
  let base : D := Classical.ofNonempty
  have mask k (s : C) : ∃ a, ∀ t, ∃ b,
      B.pL q k none (l (-s.1,a,b)) = P.foam σ none (dec s t) := by
    obtain ⟨a,b₀,h₀⟩ := hD k (P.foam σ none (dec s base)
      - B.pL q k none (l (-s.1,0,0)))
    refine ⟨a, fun t => ?_⟩
    have hi : P.foam σ none (dec s t) - P.foam σ none (dec s base) ∈ P.imageF k := by
      simp only [foam, ← Finset.sum_sub_distrib]
      exact Submodule.sum_mem _ fun x _ => (L x).diff _ _ _ k
    obtain ⟨v,hv,h₁⟩ := hi
    obtain ⟨b₁,rfl⟩ := (hF v).mp hv
    refine ⟨b₀ + b₁, ?_⟩
    have ht : (-s.1,a,b₀+b₁) = (-s.1,0,0) + (0,a,b₀) + (0,0,b₁) := by simp
    rw [ht, map_add, map_add, map_add, map_add, h₀, h₁]
    abel
  choose μ hμ using mask
  choose ν hν using hμ
  have front k z : P.tests σ k z none =
      B.pL q k none (l (0,E z + μ k (c z), F z + ν k (c z) (d z))) := by
    change B.pL q k none z.1 + P.foam σ none z.2 = _
    rw [← tag₁ z, ← tag₂ z, ← hν, ← map_add, ← map_add]
    simp

  refine ⟨{
    C := C
    D := D
    c := c
    d := d
    E := E
    F := F
    μ := μ
    ν := ν
    inj := by
      intro z z' hc hd hE hF'
      apply Prod.ext
      · rw [← tag₁ z, hc, hE, hF', tag₁]
      · rw [← tag₂ z, hc, hd, tag₂]
    front := fun k z z' ha hb => by rw [front, front, ha, hb]
    back := fun i k z z' hc hE => by
      have hf' : z.1 - z'.1 ∈ P.fRows := by
        rw [← tag₁ z, ← tag₁ z', hc, hE, ← map_sub, hF]
        exact ⟨F z - F z', by simp⟩
      have h : B.pL q k (some i) (z.1 - z'.1) = 0 := P.zero_B k _ hf' i
      change B.pL q k (some i) z.1 + 0 = B.pL q k (some i) z'.1 + 0
      rw [map_sub, sub_eq_zero] at h
      rw [h]
    cost := ?_
    hidden := by
      rw [logCard_pi, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => (L x).hidden
  }⟩
  have u : logCard C' + logCard D ≤ logCard (B.M → ZMod q) + Nat.card B.M * (2 / q) := by
    rw [logCard_pi, logCard_pi, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun x _ => (L x).cost).trans ?_
    simp [logCard_fun, Nat.card_eq_fintype_card]
  rw [logCard_prod, logCard_prod, ← logCard_congr l.toEquiv, logCard_prod, logCard_prod]
  linarith only [u]

end Packet
end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe
