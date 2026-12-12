module

public import OAI.NumberTheory.Transcendence.Geo.Proj.RelMat
import Mathlib.Algebra.Module.Submodule.Union
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreLocus

/-!
# Linear algebra of projective subspaces, and realization over a shrinking base

Includes adapted coordinates and finite arrangement combinatorics for cutting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open Module
open scoped Matrix
open AlgebraicGeometry.PSpace

/-- Planes in projective space (including the empty one). -/
abbrev Plane (K : Type) [Field K] (ι : Type) := Submodule K (ι → K)

variable {K ι κ τ : Type} [Field K] {V W : Plane K ι}

/-- Projective dimension (-1 for empty). -/
def pdim (V : Plane K ι) : ℤ := (finrank K V : ℤ) - 1

/-- A hyperplane (or whole space). -/
def Hyper (H : Plane K ι) : Prop :=
  ∃ f : Dual K (ι → K), LinearMap.ker f = H

lemma hyper_top : Hyper (⊤ : Plane K ι) := ⟨0, LinearMap.ker_zero⟩

/-- Coordinate hyperplane. -/
def van (K : Type) [Field K] (i : ι) : Plane K ι :=
  LinearMap.ker (LinearMap.proj i)

@[simp] lemma mem_van {i : ι} {x : ι → K} : x ∈ van K i ↔ x i = 0 := Iff.rfl

lemma hyper_van (i : ι) : Hyper (van K i) := ⟨_, rfl⟩

lemma neg_one_le_pdim (V : Plane K ι) : -1 ≤ pdim V := by
  unfold pdim
  omega

@[simp] lemma pdim_bot : pdim (⊥ : Plane K ι) = -1 := by simp [pdim]

section

variable [Finite ι]

lemma pdim_strictMono : StrictMono (pdim (K := K) (ι := ι)) := by
  intro V W lt
  have := Submodule.finrank_lt_finrank_of_lt lt
  unfold pdim
  omega

lemma eq_of_pdim (h : V ≤ W) (k : pdim W ≤ pdim V) : V = W :=
  h.eq_or_lt.resolve_right (fun lt => not_lt_of_ge k (pdim_strictMono lt))

lemma bot_of_pdim (h : pdim V < 0) : V = ⊥ := by
  refine (eq_of_pdim bot_le ?_).symm
  rw [pdim_bot]
  omega

lemma pdim_nonneg (h : V ≠ ⊥) : 0 ≤ pdim V :=
  not_lt.mp (mt bot_of_pdim h)

lemma Hyper.cut {H : Plane K ι} (hy : Hyper H) (h : ¬ V ≤ H) :
    pdim (V ⊓ H) = pdim V - 1 := by
  obtain ⟨f, rfl⟩ := hy
  have surj : (f.domRestrict V).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    apply LinearMap.surjective_of_ne_zero
    intro he
    refine h fun x hx => ?_
    change (f.domRestrict V) ⟨x, hx⟩ = 0
    rw [he]
    rfl
  have dim := (f.domRestrict V).finrank_range_add_finrank_ker
  rw [surj, finrank_top, finrank_self, ← V.finrank_map_subtype_eq,
    LinearMap.ker_domRestrict, Submodule.map_comap_subtype] at dim
  unfold pdim
  omega

lemma Hyper.switch {H D : Plane K ι} (hh : Hyper H) (hd : Hyper D)
    (h : ¬ V ≤ D) (k : ¬ V ⊓ D ≤ H) : ¬ V ⊓ H ≤ D := by
  intro lt
  have : ¬ V ≤ H := fun he => k (inf_le_left.trans he)
  have e : V ⊓ H = V ⊓ D :=
    eq_of_pdim (le_inf inf_le_left lt) (by rw [hh.cut this, hd.cut h])
  exact k (e ▸ inf_le_right)

end

lemma avoid [Infinite K] (s : Finset (Plane K ι)) (W : Plane K ι) :
    ∃ H, Hyper H ∧ W ≤ H ∧ ∀ V ∈ s, V ≤ H → V ≤ W := by
  let J := {V // V ∈ s ∧ ¬ V ≤ W}
  have : Finite J := Set.finite_coe_iff.mpr (s.finite_toSet.subset fun _ h => h.1)
  have (V : J) : ∃ x ∈ V.val, W.mkQ x ≠ 0 := by
    by_contra! bad
    exact V.property.2 fun x hx => Submodule.Quotient.mk_eq_zero W |>.mp (bad x hx)
  choose x hx hw using this
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) (fun j => W.mkQ (x j)) hw
  refine ⟨_, ⟨f.comp W.mkQ, rfl⟩, fun v hv => ?_, fun V hV h => ?_⟩
  · change f (W.mkQ v) = 0
    rw [show W.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero W).mpr hv, map_zero]
  by_contra k
  let j : J := ⟨V, hV, k⟩
  exact hf j (h (hx j))

section matrices

variable [Fintype ι]

def pre (A : Matrix κ ι K) (V : Plane K κ) : Plane K ι :=
  V.comap A.mulVecLin

def push (A : Matrix κ ι K) (V : Plane K ι) : Plane K κ :=
  V.map A.mulVecLin

def ran (A : Matrix κ ι K) : Plane K κ := A.mulVecLin.range

def vanish (A : Matrix κ ι K) : Plane K ι := A.mulVecLin.ker

lemma mem_pre (A : Matrix κ ι K) (V : Plane K κ) (x : ι → K) :
    x ∈ pre A V ↔ A *ᵥ x ∈ V := Iff.rfl

lemma push_le {A : Matrix κ ι K} {W : Plane K κ} :
    push A V ≤ W ↔ V ≤ pre A W := Submodule.map_le_iff_le_comap

lemma push_mono (A : Matrix κ ι K) : Monotone (push A) :=
  fun _ _ => Submodule.map_mono

lemma Hyper.pre {H : Plane K κ} (h : Hyper H) (A : Matrix κ ι K) :
    Hyper (pre A H) := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨f.comp A.mulVecLin, rfl⟩

lemma pdim_push (A : Matrix κ ι K) (V : Plane K ι) : pdim (push A V) ≤ pdim V :=
  sub_le_sub (Int.ofNat_le.mpr (Submodule.finrank_map_le _ _)) le_rfl

@[simp] lemma pre_one [DecidableEq ι] (V : Plane K ι) : pre 1 V = V := by
  ext; simp [mem_pre]

@[simp] lemma push_one [DecidableEq ι] (V : Plane K ι) : push 1 V = V := by
  simp [push]

lemma pull_inf (A : Matrix κ ι K) (V W : Plane K κ) :
    pre A (V ⊓ W) = pre A V ⊓ pre A W := rfl

lemma push_pre (A : Matrix κ ι K) (V : Plane K κ) :
    push A (pre A V) = ran A ⊓ V := Submodule.map_comap_eq ..

@[simp] lemma push_top (A : Matrix κ ι K) : push A ⊤ = ran A :=
  Submodule.map_top _

lemma ran_one [DecidableEq ι] : ran (1 : Matrix ι ι K) = ⊤ := by
  rw [← push_top, push_one]

lemma mem_vanish (A : Matrix κ ι K) (x : ι → K) :
    x ∈ vanish A ↔ A *ᵥ x = 0 := Iff.rfl

variable [Fintype κ]

lemma pre_mul (A : Matrix κ ι K) (B : Matrix τ κ K) (V : Plane K τ) :
    pre (B * A) V = pre A (pre B V) := by
  ext; simp [mem_pre]

lemma pre_vanish (A : Matrix κ ι K) (B : Matrix τ κ K) :
    pre A (vanish B) = vanish (B * A) := by
  ext; simp [mem_pre, mem_vanish]

lemma push_mul (A : Matrix κ ι K) (B : Matrix τ κ K) (V : Plane K ι) :
    push (B * A) V = push B (push A V) := by
  apply eq_of_forall_ge_iff
  simp only [push_le, pre_mul, implies_true]

lemma ran_mul (A : Matrix κ ι K) (B : Matrix τ κ K) :
    ran (B * A) = push B (ran A) := by rw [← push_top, push_mul, push_top]

lemma matInj_iff (A : Matrix κ ι K) : MatInj A ↔ Function.Injective A.mulVec := by
  classical
  constructor
  · rintro ⟨B, hB⟩ x y h
    apply_fun B.mulVec at h
    simpa [hB] using h
  · intro inj
    obtain ⟨f, hf⟩ := A.toLin'.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr inj)
    apply MatInj.of_left f.toMatrix'
    apply Matrix.toLin'.injective
    rwa [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']

lemma push_ne_bot {A : Matrix κ ι K} (h : MatInj A) (hn : V ≠ ⊥) : push A V ≠ ⊥ := by
  classical
  obtain ⟨B, hb⟩ := h
  intro e; apply hn
  rw [← push_one V, ← hb, push_mul, e]
  exact Submodule.map_bot _

lemma exists_basis (V : Plane K ι) :
    ∃ n, ∃ A : Matrix ι (Fin n) K, MatInj A ∧ ran A = V := by
  let e := (finBasis K V).equivFun.symm
  obtain ⟨A, h⟩ := Matrix.toLin'.surjective (V.subtype.comp e.toLinearMap)
  refine ⟨_, A, (matInj_iff A).mpr ?_, ?_⟩
  · change Function.Injective A.toLin'
    rw [h]
    exact V.injective_subtype.comp e.injective
  · change LinearMap.range A.toLin' = _
    rw [h, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      Submodule.range_subtype]

lemma projector_mem [DecidableEq ι] (A : Matrix κ ι K) (B : Matrix ι κ K)
    (h : B * A = 1) (x : κ → K) :
    x ∈ ran A ↔ (A * B) *ᵥ x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    change _ *ᵥ (A *ᵥ y) = A *ᵥ y
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, h, Matrix.mul_one]
  · intro e
    exact ⟨B *ᵥ x, (Matrix.mulVec_mulVec ..).trans e⟩

lemma projector_vanish [DecidableEq ι] [DecidableEq κ]
    (A : Matrix κ ι K) (B : Matrix ι κ K) (h : B * A = 1) :
    vanish (1 - A * B) = ran A := by
  ext x
  rw [mem_vanish, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero,
    projector_mem A B h, eq_comm]

lemma exists_eqs (V : Plane K ι) : ∃ T : Matrix ι ι K, vanish T = V := by
  classical
  obtain ⟨_, A, ⟨B, h⟩, rfl⟩ := exists_basis V
  exact ⟨_, projector_vanish A B h⟩

set_option backward.isDefEq.respectTransparency false in
lemma factor_vanish (T : Matrix κ ι K) (U : Matrix τ ι K)
    (h : vanish T ≤ vanish U) :
    ∃ Q : Matrix τ κ K, Q * T = U := by
  classical
  let t := T.toLin'
  obtain ⟨g, e⟩ := ((t.ker.liftQ U.toLin' h).comp
    t.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨g.toMatrix', Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  change (g.comp t.range.subtype) ⟨t x, x, rfl⟩ = _
  rw [e, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

lemma projector_mul [Fintype τ] [DecidableEq ι]
    (A : Matrix κ ι K) (B : Matrix ι κ K) (h : B * A = 1)
    (C : Matrix κ τ K) (k : ran C ≤ ran A) :
    A * (B * C) = C := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  exact (projector_mem A B h _).mp (k ⟨_, rfl⟩)

end matrices

/-! ## Adapted bases -/

section extend

/-- Augment a matrix by a column. -/
def augment (A : Matrix ι κ K) (p : ι → K) : Matrix ι (Option κ) K :=
  .of fun i j => Option.elim j (p i) (A i)

variable [Fintype κ]

lemma augment_mulVec (A : Matrix ι κ K) (p : ι → K) (x : Option κ → K) :
    augment A p *ᵥ x = (x none) • p + A *ᵥ (x ∘ some) := by
  funext i
  simp [augment, Matrix.mulVec, dotProduct, Fintype.sum_option, mul_comm]

lemma augment_none [DecidableEq κ] (A : Matrix ι κ K) (p : ι → K) :
    augment A p *ᵥ Pi.single none 1 = p := by
  rw [Matrix.mulVec_single_one]
  rfl

lemma pre_augment (A : Matrix ι κ K) (p : ι → K)
    (h : ran A ≤ W) (hp : p ∉ W) :
    pre (augment A p) W = van K none := by
  ext x
  rw [mem_pre, augment_mulVec, mem_van, W.add_mem_iff_left (show A *ᵥ _ ∈ W from h ⟨_, rfl⟩)]
  exact ⟨fun hf => by_contra fun hn => hp ((W.smul_mem_iff hn).mp hf),
    fun e => by rw [e, zero_smul]; exact W.zero_mem⟩

variable [Fintype ι]

lemma augment_inj (A : Matrix ι κ K) (h : MatInj A) (p : ι → K) (hp : p ∉ ran A) :
    MatInj (augment A p) := by
  rw [matInj_iff]
  change Function.Injective (augment A p).mulVecLin
  rw [injective_iff_map_eq_zero]
  intro x hx
  change _ *ᵥ x = 0 at hx
  have t : x ∈ pre (augment A p) (ran A) := by
    rw [mem_pre, hx]; exact Submodule.zero_mem _
  rw [pre_augment A p le_rfl hp, mem_van] at t
  rw [augment_mulVec, t, zero_smul, zero_add, ← Matrix.mulVec_zero A] at hx
  funext i
  cases i with
  | none => exact t
  | some j => exact congrFun ((matInj_iff A).mp h hx) j

lemma dim_ran (A : Matrix ι κ K) (h : MatInj A) :
    pdim (ran A) = (Fintype.card κ : ℤ) - 1 := by
  unfold pdim ran
  rw [LinearMap.finrank_range_of_inj ((matInj_iff A).mp h), finrank_fintype_fun_eq_card]

lemma augment_basis {H : Plane K ι} (hh : Hyper H)
    (A : Matrix ι κ K) (hi : MatInj A) (e : ran A = V ⊓ H)
    (p : ι → K) (hp : p ∈ V) (hn : p ∉ H) :
    MatInj (augment A p) ∧ ran (augment A p) = V ∧
      pre (augment A p) H = van K none := by
  have le : ran A ≤ H := by rw [e]; exact inf_le_right
  have inj := augment_inj A hi p (fun h => hn (le h))
  refine ⟨inj, eq_of_pdim ?_ ?_, pre_augment A p le hn⟩
  · rintro _ ⟨x, rfl⟩
    change _ *ᵥ x ∈ V
    rw [augment_mulVec]
    have h : A *ᵥ (x ∘ some) ∈ ran A := ⟨_, rfl⟩
    rw [e] at h
    exact V.add_mem (V.smul_mem _ hp) h.1
  · have eq := hh.cut (V := V) (fun h => hn (h hp))
    rw [← e, dim_ran A hi] at eq
    rw [dim_ran _ inj, Fintype.card_option]
    omega

end extend

section adapted

variable [Fintype ι] {D L : Plane K ι}

lemma basis_chart (hl : Hyper L) (hn : ¬ V ≤ L) :
    ∃ n, ∃ A : Matrix ι (Option (Fin n)) K,
      MatInj A ∧ ran A = V ∧ pre A L = van K none := by
  obtain ⟨p, hp, k⟩ := SetLike.not_le_iff_exists.mp hn
  obtain ⟨n, A, hi, e⟩ := exists_basis (V ⊓ L)
  exact ⟨n, _, augment_basis hl A hi e p hp k⟩

lemma basis_aligned (hd : Hyper D) (hl : Hyper L) (H : Plane K ι)
    (p : ¬ V ⊓ H ≤ D) (q : ¬ V ⊓ D ≤ L) :
    ∃ n, ∃ A : Matrix ι (Option (Option (Fin n))) K,
      MatInj A ∧ ran A = V ∧
      pre A D = van K none ∧
      van K none ⊓ van K (some none) ≤ pre A L ∧
      Pi.single none 1 ∈ pre A H := by
  obtain ⟨x, hx, hn⟩ := SetLike.not_le_iff_exists.mp p
  obtain ⟨n, A, hi, e, hL⟩ := basis_chart hl q
  obtain ⟨i, r, d⟩ := augment_basis hd A hi e x hx.1 hn
  refine ⟨n, _, i, r, d, ?_, ?_⟩
  · intro y hy
    rw [mem_pre, augment_mulVec, mem_van.mp hy.1, zero_smul, zero_add, ← mem_pre, hL]
    exact mem_van.mpr (mem_van.mp hy.2)
  · rw [mem_pre, augment_none]
    exact hx.2

end adapted

/-! ## Finite arrangements -/

open Classical

abbrev Pack (K : Type) [Field K] (ι : Type) := Finset (Plane K ι)

variable {s t u c : Pack K ι} {d e : ℤ}

def Hypers (s : Pack K ι) : Prop := ∀ V ∈ s, Hyper V

def General (H V : Plane K ι) (s : Pack K ι) : Prop :=
  ∀ t : Pack K ι, t ⊆ s →
    V ⊓ t.inf id ≤ H → V ⊓ t.inf id = ⊥

lemma hypers_empty : Hypers (∅ : Pack K ι) := by simp [Hypers]

lemma Hypers.subset (h : Hypers s) (k : t ⊆ s) : Hypers t :=
  fun V hV => h V (k hV)

lemma Hypers.insert (h : Hypers s) (v : Hyper V) : Hypers (insert V s) := by
  simpa [Hypers, v] using h

lemma Hypers.union (h : Hypers s) (k : Hypers t) : Hypers (s ∪ t) :=
  fun V hV => (Finset.mem_union.mp hV).elim (h V) (k V)

namespace General

variable {H D : Plane K ι}

lemma sub (g : General H V s) (k : t ⊆ s) : General H V t :=
  fun u hu => g u (hu.trans k)

lemma inf (g : General H V s) (h : D ∈ s) : General H (V ⊓ D) s := by
  intro t ht
  simpa [inf_assoc] using g _ (Finset.insert_subset h ht)

lemma avoids (g : General H V s) (h : V ≤ H) : V = ⊥ := by
  simpa using g ∅ (Finset.empty_subset _) (by simpa)

end General

lemma exists_general [Infinite K] (s c : Pack K ι) :
    ∃ H, Hyper H ∧ ∀ V ∈ s, General H V c := by
  let b := s.biUnion fun V => c.powerset.image fun t => V ⊓ t.inf id
  obtain ⟨H, hyp, _, k⟩ := avoid b ⊥
  refine ⟨H, hyp, fun V hV t ht h => le_bot_iff.mp (k _ ?_ h)⟩
  exact Finset.mem_biUnion.mpr ⟨_, hV, Finset.mem_image.mpr
    ⟨_, Finset.mem_powerset.mpr ht, rfl⟩⟩

def SmallDim (s : Pack K ι) (d : ℤ) : Prop :=
  ∀ V ∈ s, V ≠ ⊥ → pdim V ≤ d

def Caught (V : Plane K ι) (s : Pack K ι) : Prop :=
  ∃ W ∈ s, V ≤ W

def Inside (s t : Pack K ι) : Prop :=
  ∀ V ∈ s, Caught V t

lemma Caught.mem (h : V ∈ s) : Caught V s := ⟨_, h, le_rfl⟩

lemma Caught.smaller (h : Caught V s) (k : W ≤ V) : Caught W s := by
  obtain ⟨_, v, l⟩ := h
  exact ⟨_, v, k.trans l⟩

lemma Caught.bigger (h : Caught V s) (k : Inside s t) : Caught V t := by
  obtain ⟨_, v, l⟩ := h
  exact (k _ v).smaller l

lemma Inside.subset (h : s ⊆ t) : Inside s t := fun _ v => .mem (h v)

lemma Inside.trans (h : Inside s t) (k : Inside t u) : Inside s u :=
  fun _ v => (h _ v).bigger k

def crossCut (s t : Pack K ι) : Pack K ι :=
  s.biUnion fun V => t.image (V ⊓ ·)

lemma mem_crossCut : V ∈ crossCut s t ↔ ∃ A ∈ s, ∃ B ∈ t, V = A ⊓ B := by
  simp [crossCut, eq_comm]

lemma crossCut_inside (s t : Pack K ι) : Inside (crossCut s t) s := by
  intro V h
  obtain ⟨A, a, B, _, rfl⟩ := mem_crossCut.mp h
  exact ⟨_, a, inf_le_left⟩

lemma Caught.crossCut (h : Caught V s) (k : Caught V t) :
    Caught V (crossCut s t) := by
  obtain ⟨_, a, l⟩ := h
  obtain ⟨_, b, m⟩ := k
  exact ⟨_, mem_crossCut.mpr ⟨_, a, _, b, rfl⟩, le_inf l m⟩

namespace SmallDim

lemma larger (h : SmallDim s d) (k : d ≤ e) : SmallDim s e :=
  fun _ v n => (h _ v n).trans k

variable [Finite ι]

lemma bot (h : SmallDim s d) (k : d < 0) (v : V ∈ s) : V = ⊥ :=
  by_contra fun n => n (bot_of_pdim ((h _ v n).trans_lt k))

lemma smaller (h : SmallDim s d) (k : Inside t s) : SmallDim t d := by
  intro V v n
  obtain ⟨W, w, l⟩ := k _ v
  exact (pdim_strictMono.monotone l).trans (h _ w (ne_bot_of_le_ne_bot n l))

lemma cross (h : SmallDim s d)
    (k : ∀ V ∈ s, Caught V t → V ≠ ⊥ → pdim V < d) :
    SmallDim (crossCut s t) (d - 1) := by
  intro W w n
  obtain ⟨V, v, H, a, rfl⟩ := mem_crossCut.mp w
  suffices pdim (V ⊓ H) < d by omega
  rcases (inf_le_left (a := V) (b := H)).eq_or_lt with e | lt
  · exact k _ (e.symm ▸ v) ⟨_, a, inf_le_right⟩ n
  exact (pdim_strictMono lt).trans_le (h _ v (ne_bot_of_le_ne_bot n lt.le))

lemma cross_avoidance (h : SmallDim s d)
    (k : ∀ H ∈ t, ∀ V ∈ s, V ≤ H → V = ⊥) :
    SmallDim (crossCut s t) (d - 1) := by
  apply h.cross
  rintro V v ⟨H, a, l⟩ n
  exact (n (k _ a _ v l)).elim

lemma nodes (h : SmallDim s d) (v : V ∈ s) (w : W ∈ s) (ne : V ≠ W)
    (n : V ⊓ W ≠ ⊥) : pdim (V ⊓ W) < d := by
  by_contra! k
  have hv := h V v (ne_bot_of_le_ne_bot n inf_le_left)
  have hw := h W w (ne_bot_of_le_ne_bot n inf_le_right)
  exact ne ((eq_of_pdim inf_le_left (hv.trans k)).symm.trans
    (eq_of_pdim inf_le_right (hw.trans k)))

end SmallDim

lemma SmallDim.exists_cuts [Infinite K] [Finite ι]
    (h : SmallDim s d) (k : SmallDim u (d - 1)) (dels : Pack K ι) :
    ∃ c H, Hypers c ∧ Hyper H ∧
      (∀ V ∈ s, General H V (c ∪ dels)) ∧
      SmallDim (crossCut s (insert H c)) (d - 1) ∧
      Inside u (insert H c) ∧
      (∀ V ∈ s, pdim V < d → Caught V (insert H c)) ∧
      ∀ V ∈ s, ∀ W ∈ s, V ≠ W → Caught (V ⊓ W) (insert H c) := by
  let lo := (u ∪ s ∪ crossCut s s).filter fun V => V ≠ ⊥ → pdim V < d
  choose f hyp le av using avoid s
  let c := lo.image f
  obtain ⟨H, hypH, g⟩ := exists_general s (c ∪ dels)
  have inside : Inside lo (insert H c) := fun V v =>
    ⟨f V, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ v), le V⟩
  refine ⟨c, H, ?_, hypH, g, h.cross ?_, ?_, ?_, ?_⟩
  · intro A a
    obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp a
    exact hyp V
  · rintro V v ⟨A, a, l⟩ n
    rcases Finset.mem_insert.mp a with rfl|m
    · exact (n ((g _ v).avoids l)).elim
    obtain ⟨W, w, rfl⟩ := Finset.mem_image.mp m
    have vw := av _ _ v l
    exact (pdim_strictMono.monotone vw).trans_lt
      ((Finset.mem_filter.mp w).2 (ne_bot_of_le_ne_bot n vw))
  · intro V v
    exact inside V (Finset.mem_filter.mpr ⟨by simp [v], fun n => by have := k V v n; omega⟩)
  · intro V v dim
    exact inside V (Finset.mem_filter.mpr ⟨by simp [v], fun _ => dim⟩)
  · intro V v W w ne
    have mem := mem_crossCut.mpr ⟨V, v, W, w, rfl⟩
    exact inside _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ mem, h.nodes v w ne⟩)

/-! ## Spreading out -/

open Filter CategoryTheory TopologicalSpace AlgebraicGeometry

lemma by_field {S : Scheme.{0}} {X : SFT S} (P : X.X → Prop)
    (h : ∀ (R : Type) [Field R] (s : S.pt R) (x : X.pt s), P x.val.support)
    (x : X.X) : P x := by
  simpa using h _ (X.π.pt (X.X.ptRes x)) ⟨_, rfl⟩

lemma inm_range {S : Scheme.{0}} {X Y : SFT S} (f : X ⟶ Y) [IsImmersion f.hom]
    {R : Type} [Field R] {s : S.pt R} (y : Y.pt s) :
    y.val.support ∈ Set.range f.hom ↔ y ∈ Set.range f.pt := by
  constructor
  · intro h
    obtain ⟨g, e⟩ := IsImmersion.exists_lift_reduced f.hom y.val.hom (by
      rintro _ ⟨t, rfl⟩
      exact (congrArg y.val.hom (Subsingleton.elim t _)).symm ▸ h)
    let x : X.X.pt R := ⟨g⟩
    have ex : f.hom.pt x = y.val := by ext; exact e
    refine ⟨⟨x, ?_⟩, Subtype.ext ex⟩
    rw [← f.over, Scheme.pt.pt_comp, ex, y.property]
  · rintro ⟨x, rfl⟩
    exact ⟨x.val.support, rfl⟩

/-- Shrinking base for a field K: regular functions embed in K, and
each element eventually becomes regular. -/
structure Shrink (K : Type) [Field K] where
  I : Type
  S : I → Scheme.{0}
  ln : ∀ i, IsLocallyNoetherian (S i)
  red : ∀ i, IsReduced (S i)
  gen : ∀ i, Γ(S i, ⊤) →+* K
  inj : ∀ i, Function.Injective (gen i)
  l : Filter I
  eventual : ∀ a, ∀ᶠ i in l, a ∈ Set.range (gen i)

namespace Shrink

attribute [instance] ln red

variable (P : Shrink K)

abbrev Mat (i : P.I) (κ ι : Type) := Matrix κ ι Γ(P.S i, ⊤)

lemma minj (i : P.I) : Function.Injective (fun a : P.Mat i κ ι => a.map (P.gen i)) := by
  intro a b e
  ext r c
  exact P.inj i (congrArg (fun m => m r c) e)

variable [Fintype ι] [Fintype κ] [Fintype τ]

lemma lift (A : Matrix κ ι K) :
    ∀ᶠ i in P.l, ∃ a : P.Mat i κ ι, a.map (P.gen i) = A := by
  filter_upwards [show ∀ᶠ i in P.l, ∀ r c, A r c ∈ Set.range (P.gen i) from
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => P.eventual _] with i h
  choose a e using h
  exact ⟨.of a, Matrix.ext e⟩

lemma lift_split (A : Matrix κ ι K) (h : MatInj A) :
    ∀ᶠ i in P.l, ∃ a : P.Mat i κ ι, a.map (P.gen i) = A ∧ MatInj a := by
  obtain ⟨B, hb⟩ := h
  filter_upwards [P.lift A, P.lift B]
  rintro i ⟨a, ha⟩ ⟨b, he⟩
  refine ⟨a, ha, MatInj.of_left b (P.minj i ?_)⟩
  simp only [Matrix.map_mul, he, ha, hb, Matrix.map_one _ (map_zero _) (map_one _)]

/-- Closed realization: smallest closed containing all realizable
(without further shrinking) split sub-planes. -/
def flat (i : P.I) (V : Plane K ι) : Closeds (rel ι (P.S i)).X :=
  sInf {C | ∀ (μ : Type) [Fintype μ] (a : P.Mat i ι μ) (h : MatInj a),
    ran (a.map (P.gen i)) ≤ V → Set.range (relMat a h).hom ⊆ C}

lemma mono (i : P.I) : Monotone (P.flat (ι := ι) i) := by
  intro V W e
  exact sInf_le_sInf (fun _ h μ _ a ha k => h μ a ha (k.trans e))

set_option backward.isDefEq.respectTransparency false in
lemma flat_ran (i : P.I) (a : P.Mat i ι κ) (h : MatInj a) :
    (P.flat i (ran (a.map (P.gen i))) : Set _) = Set.range (relMat a h).hom := by
  have := isClosedImmersion_relMat a h
  let C : Closeds (rel ι (P.S i)).X :=
    ⟨_, (relMat a h).hom.isClosedEmbedding.isClosed_range⟩
  refine congrArg SetLike.coe (a₂ := C) (le_antisymm (sInf_le ?_)
    (le_sInf fun _ g => g κ a h le_rfl))
  intro μ _ c j k
  obtain ⟨b, e⟩ := h
  have be : b.map (P.gen i) * a.map (P.gen i) = 1 := by
    rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  have f : a * (b * c) = c :=
    P.minj i (by simpa only [Matrix.map_mul] using projector_mul _ _ be _ k)
  have bc : MatInj (b * c) := by
    obtain ⟨d, hd⟩ := j
    exact MatInj.of_left (d * a) (by rw [Matrix.mul_assoc, f, hd])
  rw [show relMat c j = relMat (b * c) bc ≫ relMat a ⟨b, e⟩ by
    rw [← relMat_mul]; congr 1; exact f.symm]
  rintro _ ⟨x, rfl⟩
  exact ⟨_, rfl⟩

@[simp] lemma flat_top (i : P.I) : P.flat (ι := ι) i ⊤ = ⊤ := by
  have e := P.flat_ran (ι := ι) i 1 MatInj.one
  rw [Matrix.map_one _ (map_zero _) (map_one _), ran_one, relMat_one] at e
  exact SetLike.coe_injective (e.trans Set.range_id)

@[simp] lemma flat_bot (i : P.I) : P.flat (ι := ι) i ⊥ = ⊥ := by
  have : IsEmpty (rel Empty (P.S i)).X :=
    ⟨fun x => Empty.elim (((generates_pull_X (relSnd Empty _)).exists_isUnit x).choose)⟩
  let e : Empty ↪ ι := .ofIsEmpty
  have f := P.flat_ran i _ (embMat_inj e)
  rw [Set.range_eq_empty] at f
  exact bot_unique ((P.mono i bot_le).trans (SetLike.coe_injective f).le)

lemma specialize_le (T : Matrix κ ι K) (U : Matrix τ ι K)
    (h : vanish T ≤ vanish U) :
    ∀ᶠ i in P.l, ∀ (t : P.Mat i κ ι), t.map (P.gen i) = T →
      ∀ (u : P.Mat i τ ι), u.map (P.gen i) = U →
        ∀ (R : Type) [Field R] (s : (P.S i).pt R),
          vanish (t.map s.evalTop) ≤ vanish (u.map s.evalTop) := by
  obtain ⟨Q, hQ⟩ := factor_vanish T U h
  filter_upwards [P.lift Q]
  rintro i ⟨q, hq⟩ t ht u hu R _ s x hx
  have e : q * t = u := P.minj i (by simp only [Matrix.map_mul, hq, ht, hQ, hu])
  rw [← e, Matrix.map_mul, mem_vanish, ← Matrix.mulVec_mulVec,
    (mem_vanish _ _).mp hx, Matrix.mulVec_zero]

/-- Eventually, the realization is cut out at field points by
any system of equations for the generic plane. -/
lemma eqns (T : Matrix κ ι K) :
    ∀ᶠ i in P.l, ∀ (t : P.Mat i κ ι), t.map (P.gen i) = T →
      ∀ {R : Type} [Field R] {s : (P.S i).pt R} {x : (rel ι (P.S i)).pt s}
        {v : ι → R}, Rep (relPt x) v →
        (x.val.support ∈ P.flat i (vanish T) ↔ v ∈ vanish (t.map s.evalTop)) := by
  obtain ⟨n, A, ⟨B, h⟩, e⟩ := exists_basis (vanish T)
  have ev := (projector_vanish A B h).trans e
  filter_upwards [P.lift A, P.lift B, P.specialize_le _ _ ev.le, P.specialize_le _ _ ev.ge]
  rintro i ⟨a, ha⟩ ⟨b, hb⟩ h1 h2 t ht R _ s x v hv
  have hab : b * a = 1 := P.minj i (by
    simp only [Matrix.map_mul, ha, hb, h, Matrix.map_one _ (map_zero _) (map_one _)])
  have ep : (1 - a * b).map (P.gen i) = 1 - A * B := by
    rw [Matrix.map_sub (hf := map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, ha, hb]
  have eh : b.map s.evalTop * a.map s.evalTop = 1 := by
    rw [← Matrix.map_mul, hab, Matrix.map_one _ (map_zero _) (map_one _)]
  have ee := le_antisymm (h1 _ ep _ ht R s) (h2 _ ht _ ep R s)
  rw [Matrix.map_sub (hf := map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_mul, projector_vanish _ _ eh] at ee
  have split := MatInj.of_left b hab
  have := isClosedImmersion_relMat a split
  rw [← e, ← ha, ← SetLike.mem_coe, P.flat_ran i a split, inm_range, ← ee]
  exact relMat_pt_range _ _ hv

lemma preimage (A : Matrix κ ι K) (W : Plane K κ) :
    ∀ᶠ i in P.l, ∀ (a : P.Mat i κ ι), a.map (P.gen i) = A → ∀ (h : MatInj a)
      (x : (rel ι (P.S i)).X),
      (relMat a h).hom x ∈ P.flat i W ↔ x ∈ P.flat i (pre A W) := by
  obtain ⟨T, rfl⟩ := exists_eqs W
  filter_upwards [P.lift T, P.eqns T, P.eqns (T * A)]
  rintro i ⟨t, ht⟩ h₁ h₂ a ha h
  rw [pre_vanish]
  apply by_field
  intro R _ s x
  obtain ⟨v, hv⟩ := exists_rep (relPt x)
  have e : (t * a).map (P.gen i) = T * A := by rw [Matrix.map_mul, ht, ha]
  rw [h₂ _ e hv, Matrix.map_mul, ← pre_vanish, mem_pre]
  exact h₁ _ ht (hv.relMat a h)

lemma meet (V W : Plane K ι) :
    ∀ᶠ i in P.l, P.flat i (V ⊓ W) = P.flat i V ⊓ P.flat i W := by
  obtain ⟨n, A, hi, rfl⟩ := exists_basis V
  filter_upwards [P.lift_split A hi, P.preimage A W, P.preimage A (ran A ⊓ W)]
  rintro i ⟨a, ha, h⟩ h₁ h₂
  refine le_antisymm (le_inf (P.mono i inf_le_left) (P.mono i inf_le_right)) ?_
  rintro x ⟨hx, hw⟩
  have r := P.flat_ran i a h
  rw [ha] at r
  obtain ⟨y, rfl⟩ := r.subset hx
  have : pre A (ran A) = ⊤ := top_unique (fun _ _ => ⟨_, rfl⟩)
  rwa [h₂ _ ha h, pull_inf, this, top_inf_eq, ← h₁ _ ha h]

/-- Realized finite union. -/
def total (i : P.I) (s : Pack K ι) : Closeds (rel ι (P.S i)).X :=
  s.sup (P.flat i)

lemma total_empty (i : P.I) : P.total (ι := ι) i ∅ = ⊥ := rfl

lemma total_insert (i : P.I) (V : Plane K ι) (s : Pack K ι) :
    P.total i (insert V s) = P.flat i V ⊔ P.total i s := Finset.sup_insert

lemma total_singleton (i : P.I) (V : Plane K ι) :
    P.total i {V} = P.flat i V := Finset.sup_singleton

lemma total_union (i : P.I) (s t : Pack K ι) :
    P.total i (s ∪ t) = P.total i s ⊔ P.total i t := Finset.sup_union

lemma mem_total (i : P.I) (s : Pack K ι) (x : (rel ι (P.S i)).X) :
    x ∈ P.total i s ↔ ∃ V ∈ s, x ∈ P.flat i V := by
  induction s using Finset.induction_on with
  | empty => simp [total_empty]; exact id
  | insert V s _ ih =>
    rw [total_insert]
    change x ∈ P.flat i V ∨ x ∈ P.total i s ↔ _
    simp [ih]

lemma summand (i : P.I) (h : V ∈ s) : P.flat i V ≤ P.total i s :=
  Finset.le_sup h

lemma caught (i : P.I) (h : Caught V s) : P.flat i V ≤ P.total i s := by
  obtain ⟨_, w, l⟩ := h
  exact (P.mono i l).trans (P.summand i w)

lemma inside (i : P.I) (h : Inside s t) : P.total i s ≤ P.total i t :=
  Finset.sup_le (fun _ w => P.caught i (h _ w))

lemma total_bot (i : P.I) (h : SmallDim s d) (k : d < 0) : P.total i s = ⊥ :=
  bot_unique (Finset.sup_le fun _ w => by rw [h.bot k w, flat_bot])

lemma total_cross (s t : Pack K ι) :
    ∀ᶠ i in P.l, P.total i (crossCut s t) = P.total i s ⊓ P.total i t := by
  have : ∀ᶠ i in P.l, ∀ V ∈ s, ∀ W ∈ t,
      P.flat i (V ⊓ W) = P.flat i V ⊓ P.flat i W :=
    s.eventually_all.mpr fun _ _ => t.eventually_all.mpr fun _ _ => P.meet _ _
  filter_upwards [this] with i h
  ext x
  change x ∈ P.total i (crossCut s t) ↔ x ∈ P.total i s ∧ x ∈ P.total i t
  rw [mem_total, mem_total, mem_total]
  constructor
  · rintro ⟨A, a, hx⟩
    obtain ⟨V, v, W, w, rfl⟩ := mem_crossCut.mp a
    rw [h V v W w] at hx
    exact ⟨⟨_, v, hx.1⟩, _, w, hx.2⟩
  · rintro ⟨⟨V, v, hx⟩, W, w, hw⟩
    exact ⟨_, mem_crossCut.mpr ⟨_, v, _, w, rfl⟩, by rw [h V v W w]; exact ⟨hx, hw⟩⟩

end Shrink

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre
