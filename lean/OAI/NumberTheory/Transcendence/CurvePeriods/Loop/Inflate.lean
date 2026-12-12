module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Loop.Rectify

/-!
# Inflating a loop gate

Pass from the regular sheet register to any free sheet action of the
larger comparison. Also reorder registers, and restrict the buffer
on the input side to the buffer length already present on the output.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge Arc Filter
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

open Curves

/-- Decompose a free action equivariantly as copies. -/
lemma copies {G S : Type} [Group G] [Finite S]
    (f : G →* Equiv.Perm S) (hf : ∀ s, Function.Injective (fun g => f g s)) :
    ∃ (D : Type) (_ : Fintype D) (e : S ≃ G × D), ∀ g s,
      e (f g s) = (g * (e s).1, (e s).2) := by
  let := MulAction.compHom S f
  let D := Quotient (MulAction.orbitRel G S)
  let a := Quotient.mk (MulAction.orbitRel G S)
  let F : G × D → S := fun p => p.1 • p.2.out
  have hF (g : G) (d : D) : a (F (g,d)) = d :=
    Eq.trans (Quotient.sound ⟨g,rfl⟩) d.out_eq
  have hi : Function.Injective F := by
    rintro ⟨g,d⟩ ⟨g',d'⟩ h
    have : d = d' := by rw [← hF g d,h,hF]
    subst d'
    exact Prod.ext (hf d.out h) rfl
  have hs : Function.Surjective F := by
    intro s
    obtain ⟨g,hg⟩ := Quotient.exact (a s).out_eq.symm
    exact ⟨(g,a s),hg⟩
  let e := Equiv.ofBijective F ⟨hi,hs⟩
  refine ⟨D, Fintype.ofFinite D, e.symm, fun g s => ?_⟩
  obtain ⟨⟨u,d⟩,rfl⟩ := e.surjective s
  rw [e.symm_apply_apply, e.symm_apply_eq]
  exact (mul_smul g u d.out).symm

section Cells

variable {G J K L : Type}

/-- Board on two sheets. -/
def fiberBlock (X : Matrix ((G × J) × K) ((G × J) × L) ℂ) (u v : G) :
    Matrix (J × K) (J × L) ℂ :=
  Matrix.of fun i j => X ((u,i.1),i.2) ((v,j.1),j.2)

/-- Cell at given sheets and buffer slots. -/
def cell (X : Matrix ((G × J) × K) ((G × J) × L) ℂ)
    (u v : G) (k : K) (l : L) : Matrix J J ℂ :=
  cut (fiberBlock X u v) k l

lemma cell_tensor (X : Matrix (G × J) (G × J) ℂ) (B : Matrix K L ℂ) (u v : G) (k l) :
    cell (X ⊗ₖ B) u v k l = B k l • X.prodBlock u v :=
  Matrix.ext fun _ _ => mul_comm _ _

variable [Fintype G] [Fintype J] [DecidableEq G]

lemma fiberBlock_left [Fintype K] (X : Matrix ((G × J) × K) ((G × J) × L) ℂ)
    (D : Matrix (J × K) (J × K) ℂ) (u v) :
    fiberBlock (onLast G D * X) u v = D * fiberBlock X u v := by
  ext
  simp [fiberBlock, Matrix.mul_apply, onLast_apply, Fintype.sum_prod_type]

lemma fiberBlock_right [Fintype L] (X : Matrix ((G × J) × K) ((G × J) × L) ℂ)
    (E : Matrix (J × L) (J × L) ℂ) (u v) :
    fiberBlock (X * onLast G E) u v = fiberBlock X u v * E := by
  ext
  simp [fiberBlock, Matrix.mul_apply, onLast_apply, Fintype.sum_prod_type]

end Cells

variable {ι Y S D : Type} [Fintype ι] [DecidableEq ι]
variable {L V n : ℕ} {p : Pace L}

def rearrange (p : Pace L) (Y : Type) (e : S ≃ Sheet ι V × D) :
    State p Y S ≃ Nodes p ι Y V (M p) × D where
  toFun := fun (j,s,k) => ((((e s).1, j), k), (e s).2)
  invFun := fun (((u,j),k),d) => (j,e.symm (u,d),k)
  left_inv x := by simp
  right_inv x := by simp

variable (e : S ≃ Sheet ι V × D) [DecidableEq D]

section Inflate
variable {R : Type} [CommRing R]

def spread (X : Panel p ι Y V (M p) R) :
    Matrix (State p Y S) (State p Y S) R :=
  (X ⊗ₖ (1 : Matrix D D R)).submatrix (rearrange p Y e) (rearrange p Y e)

def inflate (hn : M p ≤ n) (X : Panel p ι Y V n R) :
    Matrix (State p Y S) (State p Y S) R :=
  spread e (X.submatrix id (Prod.map id (Fin.castLE hn)))

lemma spread_apply (X : Panel p ι Y V (M p) R) (x y : State p Y S) :
    spread e X x y =
      if (e x.2.1).2 = (e y.2.1).2 then
        X (((e x.2.1).1, x.1), x.2.2) (((e y.2.1).1, y.1), y.2.2)
      else 0 := by
  simp [spread, one_apply, rearrange]

lemma spread_sub (X Y' : Panel p ι Y V (M p) R) :
    spread e (X - Y') = spread e X - spread e Y' := by
  ext; simp only [Matrix.sub_apply,spread_apply]; split <;> simp

variable (hn : M p ≤ n)

lemma inflate_sub (X Y' : Panel p ι Y V n R) :
    inflate e hn (X - Y') = inflate e hn X - inflate e hn Y' :=
  spread_sub ..

lemma inflate_add (X Y' : Panel p ι Y V n R) :
    inflate e hn (X + Y') = inflate e hn X + inflate e hn Y' := by
  rw [← sub_eq_iff_eq_add, ← inflate_sub, add_sub_cancel_right]

lemma map_inflate {T : Type} [CommRing T] (X : Panel p ι Y V n R) (σ : R →+* T) :
    (inflate e hn X).map σ = inflate e hn (X.map σ) := by
  ext; simp [inflate, spread_apply, apply_ite σ]

lemma cut_inflate (X : Panel p ι Y V n ℂ) (u v) :
    cut (inflate e hn X) u v =
      if (e u.1).2 = (e v.1).2 then
        cell X (e u.1).1 (e v.1).1 u.2 (Fin.castLE hn v.2)
      else 0 := by
  ext; simp only [cut_apply,inflate,spread_apply]
  split <;> rfl

lemma paid_inflate {X : Panel p ι Y V n qbar} {a} (h : Paid a X) :
    Paid a (inflate e hn X) := by
  refine h.transport _ (fun x y => ?_)
  rw [inflate, spread_apply]
  split
  · exact Or.inr ⟨_,_,rfl⟩
  · exact Or.inl rfl

variable [NeZero V] [Fintype Y]

lemma inflate_eq [DecidableEq Y] (X : Panel p ι Y V n ℂ) :
    inflate e hn X = spread e (Continuation.cut 0 X) := by
  unfold inflate
  congr 1
  ext x y
  rw [Continuation.cut, Matrix.mul_apply, Finset.sum_eq_single_of_mem
    (y.1, Fin.castLE hn y.2) (Finset.mem_univ _)]
  · simp [translateMat_zero_apply,Prod.map]
  · intro z _ hz
    rw [kroneckerMap_apply, translateMat_zero_apply, one_apply]
    split
    · rw [ite_eq_right, mul_zero,mul_zero]
      exact fun h => hz (Prod.ext ‹_› (Fin.ext h))
    · rw [zero_mul, mul_zero]

variable [Fintype S] [Fintype D]

lemma norm_spread_le (X : Panel p ι Y V (M p) ℂ) : ‖spread e X‖ ≤ ‖X‖ := by
  rw [spread, opNorm_submatrix_equiv]
  exact (opNorm_kronecker_le ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) opNorm_one_le)

lemma norm_inflate_le (X : Panel p ι Y V n ℂ) : ‖inflate e hn X‖ ≤ ‖X‖ :=
  (norm_spread_le ..).trans (opNorm_submatrix_le _ _
    (Function.injective_id.prodMap (Fin.castLE_injective hn)))

lemma rank_inflate {X : Panel p ι Y V n R} {r}
    (h : Factors (r * Fintype.card (Nodes p ι Y V (M p))) X) :
    Factors (r * Fintype.card (State p Y S)) (inflate e hn X) := by
  rw [Fintype.card_congr (rearrange p Y e), Fintype.card_prod, Nat.cast_mul, ←mul_assoc]
  exact ((h.submatrix ..).kronecker (Factors.rows _)).submatrix ..

end Inflate

variable [NeZero V] [Fintype Y] [DecidableEq Y]
variable {K : Type} [Field K] [NumberField K] {A : Arm K ι} {B : Arm K Y}
variable (i : RootI K) (v : InfinitePlace K) (g : GL ι ℤ) (r : ArmRepeat A B)
variable {f : GL Y (ZMod V) →* Equiv.Perm S}

local notation "τ" => A.transition i v g
local notation "w" => repTest (aMask p Y) r.toRepeat

private lemma run_lift (σ : GQ) (z : GL ι ℤ) :
    run w ((τ).dR σ z) = action B (i.move v (emb σ)) p (r.liftGL z) := by
  rw [run_repTest, Arm.transition_dR, r.lift_cmp, r.lift_map]
  rfl

private lemma lift_step (σ : GQ) (z : GL ι ℤ) :
    r.liftGL ((τ).step σ V z) = step B v V (emb σ) (r.liftGL z) := by
  apply Units.ext
  rw [Repeat.coe_liftGL, Arm.transition_step, r.lift_orient, r.lift_map, step_val]
  rfl

private lemma lift_allowed {σ : GQ} {z : GL ι ℤ} {a : ℕ} (ha : 1 ≤ a)
    (hz : z ∈ (τ).moves σ) (hb : IsSmall a z) : Allowed B a (r.liftGL z) := by
  refine ⟨r.lift_tri (A.loop_tri hz), fun x y => ?_⟩
  rw [Repeat.coe_liftGL]
  rcases r.entry x y with h|⟨u,s,h⟩
  · rw [h,one_apply]
    split
    · exact ha
    · exact Nat.zero_le _
  · rw [h]
    exact hb (false,u,s)

variable (he : ∀ u s, e (f (r.liftGL u) s) = (u * (e s).1, (e s).2))
include he

omit [DecidableEq D] in
private lemma lift_move_iff (σ : GQ) (z : GL ι ℤ) (s t) :
    s = f (step B v V (emb σ) (r.liftGL z)) t ↔
      (e s).1 = (τ).step σ V z * (e t).1 ∧ (e s).2 = (e t).2 := by
  rw [← e.injective.eq_iff, ← lift_step i v g r, he, Prod.ext_iff]

omit [DecidableEq D] in
private lemma mem_cell {σ : GQ} {c : ℕ}
    {X : Panel p ι Y V n ℂ} (hX : X ∈ Menu τ w V c n σ)
    {s t} (h : (e s).2 = (e t).2) (k l) :
    cell X (e s).1 (e t).1 k l ∈
      Submodule.span ℂ {M | ∃ z, Allowed B (cap L c) z ∧ s = f (step B v V (emb σ) z) t ∧
        M = action B (i.move v (emb σ)) p z} := by
  induction hX using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => exact Submodule.smul_mem _ _ ha
  | mem X hm =>
    rcases hm with ⟨_, ⟨z, ⟨hz,hb⟩, rfl⟩, Z, rfl⟩
    rw [cell_tensor]
    apply Submodule.smul_mem
    by_cases hs : (e s).1 = (τ).step σ V z * (e t).1
    · refine Submodule.subset_span ⟨_, lift_allowed i v g r (cap_pos ..) hz hb,
        (lift_move_iff e i v g r he ..).mpr ⟨hs,h⟩, ?_⟩
      ext
      simp only [prodBlock_apply,simultaneous,of_apply,ite_eq_left hs,run_lift]
    · have : (simultaneous τ σ V w z).prodBlock (e s).1 (e t).1 = 0 := by
        ext
        simp [simultaneous,hs]
      rw [this]
      exact Submodule.zero_mem _

variable {c : ℕ}

private lemma mem_high (hn : M p ≤ n)
    {X : Panel p ι Y V n ℂ} (hX : X ∈ Menu τ w V c n 1) (s t) :
    cut (inflate e hn X) s t ∈ highSpace B v p f (cap L c) s.1 t.1 := by
  rw [cut_inflate]
  split
  next h =>
    simpa only [highSpace,emb_one,step_high,RootI.move_algebraMap] using
      mem_cell e i v g r he hX h s.2 (Fin.castLE hn t.2)
  next => exact Submodule.zero_mem _

private lemma mem_low (hn : M p ≤ n)
    {X : Panel p ι Y V n ℂ} {σ : GQ} (hX : X ∈ Menu τ w V c n σ)
    {P Q} (hP : Okay P) (hQ : Okay Q) (s t) :
    cut (inflate e hn (dress P X Q)) s t ∈ lowSpace i B v p f (cap L c) (emb σ) s.1 t.1 := by
  rw [cut_inflate]
  split
  case isFalse => exact Submodule.zero_mem _
  rename_i h
  rw [cell,dress,fiberBlock_right,fiberBlock_left,cut_mul]
  refine Submodule.sum_mem _ (fun l _ => ?_)
  rw [cut_mul,Matrix.sum_mul]
  refine Submodule.sum_mem _ (fun k _ => ?_)
  rw [←cell]
  have hc := mem_cell e i v g r he hX h k l
  generalize cell X (e s.1).1 (e t.1).1 k l = Z at hc ⊢
  induction hc using Submodule.span_induction with
  | zero => rw [mul_zero,zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add,add_mul]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [mul_smul_comm,smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
  | mem _ hm =>
    rcases hm with ⟨z,hz,hz',rfl⟩
    exact Submodule.subset_span ⟨z, hz, hz', _, _, hP.filtered .., hQ.filtered .., rfl⟩

variable [DecidableEq S]

private lemma spread_target :
    spread e (simultaneous τ 1 V w g ⊗ₖ (1 : Matrix (Fin (M p)) (Fin (M p)) ℂ)) =
      target B v p f (r.liftGL g) := by
  ext ⟨x,s,k⟩ ⟨y,t,l⟩
  have hm := lift_move_iff e i v g r he 1 g s t
  rw [emb_one,step_high] at hm
  simp only [spread_apply,target,kroneckerMap_apply,of_apply,hm,simultaneous,
    run_lift,emb_one,RootI.move_algebraMap]
  split_ifs <;> simp_all

omit he in
lemma all_house {U W : Type} [Fintype U] [Fintype W]
    {X : Matrix U W qbar} {b : ℝ}
    (h : ∀ σ : qbar →+* ℂ, RootI.Good σ → ‖X.map σ‖ ≤ b) (σ : qbar →+* ℂ) :
    ‖X.map σ‖ ≤ b := by
  by_cases hσ : RootI.Good σ
  · exact h σ hσ
  · apply le_trans _ (h _ (RootI.good_conj hσ))
    apply opNorm_mono
    simp

variable [Fintype S]

private lemma gate_of_copies [Fintype D] (x : Rect τ w V c n) :
    Nonempty (Gate i B v p f (r.liftGL g) (cap L c)) := by
  refine ⟨inflate e x.ge x.mat, paid_inflate e x.ge x.paid, ?_,
    inflate e x.ge x.model, mem_high e i v g r he x.ge x.high, ?_, ?_, ?_⟩
  · refine all_house (fun σ hσ => ?_)
    rw [map_inflate]
    exact (norm_inflate_le ..).trans (x.house (galOfEmbedding σ) hσ)
  · rw [inflate_eq, ← spread_target e i v g r he, ←spread_sub]
    exact (norm_spread_le ..).trans x.fault
  · rw [map_inflate, ← inflate_sub]
    exact (norm_inflate_le ..).trans x.precise
  · intro σ hσ
    obtain ⟨X,hX,P,Q,Z,hP,hQ,hZ,herr⟩ := x.low (galOfEmbedding σ) hσ
    refine ⟨_, _, mem_low e i v g r he x.ge hX hP hQ, rank_inflate e x.ge hZ, ?_⟩
    rw [map_inflate, ← inflate_add, ← inflate_sub]
    exact (norm_inflate_le ..).trans herr

omit he in
theorem gate_of_rect (hf : ∀ s, Function.Injective (fun z => f z s))
    (x : Rect τ w V c n) :
    Nonempty (Gate i B v p f (r.liftGL g) (cap L c)) := by
  obtain ⟨D', _, e', he'⟩ := copies (f.comp r.liftGL)
    (fun s => (hf s).comp r.liftGL_injective)
  classical
  exact gate_of_copies e' i v g r he' x

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
