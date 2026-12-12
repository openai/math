module

public import OAI.NumberTheory.Transcendence.Compiler.Slots.Spec
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# Packing slots: stacks and coordinates

Warp estimates and stack closure for the three slot predicates:
* `CloseFrom` for bridges (also useful independent of slots)
* `Ready` for reading at the good node
* `Ends` for the terminal nodes

Stacks preserve `Ready` and `Ends` without cost (given a common kernel
at the end). This includes stacking idle copies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Compiler MatrixApprox
open Fintype (card)
open MumfordTate.L (layout)

/-! ## Warp estimates -/

section

variable {F X A C A' C' M M' : Type}

theorem Compiler.submatrix_warp [Semiring F] [Fintype A] [Fintype C]
    {A'' C'' : Type} (f : C'' → C') (g : A'' → A')
    (L : Matrix C' C F) (R : Matrix A A' F) (T : Matrix (C × M') (A × M) F) :
    (warp L R T).submatrix (Prod.map f id) (Prod.map g id) =
      warp (L.submatrix f id) (R.submatrix id g) T := rfl

theorem Compiler.warp_sub [Ring F] [Fintype A] [Fintype C]
    (L : Matrix C' C F) (R : Matrix A A' F) (T U : Matrix (C × M') (A × M) F) :
    warp L R (T - U) = warp L R T - warp L R U := by
  ext
  simp only [warp_apply, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

namespace MatrixApprox

variable {h r a b : ℝ}
  {T U : Matrix (C × M') (A × M) F} {L : Matrix C' C F} {R : Matrix A A' F}

section
variable [Fintype A] [Fintype C]

theorem MatSmall.warp [NormedField F]
    (g : MatSmall h T) (l : MatSmall a L) (m : MatSmall b R) :
    MatSmall (h + a + b + Real.log (card C) + Real.log (card A)) (warp L R T) := by
  rintro ⟨i,y⟩ ⟨j,x⟩
  change ‖cut y x (Compiler.warp L R T) i j‖ ≤ _
  rw [cut_warp]
  have : MatSmall h (cut y x T) := g.submatrix _ _
  exact ((l.mul this).mul m).mono (by linarith) i j

variable [Fintype A'] [Fintype M] [Fintype M']

theorem LowRank.warp [Field F] (g : LowRank r T) (L : Matrix C' C F) (R : Matrix A A' F) :
    LowRank r (warp L R T) := by
  classical
  rw [warp_eq_kron]
  exact (g.mul_left _).mul_right _

theorem Near.warp [NormedField F]
    (g : Near r h T U) (l : MatSmall a L) (m : MatSmall b R) :
    Near r (h + a + b + Real.log (card C) + Real.log (card A)) (warp L R T) (warp L R U) := by
  obtain ⟨X, low, small⟩ := g
  exact ⟨_, low.warp L R, by simpa only [warp_sub] using small.warp l m⟩

end

/-! ## Stack estimates -/

variable [DecidableEq X] {d : X → ℝ} {P Q : X → Matrix (C × M') (A × M) F}

theorem MatSmall.stack [NormedField F] (g : ∀ x, MatSmall h (P x)) :
    MatSmall h (stack P) :=
  (MatSmall.blockDiagonal g).submatrix _ _

variable [Fintype X] [Fintype A] [Fintype C] [Fintype M] [Fintype M']

theorem LowRank.stack [Field F] (g : ∀ x, LowRank (d x) (P x)) :
    LowRank (∑ x, d x) (stack P) :=
  (LowRank.blockDiagonal g).submatrix _ _

theorem Near.stack [NormedField F] (g : ∀ x, Near (d x) h (P x) (Q x)) :
    Near (∑ x, d x) h (stack P) (stack Q) :=
  (Near.blockDiagonal g).submatrix _ _

end MatrixApprox
end

/-! ## Approximation under warps -/

namespace Compiler.Slots

namespace CloseFrom

variable {F : Type} [NormedField F] {A C M M' A' C' A'' C'' : Type}
  [Fintype A] [Fintype M] [Fintype A'] [Fintype C']
  {T : Matrix (C × M') (A × M) F}
  {U : Matrix (C' × M') (A' × M) F}
  {V : Matrix (C'' × M') (A'' × M) F}
  {r h s k : ℝ}

theorem mono (g : CloseFrom r h T U) (hr : r ≤ s) (hk : h ≤ k) : CloseFrom s k T U := by
  obtain ⟨_,_,ne⟩ := g
  exact ⟨_,_,ne.mono hr hk⟩

theorem of_near [Fintype C] {Y : Matrix (C × M') (A × M) F}
    (g : Near r h T Y) : CloseFrom r h T Y := by
  classical
  exact ⟨1,1, by rw [warp_one]; exact g⟩

theorem of_warp {L : Matrix C C' F} {R : Matrix A' A F}
    (e : T = warp L R U) (hr : 0 ≤ r) :
    CloseFrom r h T U :=
  ⟨L, R, by rw [e]; exact (Near.refl h _).mono hr le_rfl⟩

theorem of_near_left {Y : Matrix (C × M') (A × M) F}
    (g : CloseFrom r h T U) (n : Near s k Y T) :
    CloseFrom (s+r) (max k h + 1) Y U := by
  obtain ⟨_,_,ne⟩ := g
  exact ⟨_,_,n.trans ne⟩

variable [Fintype A'']

theorem trans_exact [Fintype C''] (g : CloseFrom r h T U)
    {L : Matrix C' C'' F} {R : Matrix A'' A' F} (e : U = warp L R V) :
    CloseFrom r h T V := by
  obtain ⟨_,_,ne⟩ := g
  rw [e, warp_warp] at ne
  exact ⟨_,_,ne⟩

theorem trans_submatrix [Fintype C''] (g : CloseFrom r h T U)
    {f : C' → C''} {j : A' → A''}
    (e : U = V.submatrix (Prod.map f id) (Prod.map j id)) :
    CloseFrom r h T V := by
  classical
  exact g.trans_exact (e.trans (warp_pick V f j).symm)

theorem submatrix (g : CloseFrom r h T U) (f : C'' → C) (j : A'' → A) :
    CloseFrom r h (T.submatrix (Prod.map f id) (Prod.map j id)) U := by
  obtain ⟨L,R,ne⟩ := g
  exact ⟨L.submatrix f id, R.submatrix id j, ne.submatrix _ _⟩

variable [Fintype C] [Fintype M']

theorem warp (g : CloseFrom r h T U)
    {L : Matrix C'' C F} {R : Matrix A A'' F}
    {a b : ℝ} (l : MatSmall a L) (m : MatSmall b R) :
    CloseFrom r (h + a + b + Real.log (card C) + Real.log (card A)) (warp L R T) U := by
  obtain ⟨_,_,ne⟩ := g
  have := ne.warp l m
  rw [warp_warp] at this
  exact ⟨_,_,this⟩

theorem falters [CharZero F] {t d P c b : ℝ} {G : Tensor.Sensor.Game b c}
    (g : CloseFrom d (-P) T U) (cost : r + d ≤ s) (loss : G.lost t s U) :
    Falters G t r P T := by
  obtain ⟨L,R,ne⟩ := g
  exact (loss.warp L R).near ne cost

variable {X : Type} [Fintype X] [DecidableEq X]
  {P : X → Matrix (C × M') (A × M) F}
  {Q : X → Matrix (C' × M') (A' × M) F}

theorem stack_sum {d : X → ℝ} (g : ∀ x, CloseFrom (d x) h (P x) (Q x)) :
    CloseFrom (∑ x, d x) h (stack P) (stack Q) := by
  choose L R ne using g
  exact ⟨_,_, stack_warp L R Q ▸ Near.stack ne⟩

theorem stack (g : ∀ x, CloseFrom r h (P x) (Q x)) :
    CloseFrom (card X * r) h (stack P) (stack Q) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using stack_sum g

end CloseFrom
end Compiler.Slots

namespace Compiler

/-! ## Stack actions

`stack` applied to a kernel-indexed gate has exactly the desired
sector layout.
-/

section
variable {X Z : Type} [DecidableEq X] {B H V U Y M Y' M' : Type}

theorem Plays.stack {R : Type} [Semiring R] [Fintype V]
    {A : X → Matrix (Z × V) (Z × U) R} {x : X}
    {i j : Z} {v : V → R} {u : U → R}
    (h : Plays (A x) i v j u) :
    Plays (stack A) (x,i) v (x,j) u := by
  apply h.lift (Prod.mk x) (by intro _ _ e; exact congrArg Prod.snd e)
  · simp [stack_apply]
  · rintro ⟨y,k⟩ hy v u
    have : x ≠ y := by rintro rfl; exact hy ⟨k,rfl⟩
    simp [stack_apply, this]

theorem Reads.stack [Fintype Y'] [Fintype M']
    {A : X → Matrix (Z × Y' × M') (Z × Y × M) ℂ} {x : X}
    {y' : Y' → H →₀ ℕ} {m' : M' → B ⊕ H →₀ ℕ}
    {y : Y → H →₀ ℕ} {m : M → B ⊕ H →₀ ℕ}
    {i : Z} {w : B → ℂ}
    (h : Reads (A x) y' m' y m i w) :
    Reads (stack A) y' m' y m (x,i) w :=
  fun v b t => (h v b t).stack

theorem Expands.stack {A : X → Matrix (Z × V) (Z × U) ℂ}
    {w : X → Z → B → ℂ} {K : Kernel B V U}
    (h : ∀ x, Expands (w x) K (A x)) :
    Expands (fun z => w z.1 z.2) K (stack A) := by
  choose a r e using h
  refine ⟨fun t => stackWire (fun x => a x t), ?_, ?_⟩
  · rintro t ⟨x,i⟩ ⟨y,j⟩
    by_cases hy : x = y
    · subst y
      simpa only [stackWire_apply, ite_true] using r x t i j
    · simp [stackWire_apply, hy]
  · rintro ⟨x,i⟩ ⟨y,j⟩ v u
    by_cases hy : x = y <;> simp [stack_apply, stackWire_apply, hy, e]

variable {R : Type} [Zero R]

theorem layout_stack (A : X → Matrix (Z × Y' × M') (Z × Y × M) R) :
    layout (stack A) = (stack (fun x => layout (A x))).submatrix
      (Prod.map (Equiv.prodAssoc ..) id) (Prod.map (Equiv.prodAssoc ..) id) := by
  ext
  simp only [MumfordTate.L.layout, Matrix.submatrix_apply, stack_apply]
  rfl

theorem stack_layout (A : X → Matrix (Z × Y' × M') (Z × Y × M) R) :
    stack (fun x => layout (A x)) = (layout (stack A)).submatrix
      (Prod.map (Equiv.prodAssoc ..).symm id) (Prod.map (Equiv.prodAssoc ..).symm id) := by
  rw [layout_stack]
  rfl

end

/-! ## Slot stacks -/

namespace Slots.Scale

variable {p : Scale}

theorem rank_mul (p : Scale) (b h : ℕ) (x z : ℝ) :
    p.rank b h (x*z) = x * p.rank b h z := by
  simp only [rank, mass, div_eq_mul_inv, mul_assoc]

theorem rank_prod (p : Scale) (b h : ℕ) (X Z : Type) [Fintype X] [Fintype Z] :
    p.rank b h (card (X × Z)) = card X * p.rank b h (card Z) := by
  rw [Fintype.card_prod, Nat.cast_mul, rank_mul]

variable {X B H Z Y M Y' M' A C A' C' : Type}
  [Fintype X] [DecidableEq X] [Fintype B] [Fintype H] [Fintype Z]
  [Fintype Y] [Fintype M] [Fintype Y'] [Fintype A] [Fintype A']
  {T : Matrix (C × M') (A × M) ℂ}
  {T' : Matrix (C' × M') (A' × M) ℂ}
  {F : X → Matrix (C × M') (A × M) ℂ}

section
variable [Fintype M'] [Fintype C] [Fintype C']
  {e : p.Chart B H Y M Y' M'}
  {pick : Z → (B → ℂ) → Prop}

theorem ready_iff :
    p.Ready e pick T ↔
    ∃ U : Matrix (Z × Y' × M') (Z × Y × M) ℂ,
      CloseFrom (p.rank (card B) (card H) (card Z)) (-p.target) (layout U) T ∧
      MatSmall (p.a * p.m) (layout U) ∧
      ∀ i w, pick i w → Reads U e.y' e.x' e.y e.x i w := by
  constructor
  · rintro ⟨_,_,_,n,s,r⟩
    exact ⟨_, ⟨_,_,n.symm⟩, s, r⟩
  · rintro ⟨_,⟨_,_,n⟩,s,r⟩
    exact ⟨_,_,_,n.symm,s,r⟩

theorem Ready.mono {pick' : Z → (B → ℂ) → Prop}
    (g : p.Ready e pick T) (sub : ∀ i w, pick' i w → pick i w) :
    p.Ready e pick' T := by
  obtain ⟨_,_,_,n,s,r⟩ := g
  exact ⟨_,_,_,n,s,fun i w h => r i w (sub i w h)⟩

theorem Ready.of_warp (g : p.Ready e pick T)
    {L : Matrix C C' ℂ} {R : Matrix A' A ℂ} (eq : T = warp L R T') :
    p.Ready e pick T' := by
  obtain ⟨_,n,s,r⟩ := ready_iff.mp g
  exact ready_iff.mpr ⟨_, n.trans_exact eq, s, r⟩

theorem Ready.stack {pick : X → Z → (B → ℂ) → Prop}
    (g : ∀ x, p.Ready e (pick x) (F x)) :
    p.Ready e (fun z : X × Z => pick z.1 z.2) (stack F) := by
  choose U ne s r using fun x => ready_iff.mp (g x)
  refine ready_iff.mpr ⟨Compiler.stack U, ?_, ?_, fun i w h =>
    Reads.stack (r i.1 i.2 w h)⟩
  · rw [rank_prod, layout_stack]
    exact (CloseFrom.stack ne).submatrix _ _
  · rw [layout_stack]
    exact (MatSmall.stack s).submatrix _ _

end

variable {h : ℕ} {P Q : ℝ} {K : Kernel B (Y' × M') (Y × M)}
  {w : Z → B → ℂ}

theorem ends_iff :
    p.Ends h P K w T ↔
    ∃ U, Expands w K U ∧
      CloseFrom (p.rank (card B) h (card Z)) (-P) T (layout U) := by
  constructor
  · rintro ⟨_,_,_,a,n⟩
    exact ⟨_, a, _, _, n⟩
  · rintro ⟨_,a,_,_,n⟩
    exact ⟨_,_,_,a,n⟩

theorem Ends.mono (g : p.Ends h P K w T) (le : Q ≤ P) : p.Ends h Q K w T := by
  obtain ⟨_,_,_,a,n⟩ := g
  exact ⟨_,_,_,a,n.mono le_rfl (neg_le_neg le)⟩

theorem Ends.submatrix (g : p.Ends h P K w T) (f : C' → C) (j : A' → A) :
    p.Ends h P K w (T.submatrix (Prod.map f id) (Prod.map j id)) := by
  obtain ⟨_,a,n⟩ := ends_iff.mp g
  exact ends_iff.mpr ⟨_, a, n.submatrix f j⟩

variable [Fintype M'] [Fintype C]

theorem Ends.warp (g : p.Ends h P K w T)
    {L : Matrix C' C ℂ} {R : Matrix A A' ℂ}
    {a b : ℝ} (l : MatSmall a L) (m : MatSmall b R)
    (le : Q + a + b + Real.log (card C) + Real.log (card A) ≤ P) :
    p.Ends h Q K w (warp L R T) := by
  obtain ⟨_,e,n⟩ := ends_iff.mp g
  exact ends_iff.mpr ⟨_, e, (n.warp l m).mono le_rfl (by linarith only [le])⟩

theorem Ends.stack {w : X → Z → B → ℂ} (g : ∀ x, p.Ends h P K (w x) (F x)) :
    p.Ends h P K (fun z : X × Z => w z.1 z.2) (stack F) := by
  choose U a ne using fun x => ends_iff.mp (g x)
  refine ends_iff.mpr ⟨Compiler.stack U, Expands.stack a, ?_⟩
  rw [rank_prod]
  exact (CloseFrom.stack ne).trans_submatrix (stack_layout U)

end Slots.Scale
end Compiler

end OAI.NumberTheory.Transcendence
