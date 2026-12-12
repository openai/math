module

public import OAI.NumberTheory.Transcendence.Compiler.Spec
import OAI.NumberTheory.Transcendence.Compiler.Slots.Packing

/-!
# Permanent idle copies

Lift a Sensor game on *inflated* gates to a game on ordinary gates,
identifying a gate with that gate carrying an extra idle wire (i.e.,
stacked copies). Rank tolerance scales accordingly. This allows a
permanent catalyst of idle copies throughout all good-node and
terminal-node tests, invisible in the interface. Useful because a
packing grid in a terminal node may be bootstrapped out of such copies
without changing the precision hypotheses.

We also prove that to contradict the good-node condition for the inflated
gate it suffices to reach a target defined without these copies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Idle

open Tensor.Sensor MatrixApprox
open scoped Kronecker

variable (D : Type) [Fintype D] [DecidableEq D]
variable {p q : Ports} {K K' : Type} {L cost : ℝ}

abbrev ports (p : Ports) : Ports where
  A := D × p.A
  C := D × p.C
  W := p.W
  B := p.B

def inflate [Zero K] (M : Gate p K) : Gate (ports D p) K :=
  stack (fun _ : D => M)

theorem add [AddMonoid K] (M N : Gate p K) :
    inflate D (M + N) = inflate D M + inflate D N := by
  ext cb aw
  simp only [inflate, ports, stack_apply, Matrix.add_apply]
  split
  · rfl
  · rw [add_zero]

theorem sub [AddGroup K] (M N : Gate p K) :
    inflate D (M - N) = inflate D M - inflate D N :=
  eq_sub_of_add_eq (by rw [← add, sub_add_cancel])

theorem map [Semiring K] [Semiring K'] (M : Gate p K) (f : K →+* K') :
    inflate D (p := p) (M.map f) = (inflate D M).map f :=
  (map_stack f (map_zero f) (fun _ : D => M)).symm

theorem lowRank [Field K] {M : Gate p K} {r : ℝ} (h : LowRank r M) :
    LowRank (Fintype.card D * r) (inflate D M) := by
  simpa [inflate] using LowRank.stack (fun _ : D => h)

theorem small [NormedField K] {M : Gate p K} {r : ℝ} (h : MatSmall r M) :
    MatSmall r (inflate D M) :=
  MatSmall.stack (fun _ : D => h)

def restr [Zero K] (g : Restr p q K) : Restr (ports D p) (ports D q) K where
  a := stackWire (fun _ => g.a)
  c := stackWire (fun _ => g.c)
  b := g.b
  w := g.w

omit [Fintype D] in
theorem stack_kron {C C' B B' : Type} [Semiring K]
    (a : D → Matrix C' C K) (b : Matrix B' B K) :
    stack (fun i => a i ⊗ₖ b) = (stackWire a) ⊗ₖ b := by
  ext cb aw
  simp [stack_apply, stackWire_apply, ite_mul]

theorem act [Semiring K] (g : Restr p q K) (M : Gate p K) :
    inflate D (g.act M) = (restr D g).act (inflate D M) := by
  simp only [inflate, Restr.act, restr, ports, Matrix.kronecker]
  rw [stack_mul _ _, stack_mul _ _, stack_kron D (fun _ => g.c),
    stack_kron D (fun _ => g.a)]

open MvPolynomial in
theorem mem_zcl [Field K] {S : Set (Gate (ports D p) K)} {M : Gate p K}
    (h : M.asFn ∈ zcl (Gate.asFn '' {A | inflate D A ∈ S})) :
    (inflate D M).asFn ∈ zcl (Gate.asFn '' S) := by
  let indet : Gate p (MvPolynomial p.Index K) := Matrix.of fun i j => X (i,j)
  have he (A : Gate p K) :
      (fun i => eval A.asFn ((inflate D indet).asFn i)) = (inflate D A).asFn := by
    have eq : indet.map (eval A.asFn) = A := Matrix.ext fun _ _ => eval_X _
    change Gate.asFn ((inflate D indet).map (eval A.asFn)) = _
    rw [← map, eq]
  rw [← he]
  apply mapsTo_zcl_of_polynomial _ _ h
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨_, hA, (he A).symm⟩

def game (G : Game L cost) : Game L cost where
  defeated t r M := G.defeated t (Fintype.card D * r) (inflate D M)
  mono ht hr := G.mono ht (mul_le_mul_of_nonneg_left hr (by positivity))
  restrict g h := by
    rw [act]
    exact G.restrict _ h
  add_rank h hl := by
    rw [add]
    refine G.add_rank ?_ (lowRank D hl)
    rwa [← mul_add]
  map_iff φ := by
    intros
    rw [map]
    exact G.map_iff _
  of_mem_zcl h := G.of_mem_zcl (mem_zcl D h)
  step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost hheight hstep :=
    G.step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost
      (fun v => by rw [← map]; exact small D (hheight v))
      (by
        intro v hv
        obtain ⟨N,hN,hm⟩ := hstep v hv
        exact ⟨_, hN, by rw [← map, ← sub]; exact small D hm⟩)

theorem defeated (G : Game L cost) {t r : ℝ} [Field K] [CharZero K] (M : Gate p K) :
    (game D G).defeated t r M ↔ G.defeated t (Fintype.card D * r) (inflate D M) := Iff.rfl

abbrev target (s : Target) : Target := { s with I := D × s.I, finI := inferInstance }

def split (s : Target) : (target D s).ports.A ≃ D × s.ports.A :=
  Equiv.prodAssoc D s.I _

theorem split_ideal (s : Target) [Zero K] [One K] :
    (target D s).ideal K = (inflate D (s.ideal K)).submatrix
      (Prod.map (split D s) id) (Prod.map (split D s) id) := by
  ext ⟨⟨⟨d',i'⟩,w',y'⟩,z,h'⟩ ⟨⟨⟨d,i⟩,w,h⟩,x,y⟩
  simp only [Target.ideal, target, ports, Target.ports, Matrix.of_apply, inflate,
    Matrix.submatrix_apply, stack_apply, Prod.map, split, Equiv.prodAssoc_apply, id_eq]
  split_ifs with h₁ h₂ h₃ h₂ h₃ <;> try rfl
  · cases h₁; exact (h₃ rfl).elim
  · cases h₁; exact (h₂ rfl).elim
  · cases h₃; cases h₂; exact (h₁ rfl).elim

theorem good {s : Target} (G : Defender (target D s)) {M : Gate s.ports ℂ}
    (h : (game D G.toGame).defeated 0 0 M)
    (he : MatSmall (-(s.R ^ 100 * s.L)) (M - s.ideal ℂ)) : False := by
  let f := Prod.map (split D s) (@id s.ports.B)
  let g := Prod.map (split D s) (@id s.ports.W)
  apply G.good (M := (inflate D M).submatrix f g)
  · rw [defeated, mul_zero] at h
    exact Game.lost.submatrix h (split D s) id (split D s) id
  · have e := small D he
    rw [sub] at e
    rw [split_ideal]
    exact fun i j => e (f i) (g j)

end Idle

end OAI.NumberTheory.Transcendence.Compiler
