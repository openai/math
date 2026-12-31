module

public import OAI.NumberTheory.Langlands.LatticeModifications.Haunt
public import OAI.NumberTheory.Langlands.LatticeModifications.Keel
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints

/-!
Constancy of dormant WB pier. For an MF frame g satisfying the lattice
relation with Frobenius at dormant indices, compare to one evaluation.
D := g(base)⁻¹ g(z) satisfies D = L(base) F(D) R(z), with error
factors L,R in WB on dormant indices, uniformly bounded. Hence
distance to WB has a gap by Frobenius amplification (`Haunt`).
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Haunt

open AlgebraicGeometry.Langlands

variable {n : ℕ} {E : Type}

section

variable {U R : Type} [CommRing U] [CommRing R] [Algebra U R]

private lemma sub {x y : Gauge n E R} {e : E}
    (h : (Coset.mk U x).pier e = (Coset.mk U y).pier e) (i j) :
    ((x⁻¹*y) e).val i j ∈ Set.range (algebraMap U R) := by
  rw [Coset.pier_mk,Coset.pier_mk] at h
  obtain ⟨u,hu⟩ := Coset.mk_eq_mk.mp h
  have key : x e * Gauge.map (algebraMap U R) u () = y e := congrFun hu ()
  refine ⟨(u ()).val i j, ?_⟩
  rw [Pi.mul_apply,Pi.inv_apply, ← key, inv_mul_cancel_left]
  rfl

private lemma pier {x y : Gauge n E R} {e : E} (inj : Function.Injective (algebraMap U R))
    (h : ∀ i j, ((x⁻¹*y) e).val i j ∈ Set.range (algebraMap U R))
    (h' : ∀ i j, ((y⁻¹*x) e).val i j ∈ Set.range (algebraMap U R)) :
    (Coset.mk U x).pier e = (Coset.mk U y).pier e := by
  let f := (algebraMap U R).mapMatrix (m := Fin n)
  have hf : Function.Injective f := by
    intro m m' he
    ext i j
    exact inj (congrArg (fun z ↦ z i j) he)
  choose a ha using h
  choose b hb using h'
  have aa : f (Matrix.of a) = ((x e)⁻¹*y e).val := Matrix.ext ha
  have bb : f (Matrix.of b) = ((y e)⁻¹*x e).val := Matrix.ext hb
  have ab : Matrix.of a * Matrix.of b = 1 := hf (by
    rw [map_mul,aa,bb, ← Units.val_mul,mul_assoc,mul_inv_cancel_left,inv_mul_cancel,map_one]
    rfl)
  have ba : Matrix.of b * Matrix.of a = 1 := hf (by
    rw [map_mul,bb,aa, ← Units.val_mul,mul_assoc,mul_inv_cancel_left,inv_mul_cancel,map_one]
    rfl)
  rw [Coset.pier_mk,Coset.pier_mk,Coset.mk_eq_mk]
  refine ⟨fun _ ↦ ⟨_,_,ab,ba⟩, ?_⟩
  funext j
  rw [Pi.mul_apply, ← eq_inv_mul_iff_mul_eq]
  exact Units.ext aa

end

open _root_.OAI.NumberTheory.Langlands.Witt
open scoped Witt.Bounded.SupNorm

variable {p : ℕ} [Fact p.Prime] {K A : Type}
  [NontriviallyNormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

local notation "B" => WB p K
local notation "M" => MF p K

local notation "f[" π "]" => Gauge.shiftMap π MF.frob.toRingHom

private lemma step {π : Equiv.Perm E} {x y : Gauge n E M} {e : E} {a C : ℝ}
    (ha : 0 < a) (hC : 0 < C)
    (hx : (Coset.mk B (f[π] x)).pier e = (Coset.mk B x).pier e)
    (hy : (Coset.mk B (f[π] y)).pier e = (Coset.mk B y).pier e)
    (bx : ∀ i j, ‖((x⁻¹ * f[π] x) e).val i j‖ ≤ C)
    (by' : ∀ i j, ‖(((f[π] y)⁻¹ * y) e).val i j‖ ≤ C)
    (h : ∀ i j, Near a (((x⁻¹*y) (π.symm e)).val i j)) (i j) :
    Near (C*C*a^p) (((x⁻¹*y) e).val i j) := by
  have eqn : x⁻¹*y =
      (x⁻¹ * f[π] x) * (f[π] (x⁻¹*y) * ((f[π] y)⁻¹ * y)) := by
    rw [map_mul,map_inv]
    simp [mul_assoc]
  rw [mul_assoc, eqn, Pi.mul_apply, Units.val_mul, Matrix.mul_apply]
  refine Near.sum (by positivity) (fun k ↦ Near.scale ?_ (sub hx.symm i k) (bx i k)) _
  rw [Pi.mul_apply, Units.val_mul, Matrix.mul_apply]
  refine Near.sum (by positivity) (fun l ↦ ?_) _
  rw [mul_comm (G := M)]
  exact Near.scale (Near.frob (h k l)) (sub hy l j) (by' l j)

variable [CompleteSpace K] [IsAlgClosed K]
  [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid K A] [Nontrivial A]

local notation "N" => MF p (Ban K A)
local notation "Z" => A →ₐ[K] K

local notation "v[" z "]" => Gauge.map (merEval p z)

private lemma spin (π : Equiv.Perm E) (z : Z) (g : Gauge n E N) :
    v[z] (f[π] g) = f[π] (v[z] g) := by
  funext e
  apply Units.ext
  ext i j
  exact MF.map_frob _ _ ((g (π.symm e)).val i j)

private lemma divide (x : Gauge n E M) (g : Gauge n E N) (e : E) (i j)
    {a b : ℝ} (ha : 0 < a) (lt : a < b) :
    Divides Berk.pt
      (fun z ↦ Near a (((x⁻¹ * v[z] g) e).val i j))
      (fun z ↦ Near b (((x⁻¹ * v[z] g) e).val i j)) := by
  let d : Gauge n E N := Gauge.map Hiss.static (x⁻¹) * g
  have aux (z : Z) : x⁻¹ * v[z] g = v[z] d := by
    unfold d
    rw [map_mul]
    congr 1
    funext e
    apply Units.ext
    ext i j
    exact (Hiss.eval_static z _).symm
  simp_rw [aux]
  exact Near.divides ((d e).val i j) ha lt

variable [Finite E]

private lemma bound (x : Gauge n E N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Z) e i j, ‖(v[z] x e).val i j‖ ≤ C := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun u : E × Fin n × Fin n ↦
    ‖(x u.1).val u.2.1 u.2.2‖)).bddAbove
  refine ⟨max 1 b, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun z e i j ↦ ?_⟩
  change ‖merEval p z ((x e).val i j)‖ ≤ _
  exact (MF.norm_map_le ..).trans ((hb ⟨(e,i,j),rfl⟩).trans (le_max_right ..))

variable [PreconnectedSpace (Berk A)]

lemma frame (π : Equiv.Perm E) (D : E → Prop) (stable : ∀ e, D e → D (π.symm e))
    (g : Gauge n E N)
    (rel : ∀ z e, D e →
      (Coset.mk B (f[π] (v[z] g))).pier e = (Coset.mk B (v[z] g)).pier e)
    (z₀ z₁ : Z) (e : E) (he : D e) :
    (Coset.mk B (v[z₀] g)).pier e = (Coset.mk B (v[z₁] g)).pier e := by
  obtain ⟨C₁,h₁,b₁⟩ := bound (g⁻¹ * f[π] g)
  obtain ⟨C₂,_,b₂⟩ := bound ((f[π] g)⁻¹ * g)
  simp_rw [map_mul,map_inv,spin] at b₁ b₂
  have hm : 0 < max C₁ C₂ := h₁.trans_le (le_max_left ..)
  suffices aux : ∀ (s t : Z) i j, (((v[s] g)⁻¹ * v[t] g) e).val i j ∈ Set.range MF.ofWB from
    pier MF.ofWB_injective (aux z₀ z₁) (aux z₁ z₀)
  intro s t i j
  apply Near.mem
  intro r hr
  let P := fun a z ↦ ∀ h, D h → ∀ i j, Near a ((((v[s] g)⁻¹ * v[z] g) h).val i j)
  refine contraction Berk.denseRange_pt P (fun hab _ h d hd k l ↦ (h d hd k l).mono hab) ?_ ?_
    (mul_pos hm hm) (Fact.out (p := p.Prime)).two_le ?_ hr t e he i j
  · intro a b ha lt
    exact Divides.all fun d ↦ Divides.all fun _ ↦ Divides.all fun k ↦ Divides.all fun l ↦
      divide _ g d k l ha lt
  · intro a ha
    refine ⟨s,fun d _ k l ↦ Near.of_mem ha.le ?_⟩
    rw [inv_mul_cancel]
    change (1 : Matrix (Fin n) _ M) k l ∈ _
    rw [Matrix.one_apply]
    split
    · exact ⟨1,map_one _⟩
    · exact ⟨0,map_zero _⟩
  · intro a ha z h d hd k l
    exact step ha hm (rel s d hd) (rel z d hd)
      (fun i j ↦ (b₁ s d i j).trans (le_max_left ..))
      (fun i j ↦ (b₂ z d i j).trans (le_max_right ..))
      (h _ (stable d hd)) k l

end OAI.NumberTheory.Langlands.LatticeModifications.Haunt
