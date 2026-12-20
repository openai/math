module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Sail
public import OAI.NumberTheory.RankCircuits.LT.Geo.Drift

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto
open scoped Matrix

variable {R S : Type} [CommRing R] [CommRing S]

variable (σ : R →+* R) (δ : GL2 R)

def bend : Pane R →+* Pane R where
  toFun x := GL2.mat δ * σ.mapMatrix x * GL2.mat δ⁻¹
  map_zero' := by simp
  map_one' := by rw [map_one, mul_one, ← map_mul, mul_inv_cancel, map_one]
  map_add' := by intros; rw [map_add, mul_add, add_mul]
  map_mul' x y := by
    have e : GL2.mat δ⁻¹ * GL2.mat δ = 1 := by rw [← map_mul, inv_mul_cancel,map_one]
    rw [map_mul]; simp only [mul_assoc]
    rw [← mul_assoc (GL2.mat δ⁻¹) (GL2.mat δ),e,one_mul]

theorem bend_apply (x) : bend σ δ x = GL2.mat δ * σ.mapMatrix x * GL2.mat δ⁻¹ := rfl

theorem bend_mat (g) :
    bend σ δ (GL2.mat g) = GL2.mat (δ * GL2.map σ g * δ⁻¹) := by
  rw [bend_apply,map_mul,map_mul,GL2.mat_map]; rfl

theorem trace_bend (x) : (bend σ δ x).trace = σ x.trace := by
  rw [bend_apply,Matrix.trace_mul_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  simp [Matrix.trace,RingHom.mapMatrix_apply]

theorem bend_fixed (g) : bend σ δ (GL2.mat g) = GL2.mat g ↔ whirl σ δ g = δ := by
  rw [bend_mat, GL2.mat_injective.eq_iff, mul_inv_eq_iff_eq_mul, whirl,mul_assoc g⁻¹,
    inv_mul_eq_iff_eq_mul]

theorem map_bend {τ : S →+* S} (j : R →+* S) (h : ∀ x, j (σ x) = τ (j x)) (x) :
    j.mapMatrix (bend σ δ x) = bend τ (GL2.map j δ) (j.mapMatrix x) := by
  have e : j.mapMatrix (σ.mapMatrix x) = τ.mapMatrix (j.mapMatrix x) := by
    ext; exact h _
  rw [bend_apply,bend_apply,map_mul,map_mul,e, ← map_inv, GL2.mat_map, GL2.mat_map]
  rfl

variable {σ δ} {i : S →+* R} {n : ℕ}

namespace Sail

variable (s : Sail i σ n)
include s

private theorem trace_zero (x y : Pane R)
    (hx : bend σ δ x = x) (hy : bend σ δ y - y = x) : x.trace = 0 := by
  have fx : σ x.trace = x.trace := by rw [← trace_bend σ δ, hx]
  have recu : σ y.trace = y.trace + x.trace := by
    rw [← hy,Matrix.trace_sub,trace_bend]; abel
  have iter (m : ℕ) : σ^[m] y.trace = y.trace + m • x.trace := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',ih,map_add,map_nsmul,fx,recu,succ_nsmul']
      abel
  apply (s.prism.unitNat s.pos).mul_right_inj.mp
  simpa [nsmul_eq_mul] using add_left_cancel
    ((iter n).symm.trans ((s.period _).trans (add_zero _).symm))

variable {p : Reed S} (hδ : bfold (GL2.map σ) n δ = GL2.map i p.mat)
include hδ

private theorem comm_fixed {x : Pane R} (hx : bend σ δ x = x) :
    Commute x (GL2.mat (GL2.map i p.mat)) := by
  have h : x * GL2.mat δ = GL2.mat δ * σ.mapMatrix x := calc
    _ = bend σ δ x * GL2.mat δ := by rw [hx]
    _ = _ := by rw [bend_apply,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  have e : bfold σ.mapMatrix n (GL2.mat δ) = GL2.mat (GL2.map i p.mat) := by
    rw [← hδ]
    symm
    exact map_bfold GL2.mat (fun _ => GL2.mat_map ..) n δ
  have f (m : ℕ) (a b) : (σ.mapMatrix)^[m] x a b = σ^[m] (x a b) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply', ← ih]; rfl
  have fx : (σ.mapMatrix)^[n] x = x := by ext; rw [f,s.period]
  simpa only [e,fx] using! bfold_intertwine σ.mapMatrix h n

theorem bend_stable (x y : Pane R) (hx : bend σ δ x = x) (hy : bend σ δ y - y = x) :
    x = 0 := by
  let b := GL2.mat (GL2.map i p.mat)
  have fb : bend σ δ b = b :=
    (bend_fixed ..).mpr ((s.fixed_whirl hδ _).mpr ⟨⟨_,p.mem.mpr (Commute.refl p.mat)⟩,rfl⟩)
  have ht : (x * b).trace = 0 :=
    s.trace_zero (δ := δ) _ (y * b) (by rw [map_mul,hx,fb])
      (by rw [map_mul,fb,← sub_mul,hy])
  apply (p.map i).zero_of_trace
  · rw [← p.map_mat]
    exact s.comm_fixed hδ hx
  · exact s.trace_zero _ _ hx hy
  · rw [← p.map_mat]; exact ht

def drift (K : Type) [Field K] [Algebra K R] (h : ∀ c, σ (algebraMap K R c) = algebraMap K R c) :
    Drift K (Pane R) where
  a := {
    bend σ δ with
    commutes' := by
      let f : R →ₐ[K] R := {σ with commutes' := h}
      intro c
      have e : σ.mapMatrix (algebraMap K (Pane R) c) = _ := f.mapMatrix.commutes c
      change bend σ δ _ = _
      rw [bend_apply,e, ← Algebra.commutes, mul_assoc, ← map_mul,mul_inv_cancel,map_one,mul_one]
  }
  stable := s.bend_stable hδ

end Sail

end OAI.NumberTheory.RankCircuits.LT.Geo
