module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Prism

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto
open scoped Matrix

variable {R S : Type} [CommRing R] [CommRing S]

variable {i : S →+* R} {σ : R →+* R} {n : ℕ}

/-- Formal properties of a cyclic extension used for orbital algebra. -/
structure Sail (i : S →+* R) (σ : R →+* R) (n : ℕ) : Prop where
  inj : Function.Injective i
  fixed : ∀ x, σ x = x ↔ ∃ y, i y = x
  period : ∀ x, σ^[n] x = x
  free : ∃ u, ∀ j, 0 < j → j < n → IsUnit (u - σ^[j] u)
  pos : 0 < n
  prism : Prism R

open Polynomial

private theorem matrix_sample (r : Prism R) (n : ℕ) (M : ℕ → Pane R) (P : ℕ → R[X]) (u : R)
    (h : IsUnit (∑ j ∈ Finset.range n, (P j).eval u • M j)) :
    ∃ t : ℕ, IsUnit (∑ j ∈ Finset.range n, (P j).eval (t : R) • M j) := by
  let B := ∑ j ∈ Finset.range n, P j • C.mapMatrix (M j)
  have e (t : R) :
      IsUnit (B.det.eval t) ↔ IsUnit (∑ j ∈ Finset.range n, (P j).eval t • M j) := by
    change IsUnit (evalRingHom t B.det) ↔ _
    rw [RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det]
    apply iff_of_eq; congr 1
    unfold B
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext; simp [RingHom.mapMatrix_apply]
  obtain ⟨t,ht⟩ := r.sample B.det fun _ _ _ f v => (((e u).mpr h).map f).ne_zero (v u)
  exact ⟨t, (e _).mp ht⟩

namespace Sail

variable (s : Sail i σ n)
include s

private theorem averageUnit (M : ℕ → Pane R) (hu : IsUnit (M 0)) :
    ∃ x : R, IsUnit (∑ j ∈ Finset.range n, σ^[j] x • M j) := by
  obtain ⟨u,h⟩ := s.free
  let P (j : ℕ) := ∏ k ∈ Finset.Ioo 0 n, (X - C (σ^[j] (σ^[k] u)))
  have ev (j : ℕ) (x) :
      (P j).eval x = ∏ k ∈ Finset.Ioo 0 n, (x - σ^[j] (σ^[k] u)) := by simp [P,eval_prod]
  have unit : IsUnit ((P 0).eval u) := by
    rw [ev]
    exact Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one fun k hk =>
      h k (Finset.mem_Ioo.mp hk).1 (Finset.mem_Ioo.mp hk).2
  have v : IsUnit (∑ j ∈ Finset.range n, (P j).eval u • M j) := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr s.pos)]
    · rw [Algebra.smul_def]; exact (unit.map _).mul hu
    intro j hj hn
    rw [Finset.mem_range] at hj
    rw [ev, Finset.prod_eq_zero (i := n-j) (Finset.mem_Ioo.mpr (by omega)),zero_smul]
    rw [← Function.iterate_add_apply,Nat.add_sub_of_le hj.le,s.period,sub_self]
  obtain ⟨t,ht⟩ := matrix_sample s.prism n M P u v
  have e (j) : σ^[j] ((P 0).eval (t : R)) = (P j).eval (t : R) := by
    rw [ev, ev]
    change (σ ^ j) _ = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_sub,map_natCast]; rfl
  exact ⟨(P 0).eval (t : R), by simp_rw [e]; exact ht⟩

/-- Matrix Hilbert-90 trick. -/
theorem hilbert {x y : GL2 R}
    (h : bfold (GL2.map σ) n x = bfold (GL2.map σ) n y) :
    ∃ g, g⁻¹ * x * GL2.map σ g = y := by
  let c (j) := bfold (GL2.map σ) j x * (bfold (GL2.map σ) j y)⁻¹
  have step (j) : x * GL2.map σ (c j) = c (j+1) * y := by
    simp [c,bfold_succ',bfold_map_self,mul_assoc]
  let M (j) := GL2.mat (c j)
  obtain ⟨z,hz⟩ := s.averageUnit M ((Group.isUnit _).map GL2.mat)
  let B (j) := σ^[j] z • M j
  have shift (j) : GL2.mat x * σ.mapMatrix (B j) = B (j+1) * GL2.mat y := by
    have e : σ.mapMatrix (B j) = σ^[j+1] z • GL2.mat (GL2.map σ (c j)) := by
      rw [Function.iterate_succ_apply', GL2.mat_map]
      ext; simp [RingHom.mapMatrix_apply, B,M]
    rw [e,mul_smul_comm,← map_mul, step, map_mul, ← smul_mul_assoc]
  have loop : B n = B 0 := by simp [B,M,c,h,bfold_zero,s.period,-map_mul]
  have sum : ∑ j ∈ Finset.range n, B (j+1) = ∑ j ∈ Finset.range n, B j := by
    apply add_right_cancel (b := B 0)
    rw [← Finset.sum_range_succ', Finset.sum_range_succ, loop]
  use GL2.ofGL hz.unit
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  apply GL2.mat_injective
  rw [map_mul,map_mul,GL2.mat_map,GL2.mat_ofGL]
  change GL2.mat x * σ.mapMatrix (∑ j ∈ Finset.range n, B j) =
    (∑ j ∈ Finset.range n, B j) * GL2.mat y
  rw [map_sum,Finset.mul_sum]
  simp_rw [shift]
  rw [← Finset.sum_mul,sum]

theorem base (x) : σ (i x) = i x := (s.fixed _).mpr ⟨_,rfl⟩

theorem baseGL (x) : GL2.map σ (GL2.map i x) = GL2.map i x := by
  ext <;> simp [s.base]

theorem unit {x} (h : IsUnit (i x)) : IsUnit x := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
  have e : σ b = b := h.mul_right_inj.mp (by
    rw [hb, ← s.base, ← map_mul, hb, map_one])
  obtain ⟨y,rfl⟩ := (s.fixed _).mp e
  exact isUnit_iff_exists_inv.mpr ⟨y,s.inj (by rw [map_mul,hb,map_one])⟩

theorem fixedGL {x} (h : GL2.map σ x = x) : ∃ y, GL2.map i y = x := by
  obtain ⟨a,ha⟩ := (s.fixed x.a).mp (congrArg GL2.a h)
  obtain ⟨b,hb⟩ := (s.fixed x.b).mp (congrArg GL2.b h)
  obtain ⟨c,hc⟩ := (s.fixed x.c).mp (congrArg GL2.c h)
  obtain ⟨d,hd⟩ := (s.fixed x.d).mp (congrArg GL2.d h)
  exact ⟨⟨a,b,c,d,s.unit (by simpa [ha,hb,hc,hd] using x.unit)⟩,
    GL2.ext ha hb hc hd⟩

end Sail

section

variable (σ)

/-- Twisted conjugation. -/
def whirl (δ g : GL2 R) : GL2 R := g⁻¹ * δ * GL2.map σ g

theorem whirl_one (δ) : whirl σ δ 1 = δ := by simp [whirl]

theorem whirl_mul (δ x y) : whirl σ δ (x*y) = whirl σ (whirl σ δ x) y := by
  simp [whirl,mul_assoc]

theorem whirl_map {τ : S →+* S} (j : R →+* S) (h : ∀ x, j (σ x) = τ (j x)) (δ g) :
    GL2.map j (whirl σ δ g) = whirl τ (GL2.map j δ) (GL2.map j g) := by
  have : GL2.map j (GL2.map σ g) = GL2.map τ (GL2.map j g) := by ext <;> simp [h]
  rw [whirl,whirl,map_mul,map_mul,map_inv,this]

@[fun_prop]
theorem continuous_whirl [TopologicalSpace R] [IsTopologicalRing R] (h : Continuous σ) (δ) :
    Continuous (whirl σ δ) :=
  (continuous_inv.mul continuous_const).mul (GL2.continuous_map h)

end

namespace Sail

variable (s : Sail i σ n)
include s

theorem center (p : Reed S) {y}
    (h : traceDet (bfold (GL2.map σ) n y) = traceDet (GL2.map i p.mat)) :
    ∃ g, bfold (GL2.map σ) n (whirl σ y g) = GL2.map i p.mat := by
  rw [p.map_mat] at h ⊢
  obtain ⟨g,hg⟩ := s.prism.cyclic _ _ h
  exact ⟨g, by rw [whirl,bfold_action,iterate_glmap_fixed σ s.period,hg]⟩

variable {p : Reed S} {δ} (hδ : bfold (GL2.map σ) n δ = GL2.map i p.mat)
include hδ

theorem fiber (y) :
    traceDet (bfold (GL2.map σ) n y) = traceDet (GL2.map i p.mat) ↔ ∃ g, whirl σ δ g = y := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := s.center _ h
    obtain ⟨b,hb⟩ := s.hilbert (hδ.trans hg.symm)
    change whirl σ δ b = _ at hb
    exact ⟨b * g⁻¹, by rw [whirl_mul,hb,← whirl_mul,mul_inv_cancel,whirl_one]⟩
  · rintro ⟨g,rfl⟩
    rw [whirl,bfold_traceDet_action σ s.period,hδ]

theorem comm : Commute δ (GL2.map i p.mat) := by
  simpa only [hδ,s.baseGL,iterate_glmap_fixed σ s.period] using! bfold_rotate (GL2.map σ) n δ

theorem comm' {x} (h : Commute x (GL2.map i p.mat)) : Commute δ x := by
  have hx := s.comm hδ
  rw [p.map_mat] at hx h
  exact (p.map i).commute hx h

theorem fixed_whirl (x) : whirl σ δ x = δ ↔ ∃ t, p.inc i t = x := by
  rw [whirl,mul_assoc,inv_mul_eq_iff_eq_mul]
  constructor
  · intro h
    have cm : Commute x (GL2.map i p.mat) := by
      simpa only [hδ,iterate_glmap_fixed σ s.period] using! bfold_intertwine (GL2.map σ) h.symm n
    obtain ⟨t,rfl⟩ := s.fixedGL (mul_left_cancel (h.trans (s.comm' hδ cm).eq.symm))
    have ht : Commute t p.mat := GL2.map_injective _ s.inj (by rw [map_mul,map_mul,cm.eq])
    exact ⟨⟨t,ht⟩,rfl⟩
  · rintro ⟨t,rfl⟩
    rw [show p.inc i t = GL2.map i t from rfl, s.baseGL]
    exact s.comm' hδ ((p.mem.mp t.2).map _)

theorem stabilizer (x y) : whirl σ δ x = whirl σ δ y ↔ ∃ t, p.inc i t * x = y := by
  constructor
  · intro h
    have f : whirl σ δ (y*x⁻¹) = δ := by rw [whirl_mul, ← h, ← whirl_mul,mul_inv_cancel,whirl_one]
    obtain ⟨t,e⟩ := (s.fixed_whirl hδ _).mp f
    exact ⟨t,by rw [e, inv_mul_cancel_right]⟩
  · rintro ⟨t,rfl⟩
    rw [whirl_mul,(s.fixed_whirl hδ _).mpr ⟨t,rfl⟩]

theorem radial (t : p.torus) (k) :
    bfold (GL2.map σ) n (p.inc i t ^ k * δ) = GL2.map i ((t : GL2 S) ^ (k*n) * p.mat) := by
  let b := p.inc i t ^ k
  have c (m : ℕ) : δ * GL2.map σ (b^m) = b^m * δ := by
    rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc]
    exact (s.fixed_whirl hδ _).mpr ⟨(t^k)^m, by rw [map_pow,map_pow]⟩
  have f (m : ℕ) : bfold (GL2.map σ) m (b*δ) = b^m * bfold (GL2.map σ) m δ := by
    induction m with
    | zero => simp [bfold_zero]
    | succ m ih =>
      rw [bfold_succ', bfold_succ', bfold_map_self, bfold_map_self, ih, map_mul, pow_succ']
      simp only [← mul_assoc]
      rw [mul_assoc b δ, c, ← mul_assoc]
  rw [f,hδ,map_mul,pow_mul,map_pow,map_pow]; rfl

end Sail

end OAI.NumberTheory.RankCircuits.LT.Geo
