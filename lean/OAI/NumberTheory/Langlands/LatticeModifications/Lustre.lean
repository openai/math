module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Fence
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage

/-! # The depth gauges used for clearance -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Filter Topology Wall

structure Lustre (A : Type) [CommRing A] where
  n : A → ℝ
  nonneg (x) : 0 ≤ n x
  le_one (x) : n x ≤ 1
  zero : n 0 = 0
  one : n 1 = 1
  mul (x y) : n (x * y) = n x * n y
  add (x y) : n (x + y) ≤ max (n x) (n y)

namespace Lustre
variable {A : Type} [CommRing A] (L : Lustre A)

lemma pow (x) (j : ℕ) : L.n (x ^ j) = L.n x ^ j := by
  induction j <;> simp_all [pow_succ,L.mul,L.one]

def deep (b : ℝ) : Ideal A where
  carrier := {x | L.n x < Real.exp (-b)}
  zero_mem' := L.zero.trans_lt (Real.exp_pos _)
  add_mem' hx hy := (L.add ..).trans_lt (max_lt hx hy)
  smul_mem' a x hx := by
    change L.n (a*x) < _
    rw [L.mul]
    exact (mul_le_of_le_one_left (L.nonneg _) (L.le_one a)).trans_lt hx

def shade : Shade A where
  dark := L.deep
  anti _ _ h _ hx := lt_of_lt_of_le hx (Real.exp_le_exp.mpr (neg_le_neg h))
  root {n b x} hx := by
    change L.n _ < Real.exp _ at hx
    rw [L.pow, ← mul_neg, Real.exp_nat_mul] at hx
    exact lt_of_not_ge fun h => hx.not_ge (pow_le_pow_left₀ (Real.exp_pos _).le h n)

lemma dark (b : ℝ) (x) : x ∈ L.shade.dark b ↔ L.n x < Real.exp (-b) := Iff.rfl

lemma light (b : ℝ) (x) : L.shade.Light b x ↔ L.n x ≤ Real.exp (-b) := by
  constructor
  · intro h
    apply ge_of_tendsto (f := fun c => Real.exp (-c)) (x := 𝓝[<] b)
      (continuous_id'.neg.rexp.continuousWithinAt)
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact le_of_lt (h c hc)
  · intro h c hc
    exact h.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg hc))

lemma plus (x y) : L.n x ≤ max (L.n (x-y)) (L.n y) := by
  simpa using L.add (x-y) y

lemma neg_le (x) : L.n (-x) ≤ L.n x := by
  rw [← neg_one_mul,L.mul]
  exact mul_le_of_le_one_left (L.nonneg _) (L.le_one _)

lemma neg (x) : L.n (-x) = L.n x :=
  (L.neg_le x).antisymm (by simpa using L.neg_le (-x))

lemma sub_comm (x y) : L.n (x-y) = L.n (y-x) := by rw [← L.neg, neg_sub]

lemma eq_of_lt {x y} (h : L.n (x-y) < L.n y) : L.n x = L.n y := by
  have g := L.plus y x
  rw [L.sub_comm] at g
  exact le_antisymm ((L.plus x y).trans (max_le h.le le_rfl))
    ((le_max_iff.mp g).resolve_left h.not_ge)


end Lustre

namespace Shade.Tracks
variable {A : Type} [CommRing A] {L : Lustre A} {d : ℕ} {C : Cone d}
    {x y : Fin d → A} {u}
    (h : L.shade.Tracks C x y u)

include h

lemma full : L.n u = 1 := by
  obtain ⟨v,hv⟩ := h.unit
  have e : L.n (u*v) = L.n 1 := L.eq_of_lt (by simpa [L.dark,L.one] using hv)
  rw [L.mul,L.one] at e
  exact le_antisymm (L.le_one u)
    (e ▸ mul_le_of_le_one_right (L.nonneg _) (L.le_one _))

variable {m : ℕ} {t : Fin d → ℝ}

lemma err (ht : C.Level m t) (i : Fin d) (hi : i.val ≤ m)
    (hx : ∀ j, j < i → L.n (x j) ≤ Real.exp (-t j)) :
    L.n (y i - u * x i) < Real.exp (-t i) :=
  h.closer ht i hi (by simpa only [L.light])

lemma pass (ht : C.Level m t) (hx : ∀ j, L.n (x j) ≤ Real.exp (-t j)) (i) :
    L.n (y i) ≤ Real.exp (-t i) := by
  rcases lt_or_ge i.val m with hi|hi
  · refine (L.plus _ _).trans (max_le (h.err ht i hi.le (fun _ _ => hx _)).le ?_)
    rw [L.mul,h.full,one_mul]
    exact hx i
  · simpa [ht.zero hi] using L.le_one (y i)

lemma exact_val (ht : C.Level m t) (i : Fin d) (hi : i.val ≤ m)
    (hx : ∀ j, L.n (x j) ≤ Real.exp (-t j)) (e : L.n (x i) = Real.exp (-t i)) :
    L.n (y i) = Real.exp (-t i) := by
  have a : L.n (u * x i) = Real.exp (-t i) := by rw [L.mul,h.full,one_mul,e]
  rw [← a]
  exact L.eq_of_lt ((h.err ht i hi (fun _ _ => hx _)).trans_eq a.symm)

lemma lead (hu : L.n (u - 1) < 1)
    (ht : C.Level m t) (hx : ∀ j, L.n (x j) ≤ Real.exp (-t j))
    (i : Fin d) (hi : i.val ≤ m) :
    L.n (y i - x i) < Real.exp (-t i) := by
  rw [show y i - x i = (y i - u * x i) + (u - 1) * x i by ring]
  refine (L.add ..).trans_lt (max_lt (h.err ht i hi fun _ _ => hx _) ?_)
  rw [L.mul]
  exact ((mul_le_mul_of_nonneg_left (hx i) (L.nonneg _))).trans_lt
    (mul_lt_of_lt_one_left (Real.exp_pos _) hu)

end Shade.Tracks
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open Filter Topology Sampling

variable {G : Ground} {I : Type} {Δ : UFrame I} {F : FieldOver G}

def FieldOver.lustre (F : FieldOver G) : Lustre (unitBall F.K) where
  n x := ‖(x : F.K)‖
  zero := norm_zero
  one := norm_one
  mul _ _ := norm_mul ..
  add _ _ := IsUltrametricDist.norm_add_le_max ..
  nonneg _ := norm_nonneg _
  le_one x := x.property

namespace TwoStage
variable (P : TwoStage F Δ)

def shine (x : P.W) := limUnder Δ.f (fun i => ‖(P.generic x).rep i‖)

lemma shine_lim {x : P.W} {a : I → F.K} (e : P.generic x = Δ.cls a) :
    Tendsto (fun i => ‖a i‖) Δ.f (𝓝 (P.shine x)) := by
  have h : F.soft Δ (P.generic x) := (P.gen_mem _).mp ⟨_,rfl⟩
  rw [e,F.soft_cls] at h
  have hg : ∀ᶠ i in Δ.f, ‖a i‖ ∈ Set.Icc (0:ℝ) 2 :=
    (h 2 (by norm_num)).mono fun _ hi => ⟨norm_nonneg _,hi⟩
  obtain ⟨b,-,hb⟩ := isCompact_Icc.ultrafilter_le_nhds
    (Δ.ultra.map fun i => ‖a i‖) (le_principal_iff.mpr hg)
  change Tendsto (fun i => ‖a i‖) Δ.f _ at hb
  have hs : P.shine x = b :=
    (hb.congr' ((Δ.cls_eq.mp ((P.generic x).cls_rep.trans e)).mono
      fun i hi => congrArg norm hi.symm)).limUnder_eq
  rwa [hs]

def lustre : Lustre P.W where
  n := P.shine
  nonneg x := ge_of_tendsto' (P.shine_lim (P.generic x).eq_cls_rep) fun _ => norm_nonneg _
  le_one x := by
    have h := (F.soft_cls Δ _).mp ((P.gen_mem _).mp ⟨x,(P.generic x).eq_cls_rep⟩)
    exact le_of_forall_gt_imp_ge_of_dense fun b hb =>
      le_of_tendsto (P.shine_lim (P.generic x).eq_cls_rep) (h _ hb)
  zero := tendsto_nhds_unique (P.shine_lim (a := fun _ => 0) (map_zero P.generic))
    (by simp)
  one := tendsto_nhds_unique (P.shine_lim (a := fun _ => 1) (map_one P.generic))
    (by simp)
  mul x y := by
    let a := (P.generic x).rep
    let b := (P.generic y).rep
    have hx : P.generic x = Δ.cls a := (P.generic x).eq_cls_rep
    have hy : P.generic y = Δ.cls b := (P.generic y).eq_cls_rep
    refine tendsto_nhds_unique
      (P.shine_lim (a := fun i => a i * b i) (by rw [map_mul,hx,hy]; rfl)) ?_
    simpa using (P.shine_lim hx).mul (P.shine_lim hy)
  add x y := by
    let a := (P.generic x).rep
    let b := (P.generic y).rep
    have hx : P.generic x = Δ.cls a := (P.generic x).eq_cls_rep
    have hy : P.generic y = Δ.cls b := (P.generic y).eq_cls_rep
    exact le_of_tendsto_of_tendsto'
      (P.shine_lim (a := fun i => a i + b i) (by rw [map_add,hx,hy]; rfl))
      ((P.shine_lim hx).max (P.shine_lim hy)) fun _ => IsUltrametricDist.norm_add_le_max ..

lemma lustre_lim {x : P.W} {a : I → F.K} (e : P.generic x = Δ.cls a) :
    Tendsto (fun i => ‖a i‖) Δ.f (𝓝 (P.lustre.n x)) :=
  P.shine_lim e

lemma spec_zero_iff (x) : P.spec x = 0 ↔ P.lustre.n x < 1 := by
  let a := (P.generic x).rep
  have hx : P.generic x = Δ.cls a := (P.generic x).eq_cls_rep
  have h := P.lustre_lim hx
  rw [P.spec_zero,hx,F.faint_cls]
  constructor
  · rintro ⟨c,hc,hx⟩
    exact (le_of_tendsto h hx).trans_lt hc
  · intro hn
    obtain ⟨c,hx,hc⟩ := exists_between hn
    exact ⟨c,hc,h.eventually (ge_mem_nhds hx)⟩

lemma lustre_lim_coarsen {x : F.V Δ} {a : I → unitBall F.K} (e : x = Δ.cls a) :
    Tendsto (fun i => ‖a i‖) Δ.f (𝓝 (P.lustre.n (P.coarsen x))) :=
  P.lustre_lim (a := fun i => a i) (by rw [P.coarsen_eq,e]; rfl)

end TwoStage
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
