module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Bright

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Filter

variable {K : Type} [Field K] [NumberField K]

lemma V.p_cofinite : Tendsto (V.p (K := K)) cofinite cofinite := by
  intro s hs
  exact ((mem_cofinite.mp hs).biUnion (fun p _ ↦ (above K p).finite_toSet)).subset
    (fun v hv ↦ Set.mem_iUnion₂.mpr ⟨v.p,hv,mem_above.mpr rfl⟩)

lemma V.above_cofinite {P : V K → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ p in cofinite, ∀ v : V K, v.p = p → P v :=
  (h.image V.p).subset (fun _ hp ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hp
    obtain ⟨v,e,n⟩ := hp
    exact ⟨v,n,e⟩)

lemma fresh {α : Type*} (t : Finset α) : ∀ᶠ a in cofinite, a ∉ t :=
  t.finite_toSet.subset (fun _ h ↦ not_not.mp h)

def rows (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :=
  (above K p).filter fun v ↦ v.f = 1

@[simp] lemma mem_rows {p : Nat.Primes} {v : V K} :
    v ∈ rows K p ↔ v.p = p ∧ v.f = 1 := by simp [rows]

def Density (P : V K → Prop) (x : ℝ) :=
  Score (fun p ↦ ∑ v ∈ rows K p, if P v then 1 else 0) x

variable {P Q R : V K → Prop} {x y z : ℝ}

lemma Density.congr (a : Density P x) (e : ∀ᶠ v in cofinite, P v ↔ Q v) :
    Density Q x :=
  Score.congr a ((V.above_cofinite e).mono fun p h ↦ Finset.sum_congr rfl
    (fun v hv ↦ by simp only [h v (mem_rows.mp hv).1]))

lemma Density.le (a : Density P x) (b : Density Q y)
    (h : ∀ᶠ v in cofinite, v.f = 1 → P v → Q v) : x ≤ y :=
  Score.le a b ((V.above_cofinite h).mono fun p hp ↦ by
    simp only [Complex.re_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    obtain ⟨e,f⟩ := mem_rows.mp hv
    specialize hp v e f
    split_ifs <;> simp; grind)

lemma Density.freq (a : Density P x) (pos : 0 < x) :
    ∃ᶠ v in cofinite, v.f = 1 ∧ P v := by
  refine fun h ↦ Score.freq a pos ((V.above_cofinite h).mono fun p hp nz ↦ nz ?_)
  exact Finset.sum_eq_zero fun v hv ↦ ite_eq_right (fun pv ↦ hp v
    (mem_rows.mp hv).1 ⟨(mem_rows.mp hv).2,pv⟩)

lemma Density.inter (a : Density P x) (b : Density Q y) (c : Density R z)
    (hp : ∀ᶠ v in cofinite, P v → R v) (hq : ∀ᶠ v in cofinite, Q v → R v)
    (lt : z < x+y) : ∃ᶠ v in cofinite, v.f = 1 ∧ P v ∧ Q v := by
  intro nh
  exact lt.not_ge ((Score.add a b).le c
    ((V.above_cofinite (hp.and (hq.and nh))).mono fun p h ↦ by
      rw [← Finset.sum_add_distrib,Complex.re_sum,Complex.re_sum]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      obtain ⟨e,f⟩ := mem_rows.mp hv
      specialize h v e
      split_ifs <;> simp <;> grind))

variable {t : Finset (V K)} {A : Type*} [AddCommGroup A] {q : D K →+ A}
variable [IsTotallyComplex K]

lemma IsSmoothQuot.score (h : IsSmoothQuot t q) (χ : A →+ Phase) :
    Score (fun p ↦ ∑ v ∈ rows K p, glow (χ (q v.atom))) (if χ = 0 then 1 else 0) := by
  refine ⟨_, h.tone_load χ, ?_⟩
  filter_upwards [V.above_cofinite (fresh t)] with p hp
  rw [Paint.echo_apply, rows, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have e : p = v.p := (mem_above.mp hv).symm
  subst p
  simp [Paint.leaf_apply, Paint.val_atom, DirSeries.PP.p, DirSeries.PP.k, hp v rfl]
  by_cases hf : v.f = 1 <;> simp [hf]

lemma IsSmoothQuot.density (h : IsSmoothQuot t q) (a : A) :
    Density (fun v ↦ q v.atom = a) (Nat.card A : ℝ)⁻¹ := by
  have := h.finite
  let := Fintype.ofFinite (A →+ Phase)
  have sc := Score.sum Finset.univ (fun χ _ ↦ (h.score χ).mul (glow (χ (-a))))
  simp only [mul_ite,mul_one,mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, AddMonoidHom.zero_apply, glow_zero] at sc
  have wt := sc.mul (Nat.card A : ℂ)⁻¹
  rw [mul_one] at wt
  rw [Density, Complex.ofReal_inv, Complex.ofReal_natCast]
  refine wt.congr (Eventually.of_forall fun p ↦ ?_)
  simp_rw [Finset.mul_sum, ← glow_add, ← map_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.mul_sum, tone_sum, neg_add_eq_zero]
  have ne : (Nat.card A : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  by_cases e : q v.atom = a
  · simp [e, ne]
  · simp [e, Ne.symm e]

lemma IsSmoothQuot.find (h : IsSmoothQuot t q) (a : A) :
    ∃ᶠ v : V K in cofinite, v.f = 1 ∧ q v.atom = a :=
  have := h.finite
  (h.density a).freq (inv_pos.mpr (by exact_mod_cast Nat.card_pos))

lemma density_all : Density (fun _ : V K ↦ True) 1 := by
  have h : IsSmoothQuot ∅ (0 : D K →+ Unit) :=
    ⟨⟨0,fun _ _ ↦ rfl⟩,fun _ ↦ ⟨0,Away.zero _,rfl⟩⟩
  simpa using h.density ()

lemma Smooth.density (h : Smooth t q) {J : D K} (hj : Away t J) :
    ∃ x : ℝ, 0 < x ∧ Density (fun v ↦ q v.atom = q J) x := by
  have := h.toImage_quot.finite
  refine ⟨_,inv_pos.mpr (by exact_mod_cast Nat.card_pos),
    (h.toImage_quot.density (toImage t q J)).congr ?_⟩
  filter_upwards [fresh t] with v hv
  rw [Subtype.ext_iff,(Away.atom hv).toImage_val,hj.toImage_val]

lemma Smooth.find (h : Smooth t q) {J : D K} (hj : Away t J) :
    ∃ᶠ v : V K in cofinite, v.f = 1 ∧ q v.atom = q J :=
  let ⟨_,p,d⟩ := h.density hj
  d.freq p

variable {B : Type*} [AddCommGroup B] {r : D K →+ B}

omit [IsTotallyComplex K] in
lemma Smooth.prod (h : Smooth t q) (g : Smooth t r) : Smooth t (q.prod r) :=
  let ⟨n,u⟩ := h; let ⟨m,v⟩ := g
  ⟨max n m,fun x hx ↦ Prod.ext (u x (hx.mono (deep_mono le_rfl (le_max_left ..))))
    (v x (hx.mono (deep_mono le_rfl (le_max_right ..))))⟩

/-- Saturation. -/
lemma IsSmoothQuot.meet (h : IsSmoothQuot t q)
    (p : Density P x) (e : ∀ᶠ v in cofinite, P v → q v.atom = 0)
    (le : (Nat.card A : ℝ)⁻¹ ≤ x)
    (g : Smooth t r) {J : D K} (hj : Away t J) (hz : q J = 0) :
    ∃ᶠ v : V K in cofinite, v.f = 1 ∧ P v ∧ r v.atom = r J := by
  obtain ⟨z,pos,d⟩ := (h.smooth.prod g).density hj
  exact (p.inter d (h.density 0) e
    (Eventually.of_forall fun _ he ↦ (congrArg Prod.fst he).trans hz)
    (by linarith)).mono (fun _ ⟨f,a,b⟩ ↦ ⟨f,a,congrArg Prod.snd b⟩)
