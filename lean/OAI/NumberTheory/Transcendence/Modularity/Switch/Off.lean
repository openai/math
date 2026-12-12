module

public import OAI.NumberTheory.Transcendence.Modularity.Galois.AbsIrr

/-!
# Irreducibility on a kernel: an off-diagonal calculation

Work over a field of characteristic ≠2. Start with a representation containing
a diagonal reflection, and a co-abelian normal subgroup such that the
restriction isn't absolutely irreducible. Assuming neither coordinate line
is globally invariant, we give a dichotomy for the matrices on a slightly
larger subgroup (squares modulo that kernel): diagonal matrices; or all
centralize a single fixed invertible off-diagonal matrix.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Switch.Off

open Matrix GR

variable {K : Type*} [Field K]

def reflection (t : K) : Mat K := !![t,0;0,-t]

lemma diagonalize (X : Mat K) (hd : X.det = -1) (hs : X*X=1)
    (h2 : (2:K) ≠ 0) :
    ∃ (S : GL (Fin 2) K) (t : K), t^2=1 ∧ S.val * X * S⁻¹.val = reflection t := by
  obtain ⟨t,ht,ht'⟩ : ∃ t : K, t^2=1 ∧ X 0 0 + t ≠ 0 := by
    by_cases h : X 0 0 + 1 = 0
    · exact ⟨-1, by simp, by grobner⟩
    · exact ⟨1, by simp, h⟩
  let P := X + reflection t
  have hu : IsUnit P := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simp [P, reflection, ← Matrix.ext_iff, det_fin_two, mul_apply, Fin.sum_univ_two] at hd hs ⊢
    grobner
  refine ⟨hu.unit, t, ht, ?_⟩
  have hsq : reflection t * reflection t = 1 := by
    simp [reflection, ← Matrix.ext_iff, ← sq t, ht]
  have hi : hu.unit.val * X = reflection t * hu.unit.val := by
    simp [P, add_mul, mul_add, hs, hsq, add_comm]
  rw [hi, mul_assoc, Units.mul_inv, mul_one]

variable {G C : Type*} [Group G] [CommGroup C]

def space (ρ : GR G K) (χ : G →* C) : Submodule K (Mat K) :=
  Submodule.span K (Set.range fun g : χ.ker => (ρ g).val)

variable {ρ : GR G K} {χ : G →* C} {X Y : Mat K} {t : K}

lemma action_mem {g : G} (h : χ g = 1) : (ρ g).val ∈ space ρ χ :=
  Submodule.subset_span ⟨⟨g,h⟩, rfl⟩

open scoped Pointwise in
lemma prod_mem (hx : X ∈ space ρ χ) (hy : Y ∈ space ρ χ) : X * Y ∈ space ρ χ := by
  refine (show space ρ χ * space ρ χ ≤ space ρ χ from ?_) (Submodule.mul_mem_mul hx hy)
  unfold space
  rw [Submodule.span_mul_span]
  apply Submodule.span_mono
  rw [Set.mul_subset_iff]
  rintro _ ⟨g,rfl⟩ _ ⟨h,rfl⟩
  exact ⟨g*h, by simp⟩

def ad (ρ : GR G K) (g : G) (X : Mat K) : Mat K := (ρ g).val * X * (ρ g)⁻¹.val

lemma ad_eqn (ρ : GR G K) (g : G) (X : Mat K) :
    ad ρ g X * (ρ g).val = (ρ g).val * X := by rw [ad,mul_assoc,Units.inv_mul,mul_one]

lemma ad_mem (g : G) (hx : X ∈ space ρ χ) : ad ρ g X ∈ space ρ χ := by
  unfold ad
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨⟨h,hh⟩,rfl⟩ := hm
    change χ h = 1 at hh
    simpa using action_mem (ρ := ρ) (show χ (g*h*g⁻¹) = 1 by simp [hh])
  | zero => simp
  | add x y _ _ i j => rw [mul_add, add_mul]; exact add_mem i j
  | smul a x _ i => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ _ i

structure Poor (ρ : GR G K) (χ : G →* C) : Prop where
  ref : ∃ (c : G) (t : K), t ≠ 0 ∧ (ρ c).val = reflection t
  two : (2 : K) ≠ 0
  proper : space ρ χ ≠ ⊤
  upper : ∃ g, (ρ g).val 0 1 ≠ 0
  lower : ∃ g, (ρ g).val 1 0 ≠ 0

variable (h : Poor ρ χ)
include h

lemma off_mem (hx : X ∈ space ρ χ) : !![0,X 0 1;X 1 0,0] ∈ space ρ χ := by
  obtain ⟨c,u,hu,hc⟩ := h.ref
  rw [← Submodule.smul_mem_iff _ h.two]
  have a := ad_eqn ρ c X
  rw [hc] at a
  convert sub_mem hx (ad_mem c hx) using 1
  simp only [← Matrix.ext_iff, Fin.forall_fin_two, mul_apply, Fin.sum_univ_two] at a ⊢
  simp [reflection] at a ⊢
  grobner (splits := 4)


lemma cross (hx : X ∈ space ρ χ) (hy : Y ∈ space ρ χ) :
    X 0 1 * Y 1 0 = Y 0 1 * X 1 0 := by
  by_contra hn
  have aux (a b : K) : !![0,a;b,0] ∈ space ρ χ := by
    rw [← Submodule.smul_mem_iff _ (sub_ne_zero.mpr hn)]
    convert add_mem (Submodule.smul_mem _ (a*Y 1 0 - b*Y 0 1) (off_mem h hx))
      (Submodule.smul_mem _ (b*X 0 1 - a*X 1 0) (off_mem h hy)) using 1
    simp
    constructor <;> ring
  apply h.proper
  refine top_unique fun Z _ => ?_
  convert add_mem (aux (Z 0 1) (Z 1 0)) (prod_mem (aux (Z 0 0) (Z 1 1)) (aux 1 1)) using 1
  simp [← Matrix.ext_iff]


def Special (N : Mat K) := (N 0 1 = 0 ∧ N 1 0 = 0) ∨ (N 0 0 = 0 ∧ N 1 1 = 0)

/-- A nonsingular diagonal or anti-diagonal matrix such that the space
and the global conjugates commute with it. -/
lemma exists_N : ∃ N : Mat K, N.trace = 0 ∧ N.det ≠ 0 ∧ Special N ∧
    (∀ X ∈ space ρ χ, Commute N X) ∧ (∀ g, Commute N (ad ρ g N)) := by
  by_cases Hd : ∀ X ∈ space ρ χ, X 0 1 = 0 ∧ X 1 0 = 0
  · obtain ⟨c,u,hu,hc⟩ := h.ref
    have aux X (hx : X ∈ space ρ χ) : Commute (ρ c).val X := by
      simp only [Commute, SemiconjBy, ← Matrix.ext_iff, mul_apply, Fin.sum_univ_two]
      simp [hc, reflection, (Hd X hx).1, (Hd X hx).2, mul_comm]
    refine ⟨(ρ c).val, by simp [hc, reflection], by simp [hc,reflection,det_fin_two,hu],
      Or.inl (by simp [hc,reflection]), aux, fun g => ?_⟩
    have hx : ad ρ g (ρ c).val * (ρ c)⁻¹.val ∈ space ρ χ := by
      simpa [ad] using action_mem (ρ := ρ) (show χ (g*c*g⁻¹*c⁻¹) = 1 by simp [mul_comm])
    simpa using (aux _ hx).mul_right (Commute.refl _)
  push Not at Hd
  obtain ⟨X,hX,hx⟩ := Hd
  let N : Mat K := !![0, X 0 1; X 1 0, 0]
  have hn : N ∈ space ρ χ := off_mem h hX
  have hu : X 0 1 ≠ 0 := by
    intro e
    have := hx e
    obtain ⟨g,hg⟩ := h.upper
    have a := ad_eqn ρ g N
    have b := cross h hX (ad_mem g hn)
    simp [← Matrix.ext_iff, mul_apply, Fin.sum_univ_two] at a
    simp [N] at a b
    grobner
  have hl : X 1 0 ≠ 0 := by
    obtain ⟨g,hg⟩ := h.lower
    have a := ad_eqn ρ g N
    have b := cross h hX (ad_mem g hn)
    simp [← Matrix.ext_iff, mul_apply, Fin.sum_univ_two] at a
    simp [N] at a b
    grobner
  have hc' Y (hy : Y ∈ space ρ χ) : Commute N Y := by
    have a := cross h hX hy
    have b := cross h hX (prod_mem hy hn)
    simp [Commute, SemiconjBy, ← Matrix.ext_iff, mul_apply, Fin.sum_univ_two] at b ⊢
    simp [N] at b ⊢
    grobner (splits := 4)
  exact ⟨N, by simp [N], by simp [N, det_fin_two, hu, hl], Or.inr (by simp [N]), hc',
    fun g => hc' _ (ad_mem g hn)⟩


omit h in
lemma pm (h2 : (2:K) ≠ 0) (X Y : Mat K) (hx : Special X)
    (a : X.trace = 0) (b : Y.trace = 0) (c : X.det ≠ 0) (d : Y.det = X.det) (e : Commute X Y) :
    Y = X ∨ Y = -X := by
  simp [Commute, SemiconjBy, ← Matrix.ext_iff, mul_apply, Fin.sum_univ_two, trace_fin_two,
    det_fin_two] at a b c d e ⊢
  rcases hx with hx|hx <;> grobner (splits := 30)

theorem onSquares (hs : Function.Surjective χ) :
    ∃ N : Mat K, N.trace = 0 ∧ N.det ≠ 0 ∧ Special N ∧
      ∀ g, IsSquare (χ g) → Commute N (ρ g).val := by
  obtain ⟨N,a,b,c,d,e⟩ := exists_N h
  refine ⟨N,a,b,c, ?_⟩
  have aux (k : G) : Commute N (ρ (k*k)).val := by
    have t : (ad ρ k N).trace = 0 := by
      rw [ad, trace_mul_cycle, Units.inv_mul, one_mul, a]
    have p : (ad ρ k N).det = N.det := by
      rw [ad, det_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
    have hc := ad_eqn ρ k N
    rw [map_mul, Units.val_mul]
    rcases pm h.two N _ c a t b p (e k) with h' | h' <;> rw [h'] at hc
    · exact Commute.mul_right hc hc
    · rw [neg_mul, neg_eq_iff_eq_neg] at hc
      rw [Commute, SemiconjBy, ← mul_assoc, hc, neg_mul, mul_assoc, hc, mul_neg, neg_neg, mul_assoc]
  rintro g ⟨y,hy⟩
  obtain ⟨k,rfl⟩ := hs y
  rw [← inv_mul_cancel_right g (k*k), map_mul, Units.val_mul]
  refine (d _ (action_mem ?_)).mul_right (aux k)
  simp [hy]

omit h

def To (ρ : GR G K) (g : G) (u v : Fin 2 → K) : Prop := ∃ a : K, (ρ g).val *ᵥ u = a • v

section
variable (S : GL (Fin 2) K)

lemma basis : ∃ u v : Fin 2 → K,
    u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ u ≠ -v ∧
    ∀ g, let m := (ρ.change S g).val
         (m 1 0 = 0 → To ρ g u u) ∧ (m 0 1 = 0 → To ρ g v v) ∧
         (m 0 0 = 0 → To ρ g u v) ∧ (m 1 1 = 0 → To ρ g v u) := by
  let e := (Matrix.GeneralLinearGroup.toLin S⁻¹).toLinearEquiv
  refine ⟨e ![1,0], e ![0,1], ?_, ?_, ?_, ?_, ?_⟩
  · simp [funext_iff]
  · simp [funext_iff]
  · rw [Ne, e.injective.eq_iff]; simp [funext_iff]
  · rw [Ne, ← map_neg, e.injective.eq_iff]; simp [funext_iff]
  intro g m
  have aux (u v : Fin 2 → K) (a : K) (h : m *ᵥ u = a • v) : To ρ g (e u) (e v) := by
    use a
    rw [← map_smul, ← h]
    change (ρ g).val *ᵥ S⁻¹.val *ᵥ u = S⁻¹.val *ᵥ m *ᵥ u
    simp [m, GR.change_apply, mulVec_mulVec, ← mul_assoc]
  refine ⟨fun h => aux _ _ (m 0 0) ?_, fun h => aux _ _ (m 1 1) ?_,
    fun h => aux _ _ (m 1 0) ?_, fun h => aux _ _ (m 0 1) ?_⟩
  all_goals ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h]

end

structure Weak (ρ : GR G K) (χ : G →* C) (c : G) : Prop where
  surj : Function.Surjective χ
  two : (2 : K) ≠ 0
  invol : c * c = 1
  det : (ρ c).val.det = -1
  weak : ¬ GR.AbsIrr (ρ.comp χ.ker.subtype)

variable {c : G}

lemma Weak.cases (h : Weak ρ χ c) :
    (∃ u ≠ 0, ∀ g, To ρ g u u) ∨
    ∃ (S : GL (Fin 2) K) (t : K) (N : Mat K),
      (ρ.change S c).val = reflection t ∧ t^2 = 1 ∧
      N.trace = 0 ∧ N.det ≠ 0 ∧ Special N ∧
      ∀ g, IsSquare (χ g) → Commute N (ρ.change S g).val := by
  obtain ⟨S,t,ht,hc⟩ := diagonalize _ h.det (by rw [← Units.val_mul, ← map_mul, h.invol]; simp) h.two
  change (ρ.change S c).val = _ at hc
  obtain ⟨u,v,hu,hv,_,_,H⟩ := basis (ρ := ρ) S
  by_cases a : ∀ g, (ρ.change S g).val 0 1 = 0
  · exact .inl ⟨_, hv, fun g => (H g).2.1 (a g)⟩
  by_cases b : ∀ g, (ρ.change S g).val 1 0 = 0
  · exact .inl ⟨_, hu, fun g => (H g).1 (b g)⟩
  push Not at a b
  have hp : Poor (ρ.change S) χ := by
    refine ⟨⟨c,t,by grobner,hc⟩, h.two, fun hf => h.weak ?_, a, b⟩
    have hf' : GR.AbsIrr (GR.change (ρ.comp χ.ker.subtype) S) := hf
    simpa [GR.change_change] using hf'.change S⁻¹
  obtain ⟨N,hN⟩ := onSquares hp h.surj
  exact .inr ⟨_,_,_,hc,ht,hN⟩

lemma Weak.square (h : Weak ρ χ c) (hs : IsSquare (χ c)) :
    ∃ u ≠ 0, ∀ g, IsSquare (χ g) → To ρ g u u := by
  rcases h.cases with ⟨u,hu,h'⟩|⟨S,t,N,hr,ht,a,b,_,e⟩
  · exact ⟨u,hu,fun g _ => h' g⟩
  obtain ⟨u,v,hu,_,_,_,H⟩ := basis (ρ := ρ) S
  refine ⟨u,hu,fun g hg => (H g).1 ?_⟩
  have j := e c hs
  have k := e g hg
  have := h.two
  simp only [Commute, SemiconjBy, ← Matrix.ext_iff, Fin.forall_fin_two, mul_apply,
    Fin.sum_univ_two, trace_fin_two, det_fin_two] at j k a b
  -- don't simp GL values
  simp [hr,reflection] at j
  have h₁ : N 1 0 = 0 := by grobner
  have h₂ : 2 * N 0 0 * (ρ.change S g).val 1 0 = 0 := by grobner
  rcases mul_eq_zero.mp h₂ with e|e
  · have := (mul_eq_zero.mp e).resolve_left h.two; grobner
  · exact e


lemma special_three {X Y : Mat (ZMod 3)} (a : X.trace = 0) (b : X.det ≠ 0)
    (c : Special X) (d : Y.det = 1) (e : Commute X Y) : Special Y := by
  have k : Y 0 0 = 0 ∨ (Y 0 0)^2 = 1 := (by decide : ∀ x : ZMod 3, x = 0 ∨ x^2 = 1) _
  simp [Commute, SemiconjBy, ← Matrix.ext_iff, mul_apply, Fin.sum_univ_two, trace_fin_two,
    det_fin_two, Special] at a b d e ⊢
  rcases c with c|c <;> grobner (splits := 20)

def Tracks (ρ : GR G K) : Prop :=
  (∃ u ≠ 0, ∀ g, To ρ g u u) ∨
    ∃ u v : Fin 2 → K, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ u ≠ -v ∧
      ∀ g, (To ρ g u u ∧ To ρ g v v) ∨ (To ρ g u v ∧ To ρ g v u)


lemma Weak.three {ρ : GR G (ZMod 3)} (h : Weak ρ χ c)
    (hs : ∀ g, (ρ g).val.det = 1 → IsSquare (χ g)) : Tracks ρ := by
  rcases h.cases with l|⟨S,t,N,hr,ht,a,b,d,e⟩
  · exact .inl l
  have aux (g : G) (hg : (ρ g).val.det = 1) : Special (ρ.change S g).val :=
    special_three a b d (by rw [← GR.det_apply, GR.det_change]; exact hg) (e g (hs g hg))
  obtain ⟨u,v,hu,hv,h₁,h₂,H⟩ := basis (ρ := ρ) S
  refine .inr ⟨_,_,hu,hv,h₁,h₂,fun g => ?_⟩
  have s : Special (ρ.change S g).val := by
    have pm : ∀ x : (ZMod 3)ˣ, x.val = 1 ∨ x.val = -1 := by decide
    rcases pm (ρ.det g) with p|m
    · exact aux g p
    rw [← one_mul g, ← h.invol, mul_assoc, map_mul, Units.val_mul, hr]
    rw [GR.det_apply] at m
    specialize aux (c*g) (by rw [map_mul, Units.val_mul, det_mul, h.det, m]; ring)
    simp only [Special, mul_apply, Fin.sum_univ_two]
    rcases aux with ⟨x,y⟩ | ⟨x,y⟩
    · left; simp [-map_mul, reflection, x,y]
    · right; simp [-map_mul, reflection, x,y]
  rcases s with s|s
  · exact Or.inl ⟨(H g).1 s.2, (H g).2.1 s.1⟩
  · exact Or.inr ⟨(H g).2.2.1 s.1, (H g).2.2.2 s.2⟩

end OAI.NumberTheory.Transcendence.Modularity.Switch.Off
