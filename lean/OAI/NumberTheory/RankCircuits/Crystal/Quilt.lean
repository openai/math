module
public import OAI.NumberTheory.RankCircuits.Crystal.Round
public import OAI.NumberTheory.RankCircuits.EC.Torus
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck

open EC Function Matrix
abbrev Pair (G : Type*) := Two → G

/-- Entrywise endomorphism action on a pair, as a ring homomorphism. -/
def act {R G} [Ring R] [AddCommGroup G] (f : R →+* Module.End ℤ G) :
    Square R →+* Module.End ℤ (Pair G) where
  toFun A := {
    toFun x i := ∑ j, f (A i j) (x j)
    map_smul' := by intros; ext; simp
    map_add' := by intros; ext i; simp [Finset.sum_add_distrib]
  }
  map_zero' := by apply LinearMap.ext; intro x; ext; simp
  map_one' := by apply LinearMap.ext; intro x; ext i; fin_cases i <;> simp [one_apply]
  map_add' := by intros; apply LinearMap.ext; intro x; ext; simp [Finset.sum_add_distrib]
  map_mul' := by intros; apply LinearMap.ext; intro x; ext; simp [mul_apply]; abel

lemma act_apply {R G} [Ring R] [AddCommGroup G] (f : R →+* Module.End ℤ G)
    (A : Square R) (x : Pair G) (i : Two) :
    act f A x i = f (A i 0) (x 0) + f (A i 1) (x 1) :=
  Fin.sum_univ_two (fun j => f (A i j) (x j))

/-- Restrict preimages over a subset, splitting off a kernel coordinate. -/
def strip {G H} [AddCommGroup G] [AddCommGroup H]
    (f : G →ₗ[ℤ] H) (P : H → Prop) (h : ∀ y, P y → ∃ x, f x = y) :
    {x // P (f x)} ≃ {y // P y} × {x // f x = 0} := by
  let g (y : {y // P y}) := (h y y.property).choose
  have hg (y) : f (g y) = y := (h y y.property).choose_spec
  exact {
    toFun x :=
      let y : {y // P y} := ⟨f x, x.property⟩
      (y, ⟨x.val - g y, by rw [map_sub, hg]; exact sub_self _⟩)
    invFun p := ⟨p.2.val + g p.1, by rw [map_add, p.2.property, hg, zero_add]; exact p.1.property⟩
    left_inv _ := Subtype.ext (sub_add_cancel ..)
    right_inv p := by
      simp [hg, p.2.property]
  }

lemma divide_grid {a b n : ℕ} [NeZero b] (dvd : a*b ∣ n) (x : Grid n)
    (hx : a • x = 0) : ∃ y, b • y = x := by
  let y : Pt := pr (Z.frac b (x : Pt).up)
  have h : b • y = (x : Pt) := by
    rw [← map_nsmul, Z.nsmul_frac, pr_up]
  have m : y ∈ grid (a*b) := by
    rw [mem_grid, mul_smul, h]
    exact congrArg Subtype.val hx
  exact ⟨⟨y, grid_mono dvd m⟩, Subtype.ext h⟩

variable {R} [CommRing R] {n : ℕ} (f : R →+* Module.End ℤ (Grid n))

lemma killed {A : Square R} {a : ℕ} (h : A.det = a) {x} (hx : act f A x = 0) :
    a • x = 0 := by
  have e : (act f (A.adjugate*A)) x = 0 := by
    rw [map_mul, Module.End.mul_apply, hx, map_zero]
  rwa [adjugate_mul, h, Nat.cast_smul_eq_nsmul, nsmul_one,
    map_natCast, Module.End.natCast_apply] at e

lemma preim {A : Square R} {a : ℕ} (h : A.det = a) (x) :
    ∃ y, act f A y = a • x := by
  refine ⟨act f A.adjugate x, ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, mul_adjugate, h,
    Nat.cast_smul_eq_nsmul, nsmul_one, map_natCast, Module.End.natCast_apply]

structure Nice (A : Square R) (a : ℕ) : Prop where
  det : A.det = a
  card : a ∣ n → Nat.card {x // act f A x = 0} = a^2

variable {f} in
lemma Nice.mul [NeZero n] {A B : Square R} {a b : ℕ}
    (h : Nice f A a) (h' : Nice f B b) :
    Nice f (A*B) (a*b) := by
  refine ⟨by rw [det_mul, h.det, h'.det, Nat.cast_mul], fun dvd => ?_⟩
  have ha : a ∣ n := dvd_trans (dvd_mul_right ..) dvd
  have hb : b ∣ n := dvd_trans (dvd_mul_left ..) dvd
  have : NeZero b := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hb⟩
  have hit (x) (hx : act f A x = 0) : ∃ y, act f B y = x := by
    have e := killed f h.det hx
    choose z hz using fun i => divide_grid dvd (x i) (congrFun e i)
    rw [← show b • z = x from funext hz]
    exact preim f h'.det z
  simp only [map_mul, Module.End.mul_apply]
  rw [Nat.card_congr (strip (act f B) _ hit), Nat.card_prod, h.card ha, h'.card hb,
    mul_pow]

lemma nice_unit {A : Square R} (h : A.det = 1) :
    Nice f A 1 := by
  have hd : A.det = (1:ℕ) := by rwa [Nat.cast_one]
  refine ⟨hd, fun _ => ?_⟩
  let : Unique {x // act f A x = 0} := {
    default := ⟨0,map_zero _⟩
    uniq x := Subtype.ext (by simpa using killed f hd x.property)
  }
  simp

def shrink (p : R) : Square R := !![1,0;0,p]

lemma nice_shrink (p : ℕ) [NeZero n] : Nice f (shrink p) p := by
  refine ⟨by simp [shrink, Two], fun dvd => ?_⟩
  have : NeZero p := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) dvd⟩
  have l (x) : act f (shrink p) x = 0 ↔ x 0 = 0 ∧ p • x 1 = 0 := by
    simp [funext_iff, Fin.forall_fin_two, act_apply, shrink]
  rw [← Grid.card (n:=p), ← Nat.card_eq_fintype_card]
  refine Nat.card_congr {
    toFun x := ⟨x.val 1, congrArg Subtype.val ((l _).mp x.property).2⟩
    invFun y := ⟨![0, Grid.inc dvd y], (l _).mpr ⟨rfl, Subtype.ext y.property⟩⟩
    left_inv x := Subtype.ext (by
      funext i; fin_cases i
      · exact ((l _).mp x.property).1.symm
      · rfl)
    right_inv _ := rfl
  }

lemma nice_cup (p : ℕ) [NeZero n] (x : R) : Nice f (cup p x) (p^2) := by
  have h := nice_shrink f p
  have u : Nice f (cup 1 x) 1 := nice_unit f (by simp [cup_det])
  have e := (h.mul u).mul h
  simpa [cup, shrink, sq, Two] using e

lemma nice_mat [NeZero n] (W : Suede R) (p : ℕ) :
    Nice f (W.mat p) (p^6) := by
  rw [show p^6 = p^2 * p^2 * p^2 * 1 by ring]
  exact (((nice_cup f _ _).mul (nice_cup f _ _)).mul (nice_cup f _ _)).mul
    (nice_unit f (by simp [cup_det]))

section

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

private lemma split_ker (f : G →ₗ[ℤ] H) (hf : Surjective f) (K : Submodule ℤ G)
    (eK : f.ker = K) :
    ∃ e : G ≃ H × K, (∀ x, (e x).1 = f x) ∧
      (∀ x (y : K), (e (x+y)).2 = (e x).2 + y) := by
  subst K
  choose g hg using hf
  exact ⟨{
    toFun x := (f x, ⟨x - g (f x), by simp [hg]⟩)
    invFun p := p.2 + g p.1
    left_inv x := sub_add_cancel ..
    right_inv p := by simp [hg]
  }, fun _ => rfl, fun x y => Subtype.ext (by simp; abel)⟩

private lemma card_coker (f : G →ₗ[ℤ] G) [Finite G] :
    Nat.card (G ⧸ f.range) = Nat.card f.ker := by
  obtain ⟨e,-⟩ := split_ker _ f.range.mkQ_surjective _ f.range.ker_mkQ
  obtain ⟨e',-⟩ := split_ker f.rangeRestrict
    (LinearMap.range_eq_top.mp f.range_rangeRestrict) f.ker
    (LinearMap.ker_rangeRestrict f)
  have h := Nat.card_congr (e.symm.trans e')
  rw [Nat.card_prod, Nat.card_prod, mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h

lemma bucket [Finite G] [Finite H] {u v : ℕ}
    (f : G →ₗ[ℤ] G) (g : G →ₗ[ℤ] H)
    (surj : Surjective g) (sub : f.ker ≤ g.ker)
    (cu : Nat.card f.ker = u) (cv : Nat.card G = u*(Nat.card H*v)) :
    ∃ e : G ≃ (Fin u × Fin v) × H,
      (∀ x y, (e (x+f y)).1.1 = (e x).1.1) ∧
      (∀ x y, (e (x+f y)).2 = (e x).2 + g y) := by
  let r := (f.ker.liftQ g sub).comp f.quotKerEquivRange.symm.toLinearMap
  have hr (x : G) : r (f.rangeRestrict x) = g x := by
    change f.ker.liftQ g sub (f.quotKerEquivRange.symm ⟨_,_⟩) = _
    rw [f.quotKerEquivRange_symm_apply_image]
    rfl
  obtain ⟨e, e1, e2⟩ := split_ker _ f.range.mkQ_surjective _ f.range.ker_mkQ
  have rs : Surjective r := by
    intro y; obtain ⟨x,rfl⟩ := surj y; exact ⟨_, hr x⟩
  obtain ⟨w, w1, -⟩ := split_ker r rs _ rfl
  have c := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_congr w, Nat.card_prod, cv, ← cu, card_coker] at c
  have vk : Nat.card r.ker = v := Nat.eq_of_mul_eq_mul_left Nat.card_pos
    (Nat.eq_of_mul_eq_mul_left Nat.card_pos c.symm)
  have : Finite (G ⧸ f.range) := Finite.of_surjective _ f.range.mkQ_surjective
  let q := Finite.equivFinOfCardEq ((card_coker f).trans cu)
  let k := Finite.equivFinOfCardEq vk
  refine ⟨(e.trans (q.prodCongr ((w.trans (Equiv.prodComm ..)).trans
    (k.prodCongr (Equiv.refl _))))).trans (Equiv.prodAssoc ..).symm, ?_, ?_⟩
  · intro x y
    change q (e _).1 = q (e _).1
    rw [e1, e1]
    congr 1
    change f.range.mkQ (x+f y) = f.range.mkQ x
    rw [map_add, show f.range.mkQ (f y) = 0 by simp, add_zero]
  · intro x y
    change (w (e (x + (f.rangeRestrict y : G))).2).1 = (w (e x).2).1 + g y
    rw [w1, w1, e2, map_add, hr]
end

abbrev Header (p : ℕ) := Fin (p^12)
abbrev Tail (p : ℕ) := Fin (p^36)
abbrev Resid (p) := Header p × Tail p

lemma pair_card (n : ℕ) [NeZero n] :
    Nat.card (Pair (Grid n)) = n^4 := by
  rw [Nat.card_pi]
  simp [Nat.card_eq_fintype_card, Grid.card]; ring

/-- Divide visible level by step. -/
def project {n : ℕ} (m s : ℕ) (h : n = m*s) : Grid n →ₗ[ℤ] Grid m where
  toFun x := ⟨s • x.val, mem_grid.mpr (by rw [← mul_smul, ← h, x.val_killed])⟩
  map_add' x y := Subtype.ext (smul_add s x.val y.val)
  map_smul' k x := Subtype.ext (smul_comm s k x.val)

lemma project_val {n m s : ℕ} (h : n = m*s) (x : Grid n) :
    (project m s h x : Pt) = s • x.val := rfl

lemma project_surj {n m s : ℕ} [NeZero n] (h : n = m*s) :
    Surjective (project m s h) := by
  subst n
  have : NeZero s := ⟨right_ne_zero_of_mul (NeZero.ne (m*s))⟩
  intro x
  let x' := Grid.inc (dvd_mul_right m s) x
  obtain ⟨y, hy⟩ := divide_grid dvd_rfl x' (Subtype.ext x.val_killed)
  have e := congrArg Subtype.val hy
  exact ⟨y, Subtype.ext e⟩

def pairMap {G H} [AddCommGroup G] [AddCommGroup H] (f : G →ₗ[ℤ] H) :
    Pair G →ₗ[ℤ] Pair H := LinearMap.pi fun i => f.comp (LinearMap.proj i)

structure Hand {n} (p m) (h : n = m*p^12)
    (B : Module.End ℤ (Pair (Grid n))) where
  split : Pair (Grid n) ≃ Resid p × Pair (Grid m)
  read : ∀ x y, (split (x+B y)).1.1 = (split x).1.1
  blur : ∀ x y, (split (x+p^12 • y)).1.1 = (split x).1.1
  move : ∀ x y i, (split (x+B y)).2 i = (split x).2 i + project _ _ h (y i)

lemma hand_exists [NeZero n] (W : Suede R) (p m) (h : n = m*p^12) :
    Nonempty (Hand p m h (act f (W.mat p))) := by
  have nice := nice_mat f W p
  have d : p^6 ∣ p^12 := pow_dvd_pow _ (by decide)
  have dn : p^6 ∣ n := h.symm ▸ dvd_trans d (dvd_mul_left ..)
  have : NeZero m := ⟨left_ne_zero_of_mul (h ▸ NeZero.ne n : m*p^12 ≠ 0)⟩
  refine Exists.elim (bucket (u:=p^12) (v:=p^36) (act f (W.mat p))
    (pairMap (project _ _ h)) ?_ ?_ ?_ ?_) ?_
  · intro x
    choose y hy using fun i => project_surj h (x i)
    exact ⟨y, funext hy⟩
  · intro x hx
    have kx := killed f nice.det hx
    have kx' : p^12 • x = 0 := by
      rw [show p^12=p^6*p^6 by ring, mul_smul, kx, smul_zero]
    suffices ∀ i, p^12 • (x i : Pt) = 0 from
      LinearMap.mem_ker.mpr (funext fun i => Subtype.ext (this i))
    intro i; have e := congrArg Subtype.val (congrFun kx' i); exact e
  · exact (nice.card dn).trans (by ring)
  · rw [pair_card, pair_card, h]; ring
  · rintro e ⟨eq,ev⟩
    refine ⟨⟨e, eq, fun x y => ?_, fun x y i => ?_⟩⟩
    · have a : p^12 • y = p^6 • (p^6 • y) := by rw [← mul_smul, ← pow_add]
      obtain ⟨z, hz⟩ := preim f nice.det (p^6 • y)
      rw [a, ← hz, eq]
    · exact congrFun (ev x y) i
