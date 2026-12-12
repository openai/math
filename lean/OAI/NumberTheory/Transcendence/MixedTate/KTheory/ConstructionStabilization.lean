module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionDoubling

/-!
# Stabilization

A graded module over a commutative monoid can be compared to
the tensor product of the monoid algebra with the module of
coinvariants. This comparison has translation-torsion kernel and
cokernel. In the simplicial setting, if the monoid is connected,
this induces an isomorphism on simplicial homology. We prove
the injectivity we need, using Moore spheres.

As a result we get a criterion for a doubling operator to have all
high weights on simplicial homology, given a weight bound for the
homology of the monoid and for normalized chains of coinvariants.
-/

@[expose] public section
noncomputable section

open Function CategoryTheory Simplicial Opposite
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction

namespace Stabilization
open Cx SC

abbrev SA := SimplicialObject AddCommGrpCat.{0}

variable {i : ℤ} {n : ℕ}

section
variable {X : SSet} {A B : SA}

lemma const_of_faces {T : Type} [Subsingleton (X _⦋0⦌)]
    (g : X _⦋n⦌ → T)
    (faces : ∀ (x : X _⦋n+1⦌) a b, g (X.δ a x) = g (X.δ b x)) :
    ∀ x y, g x = g y := by
  induction n with
  | zero => intro x y; rw [Subsingleton.elim x y]
  | succ n ih =>
    have eq (x : X _⦋n+1⦌) (a) : g (X.σ 0 (X.δ a x)) = g x := by
      rcases (Fin.zero_le a).eq_or_lt with rfl|pos
      · rw [← ConcreteCategory.comp_apply,
            ← X.δ_comp_σ_of_le (Fin.zero_le _), ConcreteCategory.comp_apply,
            faces _ _ (Fin.castSucc (Fin.succ 0)), ← ConcreteCategory.comp_apply,
            X.δ_comp_σ_self]
        rfl
      · rw [← ConcreteCategory.comp_apply, ← X.δ_comp_σ_of_gt pos,
            ConcreteCategory.comp_apply, faces _ _ (Fin.castSucc (Fin.castSucc 0)),
            ← ConcreteCategory.comp_apply, X.δ_comp_σ_self]
        rfl
    intro x y
    rw [← eq x 0, ← eq y 0]
    exact ih (g <| X.σ 0 ·) (fun z a b => (eq z a).trans (eq z b).symm) _ _

lemma sphere_σ {z : A _⦋n⦌} (hz : IsSphere A z) (j : Fin (n+1)) (k : Fin (n+2))
    (h : k ≠ j.castSucc) (h' : k ≠ j.succ) :
    A.δ k (A.σ j z) = 0 := by
  cases n with
  | zero => fin_cases j; fin_cases k <;> contradiction
  | succ n =>
    rcases lt_or_gt_of_ne h with lo|hi
    · obtain ⟨a, rfl⟩ : ∃ a, k = Fin.castSucc a := by exact ⟨⟨k, by omega⟩, rfl⟩
      obtain ⟨b, rfl⟩ : ∃ b, j = Fin.succ b :=
        ⟨_, (Fin.succ_pred j (ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) (Fin.castSucc_lt_castSucc_iff.mp lo)))).symm⟩
      rw [← ConcreteCategory.comp_apply, A.δ_comp_σ_of_le (Nat.le_of_lt_succ lo),
          ConcreteCategory.comp_apply, hz a, map_zero]
    · rw [← ConcreteCategory.comp_apply, A.δ_comp_σ_of_gt' (lt_of_le_of_ne (show j.succ ≤ k from hi) (Ne.symm h')),
          ConcreteCategory.comp_apply, hz _, map_zero]

/-- Action (only the simplicial compatibility). -/
structure Action (X : SSet) (A : SA) where
  act {d} : X.obj d → (A.obj d →+ A.obj d)
  natural {d e} (f : d ⟶ e) (x : X.obj d) (z : A.obj d) :
    A.map f (act x z) = act (X.map f x) (A.map f z)

namespace Action

variable (u : Action X A)

lemma face (j) (x : X _⦋n+1⦌) (z) :
    A.δ j (u.act x z) = u.act (X.δ j x) (A.δ j z) :=
  u.natural ..

lemma sphere (x : X _⦋n⦌) {z} (hz : IsSphere A z) :
    IsSphere A (u.act x z) := by
  cases n
  · trivial
  exact fun j => by rw [u.face, hz j, map_zero]

lemma moore (x : X _⦋n+1⦌) {z} (hz : IsMoore A z) :
    IsMoore A (u.act x z) :=
  fun j => by rw [u.face, hz j, map_zero]

lemma edge (x : X _⦋n+1⦌) (j : Fin (n+1)) {z} (hz : IsSphere A z) :
    boundary A (u.act x (A.σ j z)) =
      sign j.val • (u.act (X.δ j.castSucc x) z - u.act (X.δ j.succ x) z) := by
  rw [boundary_apply, ← Finset.sum_subset
    (Finset.subset_univ ({j.castSucc, j.succ} : Finset _))]
  · have k : j.castSucc ≠ j.succ := (show j.castSucc < j.succ from Nat.lt_succ_self _).ne
    rw [Finset.sum_pair k, u.face, u.face,
      ← ConcreteCategory.comp_apply, A.δ_comp_σ_self,
      ← ConcreteCategory.comp_apply (A.σ j), A.δ_comp_σ_succ]
    simp [sub_eq_add_neg]
  · intro i _ h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    rw [u.face, sphere_σ hz _ _ h.1 h.2, map_zero, smul_zero]

lemma constant [Subsingleton (X _⦋0⦌)] (h : -(n:ℤ)=i) {z} (hz : IsSphere A z) :
    ∀ x y, (simpCx A).cl (place A h (u.act x z)) = (simpCx A).cl (place A h (u.act y z)) := by
  let g x := (simpCx A).cl (place A h (u.act x z))
  apply const_of_faces g
  intro x a b
  suffices ∀ k, g (X.δ 0 x) = g (X.δ k x) from (this a).symm.trans (this b)
  refine Fin.induction rfl fun j hj => hj.trans ?_
  apply (cl_eq_cl ((u.sphere _ hz).cycle h) ((u.sphere _ hz).cycle h)).mpr
  rw [bdry_iff (i := -((n+1:ℕ):ℤ)) (by omega)]
  refine ⟨sign j.val • place A rfl (u.act x (A.σ j z)), ?_⟩
  rw [map_zsmul, d_place, u.edge _ _ hz, map_zsmul, sign_smul_sign_smul, map_sub]

end Action

lemma moore_map (f : A ⟶ B) {z : A _⦋n⦌} (hz : IsMoore A z) :
    IsMoore B (f.app _ z) := by
  cases n
  · trivial
  intro j
  have h := f.naturality_apply (SimplexCategory.δ j.succ).op z
  rw [show A.map _ z = 0 from hz j, map_zero] at h
  exact h.symm

lemma injects (f : A ⟶ B) (u : Action X A) (v : Action X B)
    [Subsingleton (X _⦋0⦌)]
    (unit : ∀ d, ∃ x, ∀ z : A.obj d, u.act x z = z)
    (compat : ∀ d (x : X.obj d) (z : A.obj d),
      f.app d (u.act x z) = v.act x (f.app d z))
    (ker : ∀ d (z : A.obj d), f.app d z = 0 → ∃ x, u.act x z = 0)
    (coker : ∀ d (z : B.obj d), ∃ x y, f.app d y = v.act x z)
    (h : -(n:ℤ)=i) :
    Injective ((simpMap f).H i) := by
  obtain ⟨e, he⟩ := unit (op ⦋n⦌)
  have stay (z : A _⦋n⦌) (hz : IsSphere A z) (x) :
      (simpCx A).cl (place A h z) = (simpCx A).cl (place A h (u.act x z)) := by
    simpa only [he] using u.constant h hz e x
  have kill (z : (simpCx A).E i) (hz : (simpCx A).Cycle z)
      (h0 : (simpMap f).f i z = 0) : (simpCx A).cl z = 0 := by
    have hh : (simpMap f).f i ((normal A).f i z) = 0 := by
      rw [← AddMonoidHom.comp_apply, ← Hom.comp_f, ← normal_nat, Hom.comp_f,
          AddMonoidHom.comp_apply, h0, map_zero]
    obtain ⟨a,rfl⟩ := (place A h).surjective z
    have hc := hz.map (normal A)
    rw [normal_place] at hc hh
    rw [simpMap_place, EmbeddingLike.map_eq_zero_iff] at hh
    obtain ⟨x, hx⟩ := ker _ _ hh
    have k := stay _ ((moore_normalAt A a).sphere h hc) x
    rwa [hx, map_zero, cl_zero, ← normal_place, ← Hom.H_cl _ hz, normal_H] at k
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro z hz
  obtain ⟨a,ha,rfl⟩ := sphere_surjective A h z
  rw [Hom.H_cl _ (ha.cycle h), cl_eq_zero ((ha.cycle h).map _), simpMap_place,
    moore_bdry_iff _ _ _ (moore_map f ha.moore)] at hz
  obtain ⟨b,hb,hba⟩ := hz
  obtain ⟨x,y,hy⟩ := coker _ b
  rw [stay a ha (X.δ 0 x)]
  have d : -((n+1:ℕ):ℤ)+1=i := by omega
  have k := kill _ (((u.sphere (X.δ 0 x) ha).cycle h).sub (cycle_d d (place A rfl y))) (by
    rw [map_sub, simpMap_place, compat, ← Hom.comm, simpMap_place, hy, d_place,
      (v.moore x hb).boundary_eq, v.face, hba, sub_self])
  rwa [cl_sub ((u.sphere _ ha).cycle _) (cycle_d ..), cl_d, sub_zero] at k

end

/-! ## Graded modules over a commutative monoid -/

variable {M N V W : Type} [CommMonoid M] [CommMonoid N]
  [AddCommGroup V] [AddCommGroup W]

structure Graded (M V : Type) [CommMonoid M] [AddCommGroup V] where
  homogeneous : M → V → Prop
  induction {p : V → Prop} (v : V)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (gen : ∀ m x, homogeneous m x → p x) : p v
  decompose {W : Type} [AddCommGroup W] (f : M → V →+ W) :
    ∃ g : V →+ W, ∀ m x, homogeneous m x → g x = f m x
  act : M → V →+ V
  shift (m : M) {n x} : homogeneous n x → homogeneous (m*n) (act m x)
  one (x) : act 1 x = x
  mul (m n x) : act (m*n) x = act m (act n x)

namespace Graded

attribute [elab_as_elim] Graded.induction

structure Maps (v : Graded M V) (w : Graded N W) (f : M → N) (g : V →+ W) : Prop where
  deg {m x} : v.homogeneous m x → w.homogeneous (f m) (g x)
  square (m x) : g (v.act m x) = w.act (f m) (g x)

variable [Module ℚ V] [Module ℚ W] (v : Graded M V)

/-- Coinvariants for translations. -/
def rel : Submodule ℚ V :=
  Submodule.span ℚ { z | ∃ m x, z = v.act m x - x }

abbrev Coin := V ⧸ v.rel

def q : V →+ v.Coin := v.rel.mkQ.toAddMonoidHom

lemma surj : Surjective v.q := v.rel.mkQ_surjective

lemma invariant (m x) : v.q (v.act m x) = v.q x := by
  rw [← sub_eq_zero, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨m, x, rfl⟩)

def lift (f : V →+ W) (h : ∀ m x, f (v.act m x) = f x) : v.Coin →+ W :=
  (v.rel.liftQ f.toRatLinearMap (Submodule.span_le.mpr (by
    rintro _ ⟨m,x,rfl⟩
    change f _ = 0
    rw [map_sub, h, sub_self]))).toAddMonoidHom

lemma lift_q (f : V →+ W) (h) (x) : v.lift f h (v.q x) = f x := rfl

variable {v} {w : Graded N W} {f : M → N} {g : V →+ W}

def Maps.coin (h : v.Maps w f g) : v.Coin →+ w.Coin :=
  v.lift (w.q.comp g) (fun m x => by
    rw [AddMonoidHom.comp_apply, h.square, w.invariant]
    rfl)

lemma Maps.coin_q (h : v.Maps w f g) (x) : h.coin (v.q x) = w.q (g x) := rfl

variable (v)

abbrev Space := (M →₀ ℚ) ⊗[ℚ] v.Coin

def atGrade (m : M) : v.Coin →+ v.Space :=
  (TensorProduct.mk ℚ _ _ (Finsupp.single m 1)).toAddMonoidHom

def paint : V →+ v.Space :=
  (v.decompose (fun m => (v.atGrade m).comp v.q)).choose

lemma paint_eq {m x} (h : v.homogeneous m x) :
    v.paint x = v.atGrade m (v.q x) :=
  (v.decompose _).choose_spec _ _ h

@[elab_as_elim] lemma space_induction {p : v.Space → Prop} (y : v.Space)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (gen : ∀ m z, p (v.atGrade m z)) : p y := by
  refine TensorProduct.inductionOn y ?_ add
  intro x z
  induction x using Finsupp.induction_linear with
  | zero => simpa
  | add => rw [TensorProduct.add_tmul]; exact add _ _ ‹_› ‹_›
  | single m a =>
    rw [show Finsupp.single m a = a • Finsupp.single m 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      TensorProduct.smul_tmul]
    exact gen m _

def move (m : M) : v.Space →+ v.Space :=
  (TensorProduct.map (Finsupp.lmapDomain ℚ ℚ (m * ·)) LinearMap.id).toAddMonoidHom

lemma move_atGrade (m k z) : v.move m (v.atGrade k z) = v.atGrade (m*k) z := by
  simp [move, atGrade]

lemma paint_act (m x) : v.paint (v.act m x) = v.move m (v.paint x) := by
  induction x using v.induction with
  | zero => simp
  | add => simp [*]
  | gen _ _ h =>
    rw [paint_eq _ h, paint_eq _ (v.shift _ h), move_atGrade, invariant]

lemma move_mul (m n) (y : v.Space) : v.move (m*n) y = v.move m (v.move n y) := by
  induction y using v.space_induction with
  | zero => simp
  | add => simp [*]
  | gen => simp [move_atGrade, mul_assoc]

lemma coker_torsion (y : v.Space) : ∃ m x, v.paint x = v.move m y := by
  let p (y : v.Space) := ∃ m x, v.paint x = v.move m y
  have zero : p 0 := ⟨1,0, by simp⟩
  have add (x y) : p x → p y → p (x+y) := by
    rintro ⟨m,a,ha⟩ ⟨n,b,hb⟩
    refine ⟨m*n, v.act n a + v.act m b, ?_⟩
    rw [map_add, paint_act, paint_act, ha, hb, ← move_mul, ← move_mul, mul_comm n m, map_add]
  change p y
  refine v.space_induction y zero add ?_
  intro m z
  obtain ⟨x,rfl⟩ := v.surj z
  induction x using v.induction with
  | zero => simpa
  | add => rw [map_add, map_add]; exact add _ _ ‹_› ‹_›
  | gen n x h => exact ⟨n, v.act m x, by rw [paint_act, paint_eq _ h, move_atGrade,
      move_atGrade, mul_comm m n]⟩

/-! For the kernel we use eventual homogenization: move finitely
many terms/assertions all to the same sufficiently divisible grade.
Specifically use grade m² as m increases with respect to divisibility;
for k dividing m the multiplier m·(m/k) is then unambiguous. -/

def Large (p : M → Prop) := ∃ k, ∀ m, k ∣ m → p m

lemma Large.of_all {p : M → Prop} (h : ∀ m, p m) : Large p :=
  ⟨1, fun m _ => h m⟩

lemma Large.mono {p q : M → Prop} (hp : Large p) (h : ∀ m, p m → q m) :
    Large q := by
  obtain ⟨k,hk⟩ := hp
  exact ⟨k, fun m e => h m (hk m e)⟩

lemma Large.combine {p q r : M → Prop} (hp : Large p) (hq : Large q)
    (h : ∀ m, p m → q m → r m) : Large r := by
  obtain ⟨k,hk⟩ := hp
  obtain ⟨l,hl⟩ := hq
  exact ⟨k*l, fun m e => h m (hk m (dvd_of_mul_right_dvd e)) (hl m (dvd_of_mul_left_dvd e))⟩

lemma tail (k : M) : Large (k ∣ ·) := ⟨k, fun _ e => e⟩

open Classical in
def mult (m k : M) : M :=
  if h : ∃ c, m = k * c then m * h.choose else 1

lemma mult_eq {m k c : M} (h : m = k * c) : mult m k = m * c := by
  have e : ∃ a, m = k*a := ⟨_, h⟩
  rw [mult, dite_eq_left e]
  calc
    _ = k * c * e.choose := congrArg (· * e.choose) h
    _ = _ := by rw [mul_right_comm, ← e.choose_spec]

def homogenize (m : M) : V →+ V :=
  (v.decompose (fun k => v.act (mult m k))).choose

omit [Module ℚ V] in
lemma homogenize_spec (m : M) {k x} (h : v.homogeneous k x) :
    v.homogenize m x = v.act (mult m k) x :=
  (v.decompose _).choose_spec k x h

omit [Module ℚ V] in
lemma homogenize_act (a x) :
    Large (fun m => v.homogenize m (v.act a x) = v.homogenize m x) := by
  induction x using v.induction with
  | zero => exact .of_all (by simp)
  | add x y h l => exact h.combine l (fun m hx hy => by rw [map_add, map_add, map_add, hx, hy])
  | gen k x h =>
    refine (tail (a*k)).mono ?_
    rintro m ⟨c,e⟩
    have f : m = k * (c * a) := e.trans (by ac_rfl)
    rw [homogenize_spec _ _ (v.shift _ h), homogenize_spec _ _ h,
      mult_eq e, mult_eq f, ← v.mul, mul_assoc]

lemma homogenize_zero (x) (hx : v.q x = 0) :
    Large (fun m => v.homogenize m x = 0) := by
  replace hx : x ∈ v.rel := (Submodule.Quotient.mk_eq_zero _).mp hx
  unfold rel at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a,x,rfl⟩ := h
    exact (v.homogenize_act a x).mono fun m h => by rw [map_sub, h, sub_self]
  | zero => exact .of_all (by simp)
  | add x y _ _ h l => exact h.combine l fun m hx hy => by rw [map_add, hx, hy, add_zero]
  | smul c x _ h => exact h.mono fun m hx => by rw [map_rat_smul, hx, smul_zero]

lemma ker_torsion (x) (hx : v.paint x = 0) : ∃ m, v.act m x = 0 := by
  obtain ⟨l, e⟩ := Module.projective_lifting_property v.q.toRatLinearMap LinearMap.id v.surj
  let g (m k : M) : v.Coin →ₗ[ℚ] V :=
    (v.act k).toRatLinearMap ∘ₗ (v.homogenize m).toRatLinearMap ∘ₗ l
  let f (m : M) : v.Space →ₗ[ℚ] V := TensorProduct.lift (Finsupp.linearCombination ℚ (g m))
  have calc_f (m k z) : f m (v.atGrade k z) = v.act k (v.homogenize m (l z)) := by
    simp [f, atGrade, g]
  suffices ∀ y, Large (fun m => v.act (m*m) y = f m (v.paint y)) by
    obtain ⟨m,h⟩ := this x
    exact ⟨m*m, (h m dvd_rfl).trans (by rw [hx, map_zero])⟩
  intro y
  induction y using v.induction with
  | zero => exact .of_all (by simp)
  | add x y h k =>
    exact h.combine k fun m hm km => by rw [map_add, map_add, map_add, hm, km]
  | gen k x h =>
    have he : v.q (l (v.q x) - x) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact DFunLike.congr_fun e (v.q x)
    refine (v.homogenize_zero _ he).combine (tail k) ?_
    rintro m h0 ⟨c,rfl⟩
    rw [map_sub, sub_eq_zero] at h0
    rw [paint_eq _ h, calc_f, h0, homogenize_spec _ _ h, ← v.mul, mult_eq rfl]
    rw [mul_left_comm k (k*c)]

variable {v}

def Maps.space (h : v.Maps w f g) : v.Space →+ w.Space :=
  (TensorProduct.map (Finsupp.lmapDomain ℚ ℚ f) h.coin.toRatLinearMap).toAddMonoidHom

lemma Maps.space_at (h : v.Maps w f g) (m z) :
    h.space (v.atGrade m z) = w.atGrade (f m) (h.coin z) := by
  simp [Maps.space, atGrade]

lemma Maps.paint_nat (h : v.Maps w f g) (x) :
    w.paint (g x) = h.space (v.paint x) := by
  induction x using v.induction with
  | zero => simp
  | add => simp [*]
  | gen _ _ k => rw [paint_eq _ k, paint_eq _ (h.deg k), h.space_at, h.coin_q]

lemma Maps.move_nat (h : v.Maps w f g) (hf : ∀ m n, f (m*n) = f m * f n)
    (m y) :
    h.space (v.move m y) = w.move (f m) (h.space y) := by
  induction y using v.space_induction with
  | zero => simp
  | add => simp [*]
  | gen => rw [move_atGrade, h.space_at, h.space_at, move_atGrade, hf]

end Graded

/-! ## Simplicial -/

structure System (X : SSet.{0}) [∀ d, CommMonoid (X.obj d)] (A : SA) where
  mul {d e} (f : d ⟶ e) (x y : X.obj d) : X.map f (x*y) = X.map f x * X.map f y
  v (d) : Graded (X.obj d) (A.obj d)
  compat {d e} (f : d ⟶ e) : (v d).Maps (v e) (X.map f) (A.map f).hom

namespace System

variable {X : SSet.{0}} [∀ d, CommMonoid (X.obj d)] {A : SA}
  [SAScalar A ℚ] (s : System X A)

def action : Action X A where
  act := (s.v _).act
  natural f := (s.compat f).square

@[implicit_reducible] def coin : SA where
  obj d := AddCommGrpCat.of (s.v d).Coin
  map f := AddCommGrpCat.ofHom (s.compat f).coin
  map_id d := by
    ext z
    obtain ⟨x,rfl⟩ := (s.v d).surj z
    exact congrArg (s.v d).q (ConcreteCategory.congr_hom (A.map_id d) x)
  map_comp f g := by
    ext z
    obtain ⟨x,rfl⟩ := (s.v _).surj z
    exact congrArg (s.v _).q (ConcreteCategory.congr_hom (A.map_comp f g) x)

instance : SAScalar s.coin ℚ where
  module d := inferInstanceAs (Module ℚ (s.v d).Coin)
  map_smul {d e} f r x := map_rat_smul (M := (s.v d).Coin) (M₂ := (s.v e).Coin)
    (s.compat f).coin r x

def project : A ⟶ s.coin where
  app d := AddCommGrpCat.ofHom (s.v d).q
  naturality _ _ _ := rfl

abbrev space := (outer ℚ (free ℚ X) s.coin).diag

lemma space_map {d e} (f : d ⟶ e) :
    (s.space.map f).hom = (s.compat f).space := by
  rfl

def paint : A ⟶ s.space where
  app d := AddCommGrpCat.ofHom (s.v d).paint
  naturality d e f := by
    ext x
    exact (s.compat f).paint_nat x

def move : Action X s.space where
  act := (s.v _).move
  natural f := (s.compat f).move_nat (s.mul f)

lemma paint_injective [Subsingleton (X _⦋0⦌)] (h : -(n:ℤ)=i) :
    Injective ((simpMap s.paint).H i) :=
  injects _ s.action s.move (fun d => ⟨1, (s.v d).one⟩)
    (fun d => (s.v d).paint_act)
    (fun d => (s.v d).ker_torsion)
    (fun d => (s.v d).coker_torsion) h

variable (f : X ⟶ X) (g : A ⟶ A)

/-- Morphism of graded modules. -/
def Maps : Prop :=
  ∀ d, (s.v d).Maps (s.v d) (f.app d) (g.app d).hom

namespace Maps

variable {s f g}

def coin (h : s.Maps f g) : s.coin ⟶ s.coin where
  app d := AddCommGrpCat.ofHom (h d).coin
  naturality d e i := by
    ext z
    obtain ⟨x,rfl⟩ := (s.v d).surj z
    exact congrArg (s.v _).q (g.naturality_apply i x)

def space (h : s.Maps f g) : s.space ⟶ s.space where
  app d := AddCommGrpCat.ofHom (h d).space
  naturality d e i := by
    ext z : 2
    change (h e).space ((s.compat i).space z) = (s.compat i).space ((h d).space z)
    induction z using (s.v d).space_induction with
    | zero => simp
    | add => simp [*]
    | gen m x =>
      rw [Graded.Maps.space_at, Graded.Maps.space_at,
          Graded.Maps.space_at, Graded.Maps.space_at]
      exact congrArg₂ (fun m z => (s.v e).atGrade m z)
        (f.naturality_apply i m) (h.coin.naturality_apply i x)

lemma paint_comm (h : s.Maps f g) :
    g ≫ s.paint = s.paint ≫ h.space := by
  ext d x
  exact (h d).paint_nat x

lemma pair (h : s.Maps f g) :
    let p := (outer.spair ℚ (free ℚ X) s.coin).pair
    p.Maps p (chainMap ℚ f) (simpMap h.coin) (simpMap h.space) :=
  SPair.pair_maps _ _ (freeMap ℚ f) _ _ fun d x y =>
    TensorProduct.map_tmul (Finsupp.lmapDomain ℚ ℚ (f.app d))
      (h d).coin.toRatLinearMap x y

def NormalRange (h : s.Maps f g) : Prop :=
  ∀ (n : ℕ) (x : A _⦋n⦌),
    InWeights (h.coin.app (op ⦋n⦌)).hom (Set.Ici (min 2 n))
      (normalAt s.coin (s.project.app _ x))

lemma coin_weights (h : s.Maps f g) (hc : h.NormalRange)
    (n : ℕ) (z : (simpCx s.coin).H (-(n:ℤ))) :
    InWeights ((simpMap h.coin).H _) (Set.Ici (min 2 n)) z := by
  obtain ⟨y, hy, rfl⟩ := sphere_surjective _ (n := n) rfl z
  apply InWeights.cl _ (hy.cycle _)
  have w : InWeights (h.coin.app (op ⦋n⦌)).hom (Set.Ici (min 2 n)) y := by
    obtain ⟨x,hx⟩ := (s.v (op ⦋n⦌)).surj y
    rw [← hy.moore.fixed, ← hx]
    exact hc _ _
  exact w.map (place s.coin rfl).toAddMonoidHom (simpMap_place h.coin rfl)

/-- Stabilization criterion for high weights. -/
theorem weights (h : s.Maps f g) [Subsingleton (X _⦋0⦌)]
    (pure : ∀ (n : ℕ) (x : (chain ℚ X).H (-(n:ℤ))),
      (chainMap ℚ f).H _ x = (2:ℚ)^n • x)
    (hc : h.NormalRange) (n : ℕ) (x : (simpCx A).H (-(n:ℤ))) :
    InWeights ((simpMap g).H _) (Set.Ici (min 2 n)) x := by
  have wx (i) (z : (chain ℚ X).H i) :
      InWeights ((chainMap ℚ f).H i) (Set.Ici (-i).toNat) z := by
    rcases neg_nat_or_pos i with ⟨m,rfl⟩|hi
    · exact .eigen (n := m) (by simp) (pure m z)
    · have := chain_isLE ℚ X i hi
      rw [Subsingleton.elim z 0]
      exact .zero
  have wy (j) (z : (simpCx s.coin).H j) :
      InWeights ((simpMap h.coin).H j) (Set.Ici (min 2 (-j).toNat)) z := by
    rcases neg_nat_or_pos j with ⟨m,rfl⟩|hj
    · simpa using h.coin_weights hc m z
    · have := simpCx_isLE s.coin j hj
      rw [Subsingleton.elim z 0]
      exact .zero
  have wz (z : (simpCx s.space).H (-(n:ℤ))) :
      InWeights ((simpMap h.space).H _) (Set.Ici (min 2 n)) z := by
    have k := (outer.isTensor ℚ (X := free ℚ X) (Y := s.coin)).kunneth
    induction z using k.induction_on with
    | zero => exact .zero
    | add _ _ hx hy => exact hx.add hy
    | cup i j eq x y =>
      exact (wx i x).pair (wy j y) _ (h.pair.H eq) (by simp only [Set.mem_Ici]; omega)
  refine InWeights.of_injective _ ?_ (s.paint_injective (n := n) rfl) (wz _)
  intro z
  simp only [← AddMonoidHom.comp_apply, ← Hom.comp_H,
    ← simpMap_comp, h.paint_comm]

end Maps
end System
end Stabilization
end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
