module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Twist
import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Vanishing

/-!
# Generation via a Koszul argument

Sections of H with common zero set a singleton x; use the Koszul complex
to produce global sections (top forms with values in L) having the desired
value at x. The only positivity requirement is on finitely many twists of L.

We use a version of the Koszul complex based on words (tensor algebra rather
than exterior algebra). On letters the differential picks out the
corresponding section. Acyclic off x: the contracting homotopy is left
multiplication by a degree one element with differential 1.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira

open Analytic Analytic.Kahler Analytic.Form
open Filter TopologicalSpace
open scoped Topology ComplexConjugate

variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] [T2Space X]

variable {ι : Type} [Fintype ι]

namespace Koszul

section

variable {M N P Q : Type} [AddCommGroup M] [AddCommGroup N]

/-- Differential on word expansion:
the term with the initial letter deleted, minus the terms having
the same initial letter with the differential acting on the rest. -/
def δ (s : ι → M → N) (a : List ι → M) : List ι → N
  | [] => ∑ i, s i (a [i])
  | j::w => (∑ i, s i (a (i::j::w))) - δ s (fun v => a (j::v)) w

variable [AddCommGroup P] [AddCommGroup Q] [Module ℂ M] [Module ℂ N] [Module ℂ Q]

omit [AddCommGroup M] [AddCommGroup P] [Module ℂ M] in
lemma δ_map (s : ι → M → N) (t : ι → P → Q) (f : M → P) (g : N →ₗ[ℂ] Q)
    (h : ∀ i x, g (s i x) = t i (f x)) (a : List ι → M) (w : List ι) :
    g (δ s a w) = δ t (f ∘ a) w := by
  induction w generalizing a with
  | nil => simp [δ,h]
  | cons j w ih =>
    rw [δ,δ,map_sub,map_sum,ih]
    simp only [h, Function.comp_def]

def D (s : ι → ℂ) : Module.End ℂ (List ι → M) where
  toFun := δ (fun i => (s i • ·))
  map_add' a b := by
    funext w
    simp only [Pi.add_apply]
    induction w generalizing a b with
    | nil => simp [δ,smul_add,Finset.sum_add_distrib]
    | cons j w ih =>
      simp only [δ]
      rw [← add_sub_add_comm,
        ← ih (fun v => a (j::v)) (fun v => b (j::v))]
      simp [smul_add,Finset.sum_add_distrib]
      rfl
  map_smul' c a := by
    funext w
    simp only [RingHom.id_apply, Pi.smul_apply]
    induction w generalizing a with
    | nil => simp [δ,smul_comm c,Finset.smul_sum]
    | cons j w ih =>
      simp only [δ]
      rw [smul_sub, ← ih (fun v => a (j::v))]
      simp [smul_comm c, Finset.smul_sum]
      rfl

variable (s : ι → ℂ)

def cons (c : M) (b : ι → List ι → M) : List ι → M
  | [] => c
  | i::w => b i w

lemma D_cons (c : M) (b : ι → List ι → M) :
    D s (cons c b) = (∑ i, s i • b i) - cons 0 (fun i => D s (b i)) := by
  ext w
  cases w <;> simp [D,δ,cons,Finset.sum_apply]

lemma D_sq (a : List ι → M) : D s (D s a) = 0 := by
  have aux c (b : ι → List ι → M) :
      D s (D s (cons c b)) = cons 0 (fun i => D s (D s (b i))) := by
    rw [D_cons, map_sub, D_cons, map_sum]
    simp only [map_smul, sub_sub_cancel]
  have e (a : List ι → M) := aux (a []) (fun i v => a (i::v))
  have g (a : List ι → M) : cons (a []) (fun i v => a (i::v)) = a := by ext w; cases w <;> rfl
  simp only [g] at e
  ext w
  induction w generalizing a with
  | nil => rw [e]; rfl
  | cons _ _ ih => rw [e, cons, ih]; rfl

lemma D_root (c : M) : D s (cons c 0) = 0 := by
  rw [D_cons]; ext w; cases w <;> simp [cons]

lemma D_divide {a : List ι → M} (ha : D s a = 0) (q : ι → ℂ)
    (eq : ∑ i, s i * q i = 1 ∨ a = 0) :
    D s (cons 0 (fun i => q i • a)) = a := by
  have e : cons (ι := ι) (0 : M) (fun _ => 0) = 0 := by ext w; cases w <;> rfl
  rw [D_cons]
  simp only [map_smul, ha, smul_zero, e, sub_zero, smul_smul, ← Finset.sum_smul]
  exact eq.elim (fun h => by rw [h, one_smul]) (fun h => by rw [h, smul_zero])

lemma D_trivial (h : ∀ i, s i = 0) (a : List ι → M) : D s a = 0 := by
  ext w
  change δ _ _ _ = 0
  induction w generalizing a with
  | nil => simp [δ,h]
  | cons _ _ ih => rw [δ,ih]; simp [h]

end
end Koszul

variable {L : Frames X}

@[expose] public def Weight (A : L.forms) (j : ℕ) : Prop :=
  ∀ s, extWeight (A.1 s) = (j : ℂ) • A.1 s

@[expose] public def Vanishes (A : L.forms) (x : X) : Prop :=
  ∀ᶠ s in around x, A.1 s = 0

variable [CompactSpace X]

omit [CManifold X] [T2Space X] [CompactSpace X] in
lemma Weight.sub {A B : L.forms} {j} (h : Weight A j) (k : Weight B j) :
    Weight (A-B) j := fun s => by
  rw [Submodule.coe_sub, Pi.sub_apply, map_sub, h, k, smul_sub]

omit [T2Space X] [CompactSpace X] in
lemma weight_iff (t : Setting L) (A : L.forms) (j) :
    Weight A j ↔ t.H A = (j : ℂ) • A :=
  ⟨fun h => Subtype.ext (funext h), fun h s => congrArg (fun v => v.1 s) h⟩

omit [T2Space X] [CompactSpace X] in
lemma Weight.zero {A : L.forms} {j} (h : Weight A j)
    (dim : ∀ x : X, cdim x < j) : A = 0 := by
  refine Subtype.ext (funext (fun s => ?_))
  have d : (A.1 s).HasDeg (s.n + (j : ℤ)) := by
    apply hasDeg_of_extWeight
    simpa using h s
  change A.1 s = 0
  by_contra ne
  have b := (d.bounds ne).2
  rw [real_dim] at b
  simp at b
  have hn : cdim s.pt = s.n := hasDim_iff.mp ⟨s.e, s.e.map_target s.hy⟩
  have := dim s.pt
  omega

lemma Weight.dbar (t : Setting L) {A : L.forms} {j} (h : Weight A j) :
    Weight (db L A) (j+1) := by
  rw [weight_iff t] at *
  rw [t.weight_db, h, map_smul, Nat.cast_add, Nat.cast_one, add_smul, one_smul]

open scoped ComplexOrder in
lemma Weight.solve (t : Setting L) {A : L.forms} {j} (h : Weight A (j+1))
    (d : db L A = 0) : ∃ B, Weight B j ∧ db L B = A := by
  rw [weight_iff t] at h
  obtain ⟨B,e,h⟩ := t.solve (by exact_mod_cast Nat.succ_pos j) h d
  exact ⟨B, (weight_iff t ..).mpr (by simpa using h), e⟩

omit [CManifold X] [T2Space X] [CompactSpace X] in
public lemma vanishes_of_model {A : L.forms} {x : X} {f} (h : Models x A.1 f 0) :
    Vanishes A x := by
  filter_upwards [h] with s e
  simpa using e

omit [CompactSpace X] in
lemma Vanishes.db {A : L.forms} {x} (h : Vanishes A x) : Vanishes (db L A) x := by
  obtain ⟨f,hf⟩ := L.cover x
  have z : Models x A.1 f 0 := by
    filter_upwards [h] with s e
    simp [e]
  exact vanishes_of_model (f := f) (by simpa using z.db hf)

@[expose] public def twist (M H : Frames X) (k : ℤ) (j : ℕ) :=
  M.tensor (H.zpow (k-j))

namespace Koszul

structure Data (X ι : Type) [TopologicalSpace X] [Plots X] where
  M : Frames X
  H : Frames X
  k : ℤ
  x : X
  s : ι → X → ℂ
  hs : ∀ i, H.IsSection (s i)
  point : ∀ y, (∀ i, s i y = 0) ↔ y = x

namespace Data

variable (t : Data X ι)

abbrev T (j : ℕ) := twist t.M t.H t.k j
abbrev Fr (j : ℕ) (f g : X → ℂ) := f * (fun y => g y ^ (t.k-j))

variable {y : X} {f g : X → ℂ} {j : ℕ}

omit [CManifold X] [T2Space X] [Fintype ι] [CompactSpace X] in
lemma hf (j : ℕ) (f0 : t.M.frame f y) (g0 : t.H.frame g y) :
    (t.T j).frame (t.Fr j f g) y := ⟨_,_,f0,⟨_,g0,rfl⟩,rfl⟩

omit [CManifold X] [T2Space X] [Fintype ι] [CompactSpace X] in
lemma fr (j : ℕ) (f : X → ℂ) (ne : g y ≠ 0) :
    t.Fr (j+1) f g y * g y = t.Fr j f g y := by
  simp only [Fr, Pi.mul_apply]
  rw [mul_assoc, ← zpow_add_one₀ ne]
  congr 2
  omega

omit [CManifold X] [T2Space X] [CompactSpace X] in
lemma model_mul {x : X} {A : Raw X} {u : Form X} (du : u.HasDeg 0) {c : X → ℂ}
    (e : ∀ᶠ y in 𝓝 x, g y * u.value y = c y * f y) {a}
    (h : Models x A f a) :
    Models x (fun s => c s.pt • A s) g (u * a) := by
  filter_upwards [h, tendsto_pt.eventually e] with s e q
  rw [e, s.read_mul_zero du, smul_smul, smul_smul, q]

omit [Fintype ι] [CompactSpace X] in
lemma scalar (j : ℕ) (i : ι) (f : X → ℂ) (g0 : t.H.frame g y) :
    ∃ u : Form X, u.HasDeg 0 ∧
      (∀ᶠ z in 𝓝 y, t.Fr j f g z * u.value z = t.s i z * t.Fr (j+1) f g z) ∧
      ∀ᶠ z in 𝓝 y, (dbar u).ZeroAt z := by
  obtain ⟨u,d,e,h⟩ := extend_hol (t.hs i _ _ g0)
  refine ⟨u,d,?_,h⟩
  filter_upwards [t.H.ne g0, e] with z ne eq
  rw [eq, Pi.div_apply, ← t.fr j f ne, mul_assoc, mul_div_cancel₀ _ ne, mul_comm]

def mult (i : ι) (A : (t.T (j+1)).forms) : (t.T j).forms := by
  refine ⟨fun p => t.s i p.pt • A.1 p, ?_⟩
  rintro y _ ⟨f,_,h,⟨g,k,rfl⟩,rfl⟩
  obtain ⟨_,d,e,_⟩ := t.scalar j i f k
  obtain ⟨_,ha⟩ := model A (t.hf _ h k)
  exact ⟨_, model_mul d e ha⟩

omit [Fintype ι] [CompactSpace X] in
lemma db_mult (i : ι) (A : (t.T (j+1)).forms) :
    db _ (t.mult i A) = t.mult i (db _ A) := by
  refine Subtype.ext (Models.ext fun y => ?_)
  obtain ⟨f,h⟩ := t.M.cover y
  obtain ⟨g,k⟩ := t.H.cover y
  obtain ⟨u,d,e,r⟩ := t.scalar j i f k
  obtain ⟨a,ha⟩ := model A (t.hf _ h k)
  have m : Models y (t.mult i A).1 (t.Fr j f g) (u*a) := model_mul d e ha
  exact ⟨_, _, (m.db (t.hf _ h k)).congr (r.mono fun _ z => dbar_mul_at d z _),
    model_mul d e (ha.db (t.hf _ h k))⟩

abbrev Coeff (j : ℕ) := List ι → (t.T j).forms

def K (a : t.Coeff (j+1)) : t.Coeff j := δ t.mult a

def kd (a : t.Coeff j) : t.Coeff j := fun w => db _ (a w)

def pointOp (p : Spot X) : Module.End ℂ (List ι → Ext (Cn p.n)) :=
  D (fun i => t.s i p.pt)

def read (p : Spot X) : (t.T j).forms →ₗ[ℂ] Ext (Cn p.n) where
  toFun A := A.1 p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CompactSpace X] in
lemma Kd (a : t.Coeff (j+1)) : t.kd (t.K a) = t.K (t.kd a) :=
  funext (δ_map t.mult t.mult (db _) (db _) t.db_mult a)

omit [CompactSpace X] in
lemma K_read (a : t.Coeff (j+1)) (p : Spot X) :
    (fun w => (t.K a w).1 p) = t.pointOp p (fun w => (a w).1 p) :=
  funext (δ_map t.mult (fun i => (t.s i p.pt • ·)) (t.read p) (t.read p) (fun _ _ => rfl) a)

omit [CompactSpace X] in
lemma K_sq (a : t.Coeff (j+2)) : t.K (t.K a) = 0 := by
  refine funext (fun w => Subtype.ext (funext fun p => ?_))
  rw [congrFun (t.K_read _ p) w, t.K_read a, pointOp, D_sq]
  rfl

omit [CompactSpace X] in
lemma K_sub (a b : t.Coeff (j+1)) : t.K (a - b) = t.K a - t.K b := by
  refine funext (fun w => Subtype.ext (funext fun p => ?_))
  change _ = (t.K a w).1 p - (t.K b w).1 p
  rw [congrFun (t.K_read _ p) w, congrFun (t.K_read a p) w, congrFun (t.K_read b p) w]
  exact congrFun (map_sub (t.pointOp p) (fun w => (a w).1 p) (fun w => (b w).1 p)) w

omit [CompactSpace X] in
lemma K_zero : t.K (0 : t.Coeff (j+1)) = 0 := by
  simpa only [sub_self] using t.K_sub (0 : t.Coeff (j+1)) 0

omit [CompactSpace X] in
lemma K_vanish (a : t.Coeff (j+1)) (w : List ι) (p : Spot X) (hp : p.pt = t.x) :
    (t.K a w).1 p = 0 := by
  rw [congrFun (t.K_read _ p) w, pointOp, D_trivial _ ((t.point _).mpr hp)]
  rfl

omit [CompactSpace X] in
lemma K_weight (a : t.Coeff (j+1)) (k : ℕ) (h : ∀ w, Weight (a w) k) (w : List ι) :
    Weight (t.K a w) k := by
  intro p
  let z w := (a w).1 p
  have e :
      extWeight (t.pointOp p z w) = t.pointOp p (extWeight ∘ z) w :=
    δ_map (fun i => (t.s i p.pt • ·)) (fun i => (t.s i p.pt • ·)) extWeight extWeight
      (fun _ _ => map_smul ..) z w
  rw [congrFun (t.K_read _ p) w]
  have hz : extWeight ∘ z = (k:ℂ) • z := funext fun v => h v p
  rw [hz, map_smul] at e
  exact e

def kerK (a : t.Coeff j) : Prop := ∀ p : Spot X, t.pointOp p (fun w => (a w).1 p) = 0

omit [CompactSpace X] in
lemma kerK_of (a : t.Coeff (j+1)) (e : t.K a = 0) : t.kerK a := by
  intro p
  rw [← K_read, e]
  rfl

open scoped ComplexConjugate ComplexOrder

def sq (z : ι → ℂ) := ∑ i, z i * conj (z i)

lemma sq_ne (z : ι → ℂ) (h : ¬ ∀ i, z i = 0) : sq z ≠ 0 := by
  obtain ⟨i,h⟩ := not_forall.mp h
  simp only [sq, Complex.mul_conj]
  apply ne_of_gt
  exact Finset.sum_pos' (fun _ _ => ⟨Complex.normSq_nonneg _,rfl⟩)
    ⟨i, Finset.mem_univ _, ⟨Complex.normSq_pos.mpr h,rfl⟩⟩

def q (i : ι) (y : X) := conj (t.s i y) / sq (fun j => t.s j y)

omit [CManifold X] [T2Space X] [CompactSpace X] in
lemma q_div (hy : y ≠ t.x) : ∑ i, t.s i y * t.q i y = 1 := by
  simp only [q, ← mul_div_assoc, ← Finset.sum_div]
  exact div_self (sq_ne _ (mt (t.point y).mp hy))

omit [CManifold X] [T2Space X] [CompactSpace X] in
lemma q_smooth (hy : y ≠ t.x) (i : ι) (h : t.H.frame g y) :
    SmoothAt (fun z => t.q i z * g z) y := by
  let a j := t.s j / g
  have sm j : SmoothAt (a j) y := (t.hs j _ _ h).smoothAt
  have ss : SmoothAt (fun z => sq (fun j => a j z)) y :=
    RegAt.sum fun j _ => (sm j).mul (sm j).conj
  have ne : sq (fun j => a j y) ≠ 0 :=
    sq_ne _ (fun e => hy ((t.point y).mp fun j =>
      (div_eq_zero_iff.mp (e j)).resolve_right (t.H.ne_zero h)))
  refine ((sm i).conj.div ss ne).congr ?_
  filter_upwards [t.H.ne h] with z g0
  simp only [q, a, Pi.div_apply, sq, map_div₀, div_mul_div_comm, ← Finset.sum_div]
  rw [div_div_div_comm, div_eq_mul_inv _ (_ / _), inv_div, mul_div_cancel_right₀ _
    ((map_ne_zero _).mpr g0)]

omit [CompactSpace X] in
lemma div_form (i : ι) (a : (t.T j).forms) (hz : Vanishes a t.x) :
    ∃ b : (t.T (j+1)).forms, ∀ p : Spot X, b.1 p = t.q i p.pt • a.1 p := by
  refine ⟨⟨_,?_⟩, fun p => show t.q i p.pt • a.1 p = _ from rfl⟩
  rintro y _ ⟨f,_,h,⟨g,k,rfl⟩,rfl⟩
  by_cases hy : y = t.x
  · subst y
    refine ⟨0, ?_⟩
    filter_upwards [hz] with p e
    simp [e]
  obtain ⟨u,d,e⟩ := extend_scalar (t.q_smooth hy i k)
  obtain ⟨_,m⟩ := model a (t.hf _ h k)
  refine ⟨_, model_mul (g := t.Fr (j+1) f g) d ?_ m⟩
  filter_upwards [e, t.H.ne k] with z eq ne
  rw [eq, ← t.fr j f ne, mul_left_comm]

omit [CompactSpace X] in
lemma lift (a : t.Coeff j) (hz : ∀ w, Vanishes (a w) t.x) (hK : t.kerK a)
    {k} (wt : ∀ w, Weight (a w) k) :
    ∃ b : t.Coeff (j+1), (∀ w, Vanishes (b w) t.x) ∧ (∀ w, Weight (b w) k) ∧ t.K b = a := by
  choose b e using fun i w => t.div_form i (a w) (hz w)
  refine ⟨cons 0 b, ?_, ?_, ?_⟩
  · rintro (_|⟨i,w⟩)
    · exact Eventually.of_forall fun _ => rfl
    filter_upwards [hz w] with p hp
    rw [cons,e,hp,smul_zero]
  · rintro (_|⟨i,w⟩) p
    · simp [cons]
    rw [cons,e,map_smul,wt,smul_comm]
  refine funext fun w => Subtype.ext (funext fun p => ?_)
  let y v := (a v).1 p
  have g : (fun v => (cons 0 b v).1 p) = cons 0 (fun i => t.q i p.pt • y) := by
    funext v; cases v with
    | nil => rfl
    | cons i u => exact e i u p
  rw [congrFun (t.K_read _ p) w, g]
  apply congrFun _ w
  apply D_divide _ (hK p)
  by_cases hp : p.pt = t.x
  · exact Or.inr (funext fun w => (around_iff.mp (hz w)).self_of_nhds p hp)
  · exact Or.inl (t.q_div hp)

lemma lift_exact (n : ℕ) (dim : ∀ x : X, cdim x ≤ n)
    (pos : ∀ j ≤ n, Nonempty (Setting (t.T j))) (hj : j ≤ n)
    (a : t.Coeff j) (hz : ∀ w, Vanishes (a w) t.x) (hK : t.kerK a) (hd : t.kd a = 0)
    (wt : ∀ w, Weight (a w) (j+1)) :
    ∃ b : t.Coeff (j+1), (∀ w, Weight (b w) j) ∧ t.K (t.kd b) = a := by
  induction hj using Nat.decreasingInduction with
  | self =>
    refine ⟨0, fun _ p => by simp, ?_⟩
    have d : t.kd (0 : t.Coeff (n+1)) = 0 := funext fun _ => map_zero _
    rw [d, K_zero]
    exact funext fun w => ((wt w).zero (fun x => Nat.lt_succ_of_le (dim x))).symm
  | of_succ j hj ih =>
    obtain ⟨c,cz,cw,ce⟩ := t.lift a hz hK wt
    obtain ⟨u⟩ := pos _ hj
    obtain ⟨b,bw,be⟩ := ih (t.kd c) (fun w => (cz w).db)
      (t.kerK_of _ (by rw [← Kd, ce, hd])) (funext fun _ => db_sq _) (fun w => (cw w).dbar u)
    rw [← Kd] at be
    have dc w : db _ (c w - t.K b w) = 0 :=
      (map_sub ..).trans (sub_eq_zero.mpr (congrFun be w).symm)
    choose v vw ve using fun w =>
      ((cw w).sub (t.K_weight b _ bw w)).solve u (dc w)
    have dv : t.kd v = c - t.K b := funext ve
    exact ⟨v,vw,by rw [dv, K_sub, ce, K_sq, sub_zero]⟩

lemma correct (n : ℕ) (dim : ∀ x : X, cdim x ≤ n)
    (pos : ∀ j ≤ n, Nonempty (Setting (t.T j))) (A : (t.T 0).forms)
    (hw : Weight A 0) (hz : Vanishes (db _ A) t.x) :
    ∃ B : (t.T 0).forms, db _ B = 0 ∧ ∀ p : Spot X, p.pt = t.x → B.1 p = A.1 p := by
  let a : t.Coeff 0 := cons (db _ A) 0
  have z (w) : Vanishes (a w) t.x := by
    cases w with
    | nil => exact hz
    | cons => exact Eventually.of_forall (fun _ => rfl)
  have da : t.kd a = 0 := by
    funext w
    cases w with
    | nil => exact db_sq A
    | cons => exact map_zero (db _)
  have k : t.kerK a := by
    intro p
    rw [show (fun w => (a w).1 p) = cons ((db _ A).1 p) 0 by ext w; cases w <;> rfl]
    exact D_root ..

  have wt (w) : Weight (a w) (0+1) := by
    cases w with
    | nil =>
      obtain ⟨u⟩ := pos 0 (Nat.zero_le n)
      exact hw.dbar u
    | cons =>
      intro p
      change extWeight 0 = _ • (0 : Ext (Cn p.n))
      simp
  obtain ⟨b,-,e⟩ := t.lift_exact n dim pos (Nat.zero_le n) a z k da wt
  rw [← Kd] at e
  refine ⟨A - t.K b [], (map_sub ..).trans (sub_eq_zero.mpr (congrFun e []).symm), ?_⟩
  intro p hp
  rw [Submodule.coe_sub, Pi.sub_apply, t.K_vanish b [] p hp, sub_zero]

end Data
end Koszul

/-- Correction to a ∂̅-closed form without changing its value at x. -/
public lemma correction (M H : Frames X) (k : ℤ) (n : ℕ)
    (iso : H.Isolates) (dim : ∀ x : X, cdim x ≤ n)
    (pos : ∀ j ≤ n, Nonempty (Setting (twist M H k j)))
    (x : X) (A : (twist M H k 0).forms) (hw : Weight A 0) (hz : Vanishes (db _ A) x) :
    ∃ B : (twist M H k 0).forms, db _ B = 0 ∧ ∀ p : Spot X, p.pt = x → B.1 p = A.1 p := by
  obtain ⟨ι,_,s,hs,h⟩ := iso x
  let := Fintype.ofFinite ι
  exact Koszul.Data.correct ⟨M,H,k,x,s,hs,h⟩ n dim pos A hw hz

end OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
