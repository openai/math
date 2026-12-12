module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Shift
public import Mathlib.Algebra.FiveLemma

/-!
# Cohomology LES for short exact sequences

`s : ShortExact f g`, fields inj, exact, surj. Use `s.δ` (computation via
`s.δ_cl` and `s.lift_class`), `s.naturality`, `s.les`. Also compatibility
with pairings, shifts and scalars.

`LES f g δ` in general consists of three `Function.Exact` facts.
`LES.Maps` expresses commutative squares of such sequences; `.left`,
`.mid`, `.right` transfer bijectivity via the five lemma. For example
if `s` and `s'` are short exact sequences with vertical comparison
maps `a b c` commuting with both arrows via `u v`, a quasi-isomorphism
proof for `b` follows from the analogous proofs for `a c` via
`(s.maps s' a b c u v).mid ha hc`.
-/

@[expose] public section
noncomputable section

universe u v w u' v' w' t
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

section
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

lemma surj_of_exact_zero {f : A →+ B} {g : B →+ C}
    (e : Function.Exact f g) (h : Subsingleton C) :
    Function.Surjective f :=
  fun b => (e b).mp (h.elim ..)

lemma inj_of_exact_zero {f : A →+ B} {g : B →+ C}
    (e : Function.Exact f g) (h : Subsingleton A) :
    Function.Injective g := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨a, rfl⟩ := (e b).mp hb
  rw [h.elim a 0, map_zero]

lemma zero_of_exact_zero {f : A →+ B} {g : B →+ C}
    (e : Function.Exact f g) (h : Subsingleton A) (k : Subsingleton C) :
    Subsingleton B :=
  ⟨fun _ _ => inj_of_exact_zero e h (k.elim ..)⟩

lemma zero_of_exact_surj_inj {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    {u : U →+ A} {f : A →+ B} {g : B →+ C} {v : C →+ V}
    (l : Function.Exact u f) (m : Function.Exact f g) (r : Function.Exact g v)
    (hu : Function.Surjective u) (hv : Function.Injective v) : Subsingleton B := by
  suffices h : ∀ b : B, b = 0 from ⟨fun b c => (h b).trans (h c).symm⟩
  intro b
  obtain ⟨a, rfl⟩ := (m b).mp (hv (by rw [r.apply_apply_eq_zero, map_zero]))
  exact (l a).mpr (hu a)

end

section
variable {A : ℤ → Type u} {B : ℤ → Type v} {C : ℤ → Type w}
  [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]

/-- Exactness of a long exact sequence. -/
structure LES (f : ∀ i, A i →+ B i) (g : ∀ i, B i →+ C i)
    (δ : ∀ ⦃i j⦄, i+1=j → C i →+ A j) : Prop where
  left ⦃i j⦄ (h : i+1=j) : Function.Exact (δ h) (f j)
  mid (i : ℤ) : Function.Exact (f i) (g i)
  right ⦃i j⦄ (h : i+1=j) : Function.Exact (g i) (δ h)

namespace LES
variable {f : ∀ i, A i →+ B i} {g : ∀ i, B i →+ C i}
    {δ : ∀ ⦃i j⦄, i+1=j → C i →+ A j}

lemma bijective_f_iff (e : LES f g δ) :
    (∀ i, Function.Bijective (f i)) ↔ ∀ i, Subsingleton (C i) :=
  ⟨fun h i => zero_of_exact_surj_inj (e.mid i) (e.right rfl) (e.left rfl) (h _).2 (h _).1,
   fun h i => ⟨inj_of_exact_zero (e.left (sub_add_cancel i 1)) (h _),
     surj_of_exact_zero (e.mid i) (h _)⟩⟩

lemma bijective_g_iff (e : LES f g δ) :
    (∀ i, Function.Bijective (g i)) ↔ ∀ i, Subsingleton (A i) :=
  ⟨fun h i => zero_of_exact_surj_inj (e.right (sub_add_cancel i 1))
    (e.left (sub_add_cancel i 1)) (e.mid i) (h _).2 (h _).1,
   fun h i => ⟨inj_of_exact_zero (e.mid i) (h _), surj_of_exact_zero (e.right rfl) (h _)⟩⟩

lemma bijective_δ_iff (e : LES f g δ) :
    (∀ ⦃i j⦄ (h : i+1=j), Function.Bijective (δ h)) ↔ ∀ i, Subsingleton (B i) :=
  ⟨fun h i => zero_of_exact_surj_inj (e.left (sub_add_cancel i 1))
    (e.mid i) (e.right rfl) (h _).2 (h _).1,
   fun h _ _ t => ⟨inj_of_exact_zero (e.right t) (h _), surj_of_exact_zero (e.left t) (h _)⟩⟩

variable {A' : ℤ → Type u'} {B' : ℤ → Type v'} {C' : ℤ → Type w'}
  [∀ i, AddCommGroup (A' i)] [∀ i, AddCommGroup (B' i)] [∀ i, AddCommGroup (C' i)]
  {f' : ∀ i, A' i →+ B' i} {g' : ∀ i, B' i →+ C' i}
  {δ' : ∀ ⦃i j⦄, i+1=j → C' i →+ A' j}

structure Maps (_e : LES f g δ) (_e' : LES f' g' δ')
    (a : ∀ i, A i →+ A' i) (b : ∀ i, B i →+ B' i) (c : ∀ i, C i →+ C' i) : Prop where
  comm_f (i : ℤ) : (f' i).comp (a i) = (b i).comp (f i)
  comm_g (i : ℤ) : (g' i).comp (b i) = (c i).comp (g i)
  comm_δ ⦃i j⦄ (h : i+1=j) : (δ' h).comp (c i) = (a j).comp (δ h)

namespace Maps
variable {e : LES f g δ} {e' : LES f' g' δ'}
  {a : ∀ i, A i →+ A' i} {b : ∀ i, B i →+ B' i} {c : ∀ i, C i →+ C' i}

lemma left (m : e.Maps e' a b c)
    (hb : ∀ i, Function.Bijective (b i)) (hc : ∀ i, Function.Bijective (c i))
    (i : ℤ) : Function.Bijective (a i) :=
  let h := sub_add_cancel i 1
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (m.comm_g _) (m.comm_δ h) (m.comm_f i) (m.comm_g i)
    (e.right h) (e.left h) (e.mid i) (e'.right h) (e'.left h) (e'.mid i)
    (hb _).2 (hc _) (hb _) (hc _).1

lemma mid (m : e.Maps e' a b c)
    (ha : ∀ i, Function.Bijective (a i)) (hc : ∀ i, Function.Bijective (c i))
    (i : ℤ) : Function.Bijective (b i) :=
  let h := sub_add_cancel i 1
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (m.comm_δ h) (m.comm_f i) (m.comm_g i) (m.comm_δ rfl)
    (e.left h) (e.mid i) (e.right rfl) (e'.left h) (e'.mid i) (e'.right rfl)
    (hc _).2 (ha _) (hc _) (ha _).1

lemma right (m : e.Maps e' a b c)
    (ha : ∀ i, Function.Bijective (a i)) (hb : ∀ i, Function.Bijective (b i))
    (i : ℤ) : Function.Bijective (c i) :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (m.comm_f i) (m.comm_g i) (m.comm_δ rfl) (m.comm_f _)
    (e.mid i) (e.right rfl) (e.left rfl) (e'.mid i) (e'.right rfl) (e'.left rfl)
    (ha _).2 (hb _) (ha _) (hb _).1

end Maps
end LES
end

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {X' : Cx.{u'}} {Y' : Cx.{v'}} {Z' : Cx.{w'}}
  {i j k : ℤ}

/-- A short exact sequence of complexes. -/
structure ShortExact (f : X ⟶ₖ Y) (g : Y ⟶ₖ Z) : Prop where
  inj (i : ℤ) : Function.Injective (f.f i)
  exact (i : ℤ) : Function.Exact (f.f i) (g.f i)
  surj (i : ℤ) : Function.Surjective (g.f i)

variable {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z}

namespace ShortExact

variable (s : ShortExact f g)
include s

lemma zero (x : X.E i) : g.f i (f.f i x) = 0 :=
  (s.exact i).apply_apply_eq_zero _

lemma comp_eq_zero : g.comp f = 0 := Hom.ext fun _ => s.zero

lemma shift (n : ℤ) : ShortExact (f.shift n) (g.shift n) where
  inj i := s.inj (i+n)
  exact i := s.exact (i+n)
  surj i := s.surj (i+n)

lemma cycle_left {x : X.E i} (hx : Y.Cycle (f.f i x)) : X.Cycle x :=
  s.inj _ (by rw [← f.comm, hx.d_zero, map_zero])

lemma lift_cycle (h : i+1=j) {z : Z.E i} (hz : Z.Cycle z) :
    ∃ y x, g.f i y = z ∧ f.f j x = Y.d h y := by
  obtain ⟨y, rfl⟩ := s.surj i z
  obtain ⟨x, hx⟩ := (s.exact j (Y.d h y)).mp (by rw [← g.comm, hz.d_zero])
  exact ⟨y,x,rfl,hx⟩

lemma cycle_of_lift (h : i+1=j) {x : X.E j} {y : Y.E i} (e : f.f j x = Y.d h y) :
    X.Cycle x := s.cycle_left (by rw [e]; exact cycle_d ..)

lemma cycle_g_of_lift (h : i+1=j) {x : X.E j} {y : Y.E i} (e : f.f j x = Y.d h y) :
    Z.Cycle (g.f i y) := by
  rw [cycle_iff h, g.comm, ← e, s.zero]

lemma lift_class (h : i+1=j) (a : Z.H i) :
    ∃ y x, f.f j x = Y.d h y ∧ Z.cl (g.f i y) = a := by
  obtain ⟨z,hz,rfl⟩ := cl_surj a
  obtain ⟨y,x,rfl,e⟩ := s.lift_cycle h hz
  exact ⟨y,x,e,rfl⟩

lemma bdry_of_lift (h : i+1=j) {x : X.E j} {y : Y.E i}
    (e : f.f j x = Y.d h y) (b : Z.Bdry (g.f i y)) : X.Bdry x := by
  obtain ⟨z, hz⟩ := b
  obtain ⟨v, rfl⟩ := s.surj _ z
  obtain ⟨u, hu⟩ := (s.exact i (y - Y.d (sub_add_cancel _ _) v)).mp
    (by rw [map_sub, ← g.comm, hz, sub_self])
  exact (bdry_iff h _).mpr ⟨u, s.inj _ (by rw [← f.comm, hu, map_sub, d_d, sub_zero, e])⟩

lemma cl_eq_of_lift (h : i+1=j) {x x' : X.E j} {y y' : Y.E i}
    (e : f.f j x = Y.d h y) (e' : f.f j x' = Y.d h y')
    (b : Z.cl (g.f i y) = Z.cl (g.f i y')) : X.cl x = X.cl x' := by
  rw [cl_eq_cl (s.cycle_of_lift h e) (s.cycle_of_lift h e')]
  apply s.bdry_of_lift h (y := y-y')
  · rw [map_sub, map_sub, e, e']
  · rw [map_sub, ← cl_eq_cl (s.cycle_g_of_lift h e) (s.cycle_g_of_lift h e')]
    exact b

lemma exists_δ (h : i+1=j) : ∃ d : Z.H i →+ X.H j,
    ∀ y x, f.f j x = Y.d h y → d (Z.cl (g.f i y)) = X.cl x := by
  choose y x e b using s.lift_class h
  refine ⟨⟨⟨fun a => X.cl (x a), ?_⟩, ?_⟩, ?_⟩
  · rw [← show X.cl (0 : X.E j) = 0 from cl_zero]
    exact s.cl_eq_of_lift h (y' := 0) (e _) (by simp) (by simp [b])
  · intro a a'
    change X.cl _ = X.cl (x a) + X.cl (x a')
    rw [← cl_add (s.cycle_of_lift h (e a)) (s.cycle_of_lift h (e a'))]
    exact s.cl_eq_of_lift h (y' := y a + y a') (e _) (by simp [e])
      (by simp [cl_add (s.cycle_g_of_lift h (e a)) (s.cycle_g_of_lift h (e a')), b])
  · exact fun _ _ h' => s.cl_eq_of_lift h (e _) h' (b _)

/-- Connecting map: lift z to y, then x is the lift of dy. -/
def δ ⦃i j : ℤ⦄ (h : i+1=j) : Z.H i →+ X.H j := (s.exists_δ h).choose

lemma δ_cl (h : i+1=j) {x : X.E j} {y : Y.E i}
    (e : f.f j x = Y.d h y) :
    s.δ h (Z.cl (g.f i y)) = X.cl x :=
  (s.exists_δ h).choose_spec y x e

lemma reindexH_δ (w : j=k) (h : i+1=j) (a : Z.H i) :
    X.reindexH w (s.δ h a) = s.δ (by omega) a := by subst k; rfl
lemma δ_reindexH (h : j+1=k) (w : i=j) (a : Z.H i) :
    s.δ h (Z.reindexH w a) = s.δ (by omega) a := by subst i; rfl

lemma exact_left (h : i+1=j) : Function.Exact (s.δ h) (f.H j) := by
  intro a
  constructor
  · obtain ⟨x,hx,rfl⟩ := cl_surj a
    rw [f.H_cl hx, cl_eq_zero (hx.map f), bdry_iff h]
    rintro ⟨y,e⟩
    exact ⟨_, s.δ_cl h e.symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨y,x,e,rfl⟩ := s.lift_class h c
    rw [s.δ_cl h e, f.H_cl (s.cycle_of_lift h e), e, cl_d]

lemma exact_mid (i : ℤ) : Function.Exact (f.H i) (g.H i) := by
  intro a
  constructor
  · obtain ⟨y,hy,rfl⟩ := cl_surj a
    rw [g.H_cl hy, cl_eq_zero (hy.map g)]
    rintro ⟨z,hz⟩
    obtain ⟨v,rfl⟩ := s.surj _ z
    obtain ⟨x,hx⟩ := (s.exact i (y - Y.d (sub_add_cancel _ _) v)).mp
      (by rw [map_sub, ← g.comm, hz, sub_self])
    exact ⟨X.cl x, by
      rw [f.H_cl (s.cycle_left (by rw [hx]; simp [hy])), hx]; simp [hy]⟩
  · rintro ⟨c,rfl⟩
    rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, s.comp_eq_zero]
    simp

lemma exact_right (h : i+1=j) : Function.Exact (g.H i) (s.δ h) := by
  intro a
  constructor
  · obtain ⟨y,x,e,rfl⟩ := s.lift_class h a
    rw [s.δ_cl h e, cl_eq_zero (s.cycle_of_lift h e), bdry_iff h]
    rintro ⟨u,rfl⟩
    have hv : Y.Cycle (y - f.f i u) := by
      rw [cycle_iff h, map_sub, f.comm, e, sub_self]
    exact ⟨_, (g.H_cl hv).trans (by rw [map_sub, s.zero, sub_zero])⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨y,hy,rfl⟩ := cl_surj c
    rw [g.H_cl hy, s.δ_cl h (x := 0) (by rw [hy.d_zero, map_zero]), cl_zero]

lemma les : LES f.H g.H s.δ :=
  ⟨fun _ _ => s.exact_left, s.exact_mid, fun _ _ => s.exact_right⟩

lemma qiso_f_iff : f.Qiso ↔ Z.Acyclic := s.les.bijective_f_iff
lemma qiso_g_iff : g.Qiso ↔ X.Acyclic := s.les.bijective_g_iff

section
variable {f' : X' ⟶ₖ Y'} {g' : Y' ⟶ₖ Z'}

lemma naturality (s' : ShortExact f' g')
    (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (c : Z ⟶ₖ Z')
    (u : f'.comp a = b.comp f) (v : g'.comp b = c.comp g)
    (h : i+1=j) (x : Z.H i) :
    s'.δ h (c.H i x) = a.H j (s.δ h x) := by
  obtain ⟨y,t,e,rfl⟩ := s.lift_class h x
  have e' : f'.f j (a.f j t) = Y'.d h (b.f i y) := by
    rw [b.comm, ← e]
    exact congrArg (fun w => w.f j t) u
  have r : g'.f i (b.f i y) = c.f i (g.f i y) :=
    congrArg (fun w => w.f i y) v
  rw [s.δ_cl h e, a.H_cl (s.cycle_of_lift h e), c.H_cl (s.cycle_g_of_lift h e),
    ← r, s'.δ_cl h e']

lemma maps (s' : ShortExact f' g')
    (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (c : Z ⟶ₖ Z')
    (u : f'.comp a = b.comp f) (v : g'.comp b = c.comp g) :
    s.les.Maps s'.les a.H b.H c.H where
  comm_f _ := by rw [← Hom.comp_H, ← Hom.comp_H, u]
  comm_g _ := by rw [← Hom.comp_H, ← Hom.comp_H, v]
  comm_δ _ _ h := AddMonoidHom.ext (s.naturality s' a b c u v h)

/- For quasi-isomorphisms use
`(s.maps s' a b c u v).mid ha hc` and similarly `.left`, `.right`. -/

end

section
variable {R : Type*} [Ring R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R]

lemma δ_smul (hf : f.Linear R) (hg : g.Linear R) (h : i+1=j) (r : R) (a : Z.H i) :
    s.δ h (r • a) = r • s.δ h a :=
  s.naturality s (X.smulMap r) (Y.smulMap r) (Z.smulMap r)
    (Hom.ext fun i => hf i r) (Hom.ext fun i => hg i r) h a

def δLinear (hf : f.Linear R) (hg : g.Linear R) (h : i+1=j) :
    Z.H i →ₗ[R] X.H j where
  __ := s.δ h
  map_smul' := s.δ_smul hf hg h

@[simp] lemma δLinear_apply (hf : f.Linear R) (hg : g.Linear R) (h : i+1=j) (x : Z.H i) :
    s.δLinear hf hg h x = s.δ h x := rfl

end

section
variable {f' : X' ⟶ₖ Y'} {g' : Y' ⟶ₖ Z'} {W : Cx.{t}}
  {i' j' k' : ℤ}

/-- Leibniz formula when the left input is in a short exact sequence. -/
lemma δ_pair_left (s' : ShortExact f' g')
    (p : Pairing X W X') (q : Pairing Y W Y') (r : Pairing Z W Z')
    (u : p.Maps q f (Hom.id W) f') (v : q.Maps r g (Hom.id W) g')
    (h : i+j=k) (hi : i+1=i') (hk : k+1=k')
    (a : Z.H i) (b : W.H j) :
    s'.δ hk (r.H h a b) = p.H (by omega) (s.δ hi a) b := by
  obtain ⟨y,x,e,rfl⟩ := s.lift_class hi a
  obtain ⟨w,hw,rfl⟩ := cl_surj b
  have h' : i'+j=k' := by omega
  have e' : f'.f k' (p.f h' x w) = Y'.d hk (q.f h y w) := by
    rw [u, e, q.leibniz h hi rfl, hw.d_zero]; simp
  have t : g'.f k (q.f h y w) = r.f h (g.f i y) w := v h y w
  rw [s.δ_cl hi e, p.H_cl _ (s.cycle_of_lift hi e) hw, r.H_cl _ (s.cycle_g_of_lift hi e) hw,
    ← t, s'.δ_cl hk e']

/-- Leibniz formula when the right input is in a short exact sequence. -/
lemma δ_pair_right (s' : ShortExact f' g')
    (p : Pairing W X X') (q : Pairing W Y Y') (r : Pairing W Z Z')
    (u : p.Maps q (Hom.id W) f f') (v : q.Maps r (Hom.id W) g g')
    (h : i+j=k) (hj : j+1=j') (hk : k+1=k')
    (a : W.H i) (b : Z.H j) :
    s'.δ hk (r.H h a b) = sign i • p.H (by omega) a (s.δ hj b) := by
  subst j'
  have e := s.δ_pair_left s' p.flip q.flip r.flip u.flip v.flip
    ((add_comm j i).trans h) rfl hk b a
  rw [Pairing.flip_H_apply, Pairing.flip_H_apply, map_zsmul, add_mul, one_mul, sign_add,
    mul_smul] at e
  rw [← sign_smul_sign_smul (j*i) (s'.δ hk _), e, sign_smul_sign_smul]
end

open Cx.shift in
lemma HEquiv_δ {n i' j' : ℤ} (h : i+1=j) (u : i+n=i') (v : j+n=j')
    (a : (Z.shift n).H i) :
    HEquiv X v ((s.shift n).δ h a) = sign n • s.δ (by omega) (HEquiv Z u a) := by
  subst i' j'
  obtain ⟨y,x,e,rfl⟩ := (s.shift n).lift_class h a
  have t : (i+n)+1=j+n := by omega
  have e' : f.f _ (sign n • val x) = Y.d t (val y) := by
    rw [map_zsmul, ← Hom.val_shift, e, val_d, sign_smul_sign_smul]
  have hx := (s.shift n).cycle_of_lift h e
  rw [(s.shift n).δ_cl h e, HEquiv_cl _ hx,
    HEquiv_cl _ ((s.shift n).cycle_g_of_lift h e), Hom.val_shift,
    reindexH_refl, reindexH_refl, s.δ_cl t e',
    cl_zsmul _ ((cycle_val _).mpr hx), sign_smul_sign_smul]

end ShortExact

end OAI.NumberTheory.Transcendence.Cx
