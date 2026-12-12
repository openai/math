module

public import OAI.NumberTheory.Transcendence.Deep.CDGA.Cx
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cone
public import OAI.NumberTheory.Transcendence.Geo.Katz.Conn

/-!
# The one-jet model for the Gauss–Manin connection

In a nutshell: suppose w is a closed 1-form of A (absolute forms), generating
the kernel of the surjection π to B (relative forms). Then left multiplication
by w induces ι : B → A of degree 1, giving cochain maps

    p, q : Jet := A ⊕ B ⟶ B
    d(x, y) = (dx-ιy, dy)
    p(x, y) = πx
    q(x, y) = y

If moreover w wedges exactly (i.e. ι injective), p is a quasi-isomorphism.
Thus we have the operator `Cx.conn p q` (the Gauss–Manin connection for w)
on the cohomology of B. Furthermore, this construction is obviously natural
and gives a cochain-level witness for the Leibniz rule. Thus it transports
through additive functors preserving quasi-isomorphisms, e.g. hypercohomology
and totalization over a diagram (cf. later files).

## Residue square trick

To study the residue for a parameter t with logarithmic derivative δ⋅w,
pick scalar functions s, r with s-r=δ. We obtain a commutative square

    Jet --t--> Jet
     |          |
   q-rp       q-sp
     |          |
     v          v
     B ---t---> B

The square is homotopy Cartesian if on A, t acts injectively and d-sw gives
an acyclic complex modulo t (see `TwistExactMod`, `qiso_square`). Indeed
the vertical maps are surjective and it amounts to showing a quasi-isomorphism
on kernels; but these are just twisted copies of A and the map multiplication
by t. Also give tools for proving this twisted exactness by peeling off
the boundary factors one at a time (`TwistExactMod.prod_pow`).

In later files we'll again apply through functors: they transport the square,
and the resulting Mayer-Vietoris lifting property on cohomology will help
with both freeness and eigenvalue control.

Work throughout with exactness in each homogeneous piece; our weak gradings
mean checks ignoring grading wouldn't necessarily suffice.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

private lemma qiso_criterion {X Y : Cx} (f : X ⟶ₖ Y)
    (hs : ∀ i, Function.Surjective (f.f i))
    (ker : ∀ {i j : ℤ} (h : i+1=j) x, X.Cycle x → f.f j x = 0 →
      ∃ y, X.d h y = x ∧ f.f i y = 0) : f.Qiso := by
  intro i
  constructor
  · rw [Cx.Hom.H_inj_iff]
    rintro x hx ⟨y, hy⟩
    let h := sub_add_cancel i 1
    obtain ⟨z, rfl⟩ := hs _ y
    obtain ⟨u, hu, -⟩ := ker h (x - X.d h z) (hx.sub (by simp))
      (by rw [map_sub, ← f.comm, hy, sub_self])
    exact ⟨u+z, by rw [map_add, hu, sub_add_cancel]⟩
  · rw [Cx.Hom.H_surj_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := hs _ y
    obtain ⟨z, hz, hz'⟩ := ker rfl (X.d rfl x) (by simp) (by rw [← f.comm]; exact hy)
    exact ⟨x-z, by unfold Cx.Cycle; rw [map_sub, hz, sub_self], by simp [hz']⟩

namespace CDGA

/-- Raw input data; the jet complex will be constructed with hypothesis
`Good`, and `Regular` is the condition ensuring a quasi-isomorphism. -/
@[ext]
structure JetData (A B : CDGA) where
  π : A.Hom B
  w : A.Piece 1

namespace JetData

variable {A B A' B' : CDGA} {i j k : ℤ}

section
variable (D : JetData A B)

/-- w closed and π identifies B with A/w (in each degree). -/
structure Good : Prop where
  d_w : A.d D.w = 0
  π_w : D.π.f D.w = 0
  lifts {i y} : y ∈ B.deg i → ∃ x ∈ A.deg i, D.π.f x = y
  ker {i x} : x ∈ A.deg i → D.π.f x = 0 → ∃ z ∈ A.deg (i - 1), D.w.val * z = x

/-- Additionally, multiplication by w is exact (in each degree). -/
structure Regular : Prop extends D.Good where
  exact {i x} : x ∈ A.deg i → D.w.val * x = 0 → D.π.f x = 0

def wedge (h : i+1=j) : A.Piece i →+ A.Piece j where
  toFun x := ⟨_, A.mul_mem_of_add_eq ((add_comm 1 i).trans h) D.w.property x.property⟩
  map_zero' := GA.Piece.ext (mul_zero _)
  map_add' _ _ := GA.Piece.ext (mul_add ..)

@[simp]
lemma coe_wedge (h : i+1=j) (x : A.Piece i) :
    (D.wedge h x : A) = D.w.val * x := rfl
end

variable {D : JetData A B}

namespace Good
variable (g : D.Good)

include g in
lemma surj (i : ℤ) : Function.Surjective (D.π.component i) := by
  intro y
  obtain ⟨x, hx, e⟩ := g.lifts y.property
  exact ⟨⟨x, hx⟩, GA.Piece.ext e⟩

include g in
lemma ann {x} (hx : x ∈ A.deg i) (e : D.π.f x = 0) : D.w.val * x = 0 := by
  obtain ⟨z, -, rfl⟩ := g.ker hx e
  rw [← mul_assoc, A.mul_self_odd odd_one D.w.property, zero_mul]

/-- The induced map ι from B to A, of degree 1. -/
def incl (h : i+1=j) : B.Piece i →+ A.Piece j :=
  (D.π.component i).liftOfSurjective (g.surj i) ⟨D.wedge h, by
    intro x hx; change D.π.component i x = 0 at hx
    exact GA.Piece.ext <| g.ann x.property (congrArg GA.Piece.val hx)⟩

@[simp] lemma incl_π (h : i+1=j) (x : A.Piece i) :
    g.incl h (D.π.component i x) = D.wedge h x := by simp [incl]

@[simp] lemma π_incl (h : i+1=j) (y : B.Piece i) :
    D.π.component j (g.incl h y) = 0 := by
  obtain ⟨x, rfl⟩ := g.surj _ y
  apply GA.Piece.ext
  simp [g.π_w]

lemma diff_incl (h : i+1=j) (h' : j+1=k) (y : B.Piece i) :
    A.diff h' (g.incl h y) = - g.incl h' (B.diff h y) := by
  obtain ⟨x, rfl⟩ := g.surj _ y
  rw [← D.π.map_diff]
  apply GA.Piece.ext
  simp [d_mul, g.d_w, A.sign_deg_one D.w.property]

lemma incl_smul (h : i+1=j) (r : A.deg0) (y : B.Piece i) :
    g.incl h (D.π.f0 r • y) = r • g.incl h y := by
  obtain ⟨x, rfl⟩ := g.surj _ y
  rw [← D.π.component_smul]
  apply GA.Piece.ext
  simp only [incl_π, coe_wedge, GA.Piece.val_smul, GA.deg0_smul]
  rw [← mul_assoc, ← A.comm_deg0 r D.w, mul_assoc]

lemma exists_incl_eq (h : i+1=j) (x : A.Piece j) (e : D.π.component j x = 0) :
    ∃ y, g.incl h y = x := by
  obtain ⟨z, hz, eq⟩ := g.ker x.property (congrArg GA.Piece.val e)
  rw [show j - 1 = i by omega] at hz
  exact ⟨D.π.component i ⟨z, hz⟩, (g.incl_π h _).trans (GA.Piece.ext eq)⟩

end Good

lemma Regular.inj (r : D.Regular) (h : i+1=j) :
    Function.Injective (r.toGood.incl h) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, rfl⟩ := r.surj _ y
  rw [Good.incl_π] at hy
  exact GA.Piece.ext (r.exact x.property (congrArg GA.Piece.val hy))

namespace Good
variable (g : D.Good)

/-- The jet complex; terms are simply `A.Piece i × B.Piece i`. -/
@[implicit_reducible]
def cx : Cx where
  E i := .of (A.Piece i × B.Piece i)
  d h := ((A.diff h).comp (.fst ..) - (g.incl h).comp (.snd ..)).prod
    ((B.diff h).comp (.snd ..))
  d_d h h' x := Prod.ext (by
    change A.diff h' (A.diff h x.1 - g.incl h x.2) - g.incl h' (B.diff h x.2) = 0
    rw [map_sub, diff_diff, diff_incl]; simp) (B.diff_diff h h' x.2)

lemma isGE (b : ℤ) (ha : A.cx.IsGE b) (hb : B.cx.IsGE b) : g.cx.IsGE b := by
  intro i hi
  have := ha i hi; have := hb i hi
  exact inferInstanceAs (Subsingleton (A.cx.E i × B.cx.E i))

def p : g.cx ⟶ₖ B.cx where
  f i := (D.π.component i).comp (.fst ..)
  comm h x := by
    change B.diff h (D.π.component _ x.1) = D.π.component _ (A.diff h x.1 - g.incl h x.2)
    rw [map_sub, Hom.map_diff, π_incl, sub_zero]

def q : g.cx ⟶ₖ B.cx where
  f _ := .snd ..
  comm _ _ := rfl

def unit : A.cx ⟶ₖ g.cx where
  f _ := .inl ..
  comm h x := Prod.ext (by
    change A.diff h x - g.incl h 0 = A.diff h x; simp) (map_zero (B.diff h))

@[simp] lemma p_unit : g.p.comp g.unit = D.π.cx := rfl
@[simp] lemma q_unit : g.q.comp g.unit = 0 := rfl

end Good

lemma Regular.qiso (r : D.Regular) : r.toGood.p.Qiso := by
  apply qiso_criterion
  · intro i y
    obtain ⟨x, e⟩ := r.surj i y
    exact ⟨(x, 0), e⟩
  · rintro i j h ⟨x, y⟩ hc hz
    obtain ⟨z, rfl⟩ := r.exists_incl_eq h x hz
    refine ⟨(0, -z), Prod.ext ?_ ?_, map_zero (D.π.component i)⟩
    · change A.diff h 0 - _ = _
      simp
    · change B.diff h (-z) = y
      apply r.inj rfl
      rw [map_neg, map_neg, ← Good.diff_incl, ← sub_eq_zero]
      exact congrArg Prod.fst hc

section Maps

variable {D' : JetData A' B'}

structure Comm (D : JetData A B) (D' : JetData A' B') (a : A.Hom A') (b : B.Hom B') :
    Prop where
  comm : D'.π.comp a = b.comp D.π
  w : a.f D.w = D'.w

namespace Comm
variable {a : A.Hom A'} {b : B.Hom B'} (e : Comm D D' a b)
  (g : D.Good) (g' : D'.Good)

include e in
lemma comm_apply (x : A.Piece i) :
    D'.π.component i (a.component i x) = b.component i (D.π.component i x) :=
  GA.Piece.ext <| Hom.congr_f e.comm _

include e in
lemma map_incl (h : i+1=j) (y : B.Piece i) :
    a.component j (g.incl h y) = g'.incl h (b.component i y) := by
  obtain ⟨x, rfl⟩ := g.surj _ y
  rw [← e.comm_apply]
  apply GA.Piece.ext
  simp [e.w]

def map (e : Comm D D' a b) (g : D.Good) (g' : D'.Good) : g.cx ⟶ₖ g'.cx where
  f i := (a.component i).prodMap (b.component i)
  comm h x := Prod.ext (by
    change A'.diff h (a.component _ _) - g'.incl h (b.component _ _) =
      a.component _ (A.diff h _ - g.incl h _)
    rw [map_sub, Hom.map_diff, e.map_incl g g']) (b.map_diff h x.2).symm

lemma p_map : g'.p.comp (e.map g g') = b.cx.comp g.p :=
  Cx.Hom.ext fun _ x => e.comm_apply x.1

lemma q_map : g'.q.comp (e.map g g') = b.cx.comp g.q := rfl

end Comm
end Maps

/-! ## Leibniz rule -/

/-- The scalar function c lifts to t which has differential c'⋅w. -/
structure Deriv (D : JetData A B) (t : A.deg0) (c c' : B.constants) : Prop where
  π_t : D.π.f0 t = c
  d_t : ∃ t' : A.deg0, D.π.f0 t' = c' ∧ A.d t = t'.val * D.w

namespace Deriv
variable {t : A.deg0} {c c' : B.constants} (h : Deriv D t c c') (g : D.Good)

include h in
lemma diff_smul (e : i+1=j) (x : A.Piece i) :
    A.diff e (t • x) = t • A.diff e x + g.incl e ((c' : B.deg0) • D.π.component i x) := by
  obtain ⟨t', h', hd⟩ := h.d_t
  rw [← h', Good.incl_smul]
  apply GA.Piece.ext
  simp only [coe_diff, GA.Piece.val_smul, GA.Piece.val_add, Good.incl_π, coe_wedge]
  rw [d_smul, hd, mul_assoc, add_comm]
  rfl

/-- Action by the scalar function on the jet complex:
(x, y) ↦ (t x, c y + c' π x). -/
def act (h : Deriv D t c c') (g : D.Good) : g.cx ⟶ₖ g.cx where
  f i := ((DistribSMul.toAddMonoidHom (A.Piece i) t).comp (.fst ..)).prod
    (((B.cx.smulMap c).comp g.q + (B.cx.smulMap c').comp g.p).f i)
  comm e x := Prod.ext (by
    change A.diff e (t • x.1) -
      g.incl e ((c : B.deg0) • x.2 + (c' : B.deg0) • D.π.component _ x.1)
      = t • (A.diff e x.1 - g.incl e x.2)
    rw [h.diff_smul g, map_add, ← h.π_t, Good.incl_smul, smul_sub, add_sub_add_right_eq_sub])
    (((B.cx.smulMap c).comp g.q + (B.cx.smulMap c').comp g.p).comm e x)

lemma p_act : g.p.comp (h.act g) = (B.cx.smulMap c).comp g.p := by
  apply Cx.Hom.ext
  intro i x
  change D.π.component i (t • x.1) = (c : B.deg0) • D.π.component i x.1
  rw [D.π.component_smul, h.π_t]

lemma q_act :
    g.q.comp (h.act g) = (B.cx.smulMap c).comp g.q + (B.cx.smulMap c').comp g.p := rfl

end Deriv

/-! ## Residue square -/

open Cx in
private lemma cart_criterion {X Y X' Y' : Cx} {f : X ⟶ₖ Y} {a : X ⟶ₖ X'}
    {b : Y ⟶ₖ Y'} {g : X' ⟶ₖ Y'} (w : g.comp a = b.comp f)
    (ha : ∀ i, Function.Surjective (a.f i)) (hb : ∀ i, Function.Surjective (b.f i))
    (hi : ∀ {i} (x : X.E i), a.f i x = 0 → f.f i x = 0 → x = 0)
    (lift : ∀ {i j} (e : i+1=j) y x,
      b.f j y = 0 → a.f _ x = 0 → Y.d rfl y + f.f _ x = 0 →
      ∃ z u, b.f i z = 0 ∧ a.f j u = 0 ∧ Y.d e z + f.f j u = y) :
    (cone.map a b w).Qiso := by
  apply qiso_criterion
  · rintro i ⟨y', x'⟩
    obtain ⟨y, rfl⟩ := hb _ y'
    obtain ⟨x, rfl⟩ := ha _ x'
    exact ⟨(y, x), rfl⟩
  · rintro i j rfl ⟨y, x⟩ hc hk
    have h := ((cone.cycle_iff _).mp hc).1
    obtain ⟨z, u, hz, hu, e⟩ := lift rfl y x (congrArg Prod.fst hk) (congrArg Prod.snd hk) h
    refine ⟨(z, u), Prod.ext e ?_, Prod.ext hz hu⟩
    change -X.d rfl u = x
    rw [neg_eq_iff_add_eq_zero]
    apply hi
    · rw [map_add, ← a.comm, hu, map_zero]
      rw [zero_add]
      exact congrArg Prod.snd hk
    · change Y.d rfl y + f.f _ x = 0 at h
      rw [← e, map_add, Y.d_d, zero_add, f.comm] at h
      rw [map_add]
      exact h

namespace Good
variable (g : D.Good) (s : B.constants)

def qsub : g.cx ⟶ₖ B.cx := g.q - (B.cx.smulMap s).comp g.p

lemma qsub_surj (i : ℤ) : Function.Surjective ((g.qsub s).f i) := by
  intro y
  refine ⟨(0, y), ?_⟩
  change y - (B.cx.smulMap s).f i (D.π.component i 0) = y
  rw [map_zero, map_zero, sub_zero]

lemma qsub_mem (z : g.cx.E i) :
    (g.qsub s).f i z = 0 ↔ z.2 = (s:B.deg0) • D.π.component i z.1 :=
  sub_eq_zero

lemma qsub_lift (x : A.Piece i) : ∃ z : g.cx.E i, (g.qsub s).f i z = 0 ∧ z.1 = x :=
  ⟨(x, (s:B.deg0) • D.π.component i x), (g.qsub_mem ..).mpr rfl, rfl⟩

lemma qsub_ext {z z' : g.cx.E i} (hz : (g.qsub s).f i z = 0) (hz' : (g.qsub s).f i z' = 0)
    (e : z.1 = z'.1) : z = z' :=
  Prod.ext e (by rw [(g.qsub_mem ..).mp hz, (g.qsub_mem ..).mp hz', e])

lemma qsub_d (h : i+1=j) {z : g.cx.E i} (hz : (g.qsub s).f i z = 0)
    {u : A.deg0} (hu : D.π.f0 u = s) :
    (g.cx.d h z).1.val = A.d z.1 - D.w.val * u * z.1 := by
  rw [qsub_mem, ← hu, ← D.π.component_smul] at hz
  change A.d _ - (g.incl h z.2).val = _
  rw [hz, incl_π, mul_assoc]
  rfl

end Good

variable {t : A.deg0} {c c' : B.constants}

lemma Deriv.qsub_square (h : Deriv D t c c') (g : D.Good)
    {s r : B.constants} (e : c' = s * c - c * r) :
    (B.cx.smulMap c).comp (g.qsub r) = (g.qsub s).comp (h.act g) := by
  apply Cx.Hom.ext
  intro i z
  let x := g.p.f i z
  let y := g.q.f i z
  have px : g.p.f i ((h.act g).f i z) = c • x :=
    congrArg (fun v ↦ v.f i z) (h.p_act g)
  change c • (y - r • x) = c • y + c' • x - s • (g.p.f i ((h.act g).f i z))
  rw [px, e, sub_smul, mul_smul, mul_smul, smul_sub]
  rw [add_sub_assoc, sub_right_comm, sub_self, zero_sub, ← sub_eq_add_neg]

end JetData

def twist (A : CDGA) (θ : A) : A →+ A where
  toFun x := A.d x - θ*x
  map_zero' := by simp
  map_add' _ _ := by rw [map_add, mul_add, add_sub_add_comm]

lemma twist_def {A : CDGA} (θ x : A) : A.twist θ x = A.d x - θ*x := rfl

/-- For θ a closed 1-form and t a homogeneous scalar preserving the twisting
problem (dt divisible by t), this means t is a non-zero-divisor on forms
and d-θ is acyclic mod t. -/
structure TwistExactMod (A : CDGA) (θ t : A) : Prop where
  inj {j x} : x ∈ A.deg j → t*x = 0 → x = 0
  exact {j x} : x ∈ A.deg j → (∃ y ∈ A.deg (j+1), A.twist θ x = t*y) →
    ∃ z ∈ A.deg (j-1), ∃ u ∈ A.deg j, x - A.twist θ z = t*u

namespace JetData
variable {A B : CDGA} {D : JetData A B} {t : A.deg0} {c c' : B.constants}

/-- Homotopy Cartesian square via twisted exactness (quasi-isomorphism of cones). -/
lemma Deriv.qiso_square (h : Deriv D t c c') (g : D.Good)
    {s r : B.constants} (e : c' = s * c - c * r) {u : A.deg0} (hu : D.π.f0 u = s)
    (ex : A.TwistExactMod (D.w.val * u) t) :
    (Cx.cone.map _ _ (h.qsub_square g e)).Qiso := by
  apply cart_criterion _ (g.qsub_surj r) (g.qsub_surj s)
  · intro i x hx htx
    apply g.qsub_ext r hx (map_zero _)
    exact GA.Piece.ext <| ex.inj x.1.property (congrArg (fun z ↦ z.1.val) htx)
  · intro i j ij y x hy _ eq
    have he : A.twist (D.w.val * u) y.1 = (t:A) * -x.1.val := by
      rw [twist_def, ← g.qsub_d s rfl hy hu, mul_neg, ← add_eq_zero_iff_eq_neg]
      exact congrArg (fun z ↦ z.1.val) eq
    obtain ⟨a, ha, b, hb, eab⟩ := ex.exact y.1.property ⟨_, neg_mem x.1.property, he⟩
    rw [show j-1=i by omega] at ha
    obtain ⟨z, hz, ez⟩ := g.qsub_lift s ⟨a, ha⟩
    obtain ⟨v, hv, ev⟩ := g.qsub_lift r ⟨b, hb⟩
    refine ⟨z, v, hz, hv, g.qsub_ext s ?_ hy (GA.Piece.ext ?_)⟩
    · rw [map_add, ← Cx.Hom.comm, hz, map_zero, zero_add]
      change (((g.qsub s).comp (h.act g)).f j) v = 0
      rw [← h.qsub_square g e, Cx.Hom.comp_f, AddMonoidHom.comp_apply, hv, map_zero]
    · change (g.cx.d ij z).1.val + (t:A)*v.1 = _
      rw [g.qsub_d s ij hz hu, ez, ev, ← eab, twist_def, add_sub_cancel]
end JetData

/-! ## Peeling the boundary factors -/

section
variable {A : CDGA} {θ t β x : A} {i : ℤ}

lemma twist_mem (hθ : θ ∈ A.deg 1) (hx : x ∈ A.deg i) :
    A.twist θ x ∈ A.deg (i+1) :=
  sub_mem (A.d_mem hx) (A.mul_mem_of_add_eq (add_comm ..) hθ hx)

lemma twist_twist (hθ : θ ∈ A.deg 1) (hdθ : A.d θ = 0) (x : A) :
    A.twist θ (A.twist θ x) = 0 := by
  rw [twist_def, twist_def, map_sub, d_d, d_mul, A.sign_deg_one hθ,
      hdθ, zero_mul, zero_add, zero_sub, neg_mul, neg_neg, mul_sub, ← mul_assoc _ θ,
      A.mul_self_odd odd_one hθ, zero_mul, sub_zero, sub_self]

lemma twist_mul (ht : t ∈ A.deg 0) (hdt : A.d t = t * β) (θ x : A) :
    A.twist θ (t * x) = t * A.twist (θ - β) x := by
  rw [twist_def, d_mul, hdt, A.sign_deg_zero ht, mul_assoc,
    ← mul_assoc θ, ← A.comm_deg_zero ht θ, mul_assoc, ← mul_add, ← mul_sub,
    twist_def, sub_mul, sub_sub_eq_add_sub, add_comm (A.d x)]

lemma TwistExactMod.cancel (h : A.TwistExactMod θ t) {x y : A}
    (hx : x ∈ A.deg i) (hy : y ∈ A.deg i) (e : t*x=t*y) : x=y :=
  sub_eq_zero.mp (h.inj (sub_mem hx hy) (by rw [mul_sub, e, sub_self]))

private lemma prod_zero_deg (ht : t ∈ A.deg 0) (hx : x ∈ A.deg i) :
    t*x ∈ A.deg i := A.mul_mem_of_add_eq (zero_add i) ht hx

lemma TwistExactMod.mul {s : A} (h : A.TwistExactMod θ t)
    (h' : A.TwistExactMod (θ - β) s)
    (hθ : θ ∈ A.deg 1) (hdθ : A.d θ = 0)
    (ht : t ∈ A.deg 0) (hs : s ∈ A.deg 0) (hβ : β ∈ A.deg 1) (hdt : A.d t = t * β) :
    A.TwistExactMod θ (t*s) where
  inj hx e := h'.inj hx (h.inj (prod_zero_deg hs hx) (by rw [← mul_assoc]; exact e))
  exact {j x} hx := by
    rintro ⟨y, hy, e⟩
    rw [mul_assoc] at e
    obtain ⟨a, ha, u, hu, ea⟩ := h.exact hx ⟨_, prod_zero_deg hs hy, e⟩
    have eu : A.twist (θ - β) u = s*y := by
      apply h.cancel (twist_mem (sub_mem hθ hβ) hu) (prod_zero_deg hs hy)
      rw [← twist_mul ht hdt, ← ea, map_sub, twist_twist hθ hdθ, sub_zero, e]
    obtain ⟨b, hb, v, hv, eb⟩ := h'.exact hu ⟨_, hy, eu⟩
    exact ⟨a+t*b, add_mem ha (prod_zero_deg ht hb), v, hv, by
      rw [map_add, twist_mul ht hdt, ← sub_sub, ea, ← mul_sub, eb, ← mul_assoc]⟩

lemma TwistExactMod.of_mutual_divides (h : A.TwistExactMod θ t) {s : A}
    (ht : ∃ a ∈ A.deg 0, s = t*a) (hs : ∃ b ∈ A.deg 0, t = s*b) :
    A.TwistExactMod θ s where
  inj hx e := h.inj hx (by
    obtain ⟨b, hb, rfl⟩ := hs
    rw [← A.comm_deg_zero hb, mul_assoc, e, mul_zero])
  exact hx := by
    rintro ⟨y, hy, e⟩
    obtain ⟨a, ha, ea⟩ := ht
    rw [ea, mul_assoc] at e
    obtain ⟨z, hz, u, hu, eq⟩ := h.exact hx ⟨_, prod_zero_deg ha hy, e⟩
    obtain ⟨b, hb, rfl⟩ := hs
    exact ⟨z, hz, _, prod_zero_deg hb hu, eq.trans (mul_assoc ..)⟩

lemma TwistExactMod.of_associated {t s : A.deg0} (h : A.TwistExactMod θ t)
    (e : Associated t s) : A.TwistExactMod θ s := by
  apply h.of_mutual_divides
  · obtain ⟨a, rfl⟩ := e.dvd
    exact ⟨_, a.property, rfl⟩
  · obtain ⟨b, rfl⟩ := e.symm.dvd
    exact ⟨_, b.property, rfl⟩

lemma TwistExactMod.one (θ : A) : A.TwistExactMod θ 1 where
  inj _ e := by simpa using e
  exact hx _ := ⟨0, zero_mem _, _, hx, by simp⟩

lemma TwistExactMod.of_unit {t : A.deg0} (ht : IsUnit t) (θ : A) :
    A.TwistExactMod θ t :=
  of_associated (t := 1) (one _) (associated_one_iff_isUnit.mpr ht).symm

/-- Peel factors with multiplicity using the indicated logarithmic
differentials β. The single-divisor hypothesis is needed only for the twists
shifted by the logarithmic differentials of the divisors already peeled off. -/
lemma TwistExactMod.prod_pow {ι : Type*} [Fintype ι]
    (t : ι → A.deg0) (β : ι → A) (m : ι → ℕ)
    (hβ : ∀ i, β i ∈ A.deg 1) (hdβ : ∀ i, A.d (β i) = 0)
    (hdt : ∀ i, A.d (t i) = (t i).val * β i)
    (hθ : θ ∈ A.deg 1) (hdθ : A.d θ = 0)
    (hs : ∀ (f : ι → ℕ), f ≤ m → ∀ i, f i < m i →
      A.TwistExactMod (θ - ∑ j, f j • β j) (t i)) :
    A.TwistExactMod θ (∏ i, t i ^ m i : A.deg0) := by
  classical
  induction m using WellFoundedLT.induction generalizing θ with
  | ind m ih =>
    by_cases hm : ∀ i, m i = 0
    · simpa [hm] using (one θ)
    obtain ⟨i, hi⟩ := not_forall.mp hm
    let e : ι → ℕ := fun j ↦ if i = j then 1 else 0
    have he : e ≤ m := by
      intro j
      by_cases h : i = j
      · subst j; simp only [e, ite_true]; omega
      · simp [e, h]
    obtain ⟨n, rfl⟩ : ∃ n, m = e + n :=
      ⟨fun j => m j - e j, funext fun j => (Nat.add_sub_of_le (he j)).symm⟩
    have pe : (∏ j, t j ^ e j) = t i := by simp [e, pow_ite]
    have se : (∑ j, e j • β j) = β i := by simp [e, ite_smul]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, pe, GA.Piece.val_mul]
    apply mul _ _ hθ hdθ (t i).property (GA.Piece.property _) (hβ i) (hdt i)
    · simpa using hs 0 (fun _ => Nat.zero_le _) i (Nat.pos_of_ne_zero hi)
    · have lt : n < e + n := lt_of_le_of_ne (fun _ => Nat.le_add_left ..)
        (by intro h; simpa [e] using congrFun h i)
      apply ih n lt (sub_mem hθ (hβ i)) (by simp [hdθ, hdβ])
      intro f hf j hj
      have h := hs (e + f) (fun k ↦ Nat.add_le_add_left (hf k) _) j (by simpa using hj)
      simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib, se, ← sub_sub] using h
end
end CDGA
end OAI.NumberTheory.Transcendence
