module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Classification

/-!
# Reduction of elliptic integrals

Polynomials in X = ℘, Y = ℘′. As differential algebra they have
coinvariants spanned by 1 and X. We also construct this algebra as
a subalgebra of functions for a cubic, and give the quasi-period
function with derivative −X.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Module Filter Topology
open UpperHalfPlane PeriodPair

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

namespace Coinvariants

variable {k R : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
variable (d : Derivation k R R) (u v : k) (x y : R)

/-- Normalization: x′=y, y′=6x²+u. -/
structure Laws : Prop where
  cubic : y ^ 2 = 4 * x ^ 3 + 2 * algebraMap k R u * x + algebraMap k R v
  dx : d x = y
  dy : d y = 6 * x ^ 2 + algebraMap k R u

variable {d u v x y} (h : Laws d u v x y)
include h

lemma span (W : Submodule k R) (h₁ : (1 : R) ∈ W) (hx : x ∈ W) (hd : ∀ z, d z ∈ W)
    {z} (hz : z ∈ Algebra.adjoin k ({x,y} : Set R)) : z ∈ W := by
  have pow (n : ℕ) : x ^ n ∈ W := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
    match n with
    | 0 => simpa
    | 1 => simpa
    | 2 =>
      rw [← W.smul_mem_iff (by norm_num : (6 : k) ≠ 0)]
      convert sub_mem (hd y) (W.smul_mem u h₁) using 1
      rw [h.dy, Algebra.smul_def, Algebra.smul_def,map_ofNat,mul_one,add_sub_cancel_right]
    | n+3 =>
      have ne : (((4 * (n+1) + 6 : ℕ): k)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← W.smul_mem_iff ne]
      convert sub_mem (hd (x^(n+1) * y))
        (add_mem (W.smul_mem ((2*(n+1)+1)*u) (ih (n+1) (by omega)))
          (W.smul_mem ((n+1)*v) (ih n (by omega)))) using 1
      rw [d.leibniz,d.leibniz_pow,h.dx,h.dy]
      simp only [Algebra.smul_def,map_mul,map_add,map_ofNat,map_one,map_natCast,
        Nat.add_sub_cancel]
      push_cast
      linear_combination - ((n:R) + 1) * x^n * h.cubic
  have powY (n : ℕ) : x^n * y ∈ W := by
    rw [← W.smul_mem_iff (Nat.cast_ne_zero (R := k) |>.mpr (Nat.succ_ne_zero n))]
    convert hd (x^(n+1)) using 1
    rw [d.leibniz_pow,h.dx, Nat.add_sub_cancel,Nat.cast_smul_eq_nsmul,smul_eq_mul]

  let P (a : R) := ∀ n : ℕ, a * x ^ n ∈ W ∧ a * x ^ n * y ∈ W
  suffices ∀ a, P a → P (z*a) by
    simpa using (this 1 (fun n => by rw [one_mul]; exact ⟨pow n,powY n⟩) 0).1
  induction hz using Algebra.adjoin_induction with
  | mem g hg =>
    rintro a ha n
    rcases hg with h'|h'
    · rw [h',show x * a * x^n = a * x^(n+1) by ring]
      exact ha _
    · obtain rfl : g = y := h'
      rw [show g * a * x^n = a * x^n * g by ring]
      refine ⟨(ha _).2,?_⟩
      rw [mul_assoc, ← sq,h.cubic]
      convert add_mem (add_mem (W.smul_mem (4 : k) (ha (n+3)).1)
        (W.smul_mem (2*u) (ha (n+1)).1)) (W.smul_mem v (ha n).1) using 1
      simp only [Algebra.smul_def,map_mul,map_ofNat]; ring
  | algebraMap r =>
    intro a ha n
    rw [← Algebra.smul_def,smul_mul_assoc,smul_mul_assoc]
    exact ⟨W.smul_mem r (ha n).1,W.smul_mem r (ha n).2⟩
  | add _ _ _ _ i j =>
    intro a ha n
    specialize i a ha n
    specialize j a ha n
    rw [add_mul,add_mul,add_mul]
    exact ⟨add_mem i.1 j.1,add_mem i.2 j.2⟩
  | mul _ _ _ _ i j =>
    intro a ha
    rw [mul_assoc]; exact i _ (j a ha)

/-- Reduce the differential z dt modulo exacts. -/
lemma reduce {z} (hz : z ∈ Algebra.adjoin k ({x,y} : Set R)) :
    ∃ (a b : k) (f : R), z = algebraMap k R a - algebraMap k R b * x + d f := by
  have hs : z ∈ (k ∙ (1 : R) ⊔ k ∙ x) ⊔ LinearMap.range d.toLinearMap :=
    span h _
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
      (fun _ => Submodule.mem_sup_right (LinearMap.mem_range_self d.toLinearMap _)) hz
  obtain ⟨m,hm,_,⟨f,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hs
  obtain ⟨_,ha,_,hb,rfl⟩ := Submodule.mem_sup.mp hm
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hb
  exact ⟨a,-b,f,by simp [Algebra.smul_def]⟩

end Coinvariants

namespace Cubic

variable (C : Cubic (Sp qbar)) {z : ℂ}

abbrev periods := C.pair fiber

/-- Complement of the lattice in ℂ. -/
def punctured : Set ℂ := {z | z ∉ C.periods.lattice}

lemma punctured_open : IsOpen C.punctured := C.periods.isClosed_lattice.isOpen_compl

lemma ev_punctured (hz : z ∈ C.punctured) : ∀ᶠ t in 𝓝 z, t ∈ C.punctured :=
  C.punctured_open.eventually_mem hz

lemma preconn : IsPreconnected C.punctured :=
  (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
    (Set.countable_coe_iff.mp (inferInstance : Countable C.periods.lattice))).2

lemma punctured_nonempty : C.punctured.Nonempty := (punct_off _ 0).exists

def xs (z : C.punctured) := ℘[C.periods] z.1
def ys (z : C.punctured) := ℘'[C.periods] z.1

/-- Algebra of elliptic functions polynomial in ℘, ℘′. -/
def ring : Subalgebra qbar (C.punctured → ℂ) :=
  Algebra.adjoin qbar {C.xs,C.ys}

def X : C.ring := ⟨_,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
def Y : C.ring := ⟨C.ys,Algebra.subset_adjoin (by simp)⟩

lemma generates (a : C.ring) :
    a ∈ Algebra.adjoin qbar ({C.X,C.Y} : Set C.ring) := by
  have he : C.ring.val '' {C.X,C.Y} = {C.xs,C.ys} := by rw [Set.image_insert_eq, Set.image_singleton]; rfl
  have h : a.val ∈ Algebra.adjoin qbar ({C.xs,C.ys} : Set (C.punctured → ℂ)) := a.prop
  rw [← he, Algebra.adjoin_image] at h
  obtain ⟨b,hb,e⟩ := h
  obtain rfl : b = a := Subtype.ext e
  exact hb

lemma fg : Algebra.FiniteType qbar C.ring := by
  classical
  refine ⟨⟨{C.X,C.Y},?_⟩⟩
  rw [Finset.coe_insert, Finset.coe_singleton]
  exact top_unique fun x _ => C.generates x

open Classical in
def eval (z : ℂ) : C.ring →ₐ[qbar] ℂ :=
  (Pi.evalAlgHom _ _ (if h : z ∈ C.punctured then ⟨z,h⟩ else C.punctured_nonempty.to_subtype.some)).comp C.ring.val

lemma eval_apply (hz : z ∈ C.punctured) (a : C.ring) :
    C.eval z a = a.val ⟨z,hz⟩ := by rw [eval,dite_eq_left hz]; rfl

lemma eval_ext {a b : C.ring} (h : ∀ z ∈ C.punctured, C.eval z a = C.eval z b) :
    a = b := by
  refine Subtype.ext (funext fun ⟨z,hz⟩ => ?_)
  rw [← C.eval_apply hz, ← C.eval_apply hz, h z hz]

lemma eval_X (hz : z ∈ C.punctured) : C.eval z C.X = ℘[C.periods] z :=
  C.eval_apply hz _
lemma eval_Y (hz : z ∈ C.punctured) : C.eval z C.Y = ℘'[C.periods] z :=
  C.eval_apply hz _

lemma g₂_eq : C.periods.g₂ = C.p₀ := by
  rw [periods,pair₂,eval_as_map fiber,Sp.toRingHom_pt]; rfl
lemma g₃_eq : C.periods.g₃ = C.q₀ := by
  rw [periods,pair₃,eval_as_map fiber,Sp.toRingHom_pt]; rfl

lemma cubic_ring :
    C.Y^2 = 4*C.X^3 - algebraMap qbar C.ring C.p₀ * C.X - algebraMap qbar C.ring C.q₀ := by
  apply C.eval_ext
  intro z hz
  simp only [map_pow,map_sub,map_mul,map_ofNat,C.eval_Y hz,C.eval_X hz,AlgHom.commutes]
  change _ = _ - C.p₀.val * _ - C.q₀.val
  rw [← C.g₂_eq, ← C.g₃_eq]
  exact C.periods.derivWeierstrassP_sq z hz

lemma add_off (hz : z ∈ C.punctured) {l : ℂ} (hl : l ∈ C.periods.lattice) :
    z + l ∈ C.punctured := fun h => hz (by simpa using sub_mem h hl)

lemma eval_add (hz : z ∈ C.punctured) {l : ℂ} (hl : l ∈ C.periods.lattice) :
    C.eval (z+l) = C.eval z := by
  apply AlgHom.ext
  intro a
  have hz' := C.add_off hz hl
  induction C.generates a using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with h|h
    · rw [h,C.eval_X hz',C.eval_X hz]
      exact X_eq (by simpa)
    · obtain rfl : x = C.Y := h
      rw [C.eval_Y hz',C.eval_Y hz]
      exact Y_eq (by simpa)
  | algebraMap => simp
  | add _ _ _ _ i j => rw [map_add, map_add, i,j]
  | mul _ _ _ _ i j => rw [map_mul, map_mul, i,j]

def Der (a b : C.ring) : Prop :=
  ∀ z ∈ C.punctured, HasDerivAt (fun t => C.eval t a) (C.eval z b) z

lemma Der.unique {C : Cubic (Sp qbar)} {a b b' : C.ring} (h : C.Der a b) (h' : C.Der a b') : b = b' :=
  C.eval_ext fun z hz => (h z hz).unique (h' z hz)

lemma der_X : C.Der C.X C.Y := by
  intro z hz
  rw [C.eval_Y hz]
  exact (deriv_X hz).congr_of_eventuallyEq ((C.ev_punctured hz).mono fun _ => C.eval_X)

lemma der_Y : C.Der C.Y (6 * C.X^2 + algebraMap qbar C.ring (- (C.p₀/2))) := by
  intro z hz
  rw [map_add,map_mul,map_pow,map_ofNat,C.eval_X hz,AlgHom.commutes,map_neg,
    map_div₀,map_ofNat,← sub_eq_add_neg]
  have := deriv_Y hz
  rw [C.g₂_eq] at this
  exact this.congr_of_eventuallyEq ((C.ev_punctured hz).mono fun _ => C.eval_Y)

lemma der_const (a) : C.Der (algebraMap qbar C.ring a) 0 := by
  intro z hz
  simp only [AlgHom.commutes,map_zero]
  exact hasDerivAt_const ..

section
variable {C} {a a' b b' : C.ring}

lemma Der.add (h : C.Der a a') (k : C.Der b b') : C.Der (a+b) (a'+b') := by
  intro z hz
  simp only [map_add]
  exact (h z hz).add (k z hz)

lemma Der.mul (h : C.Der a a') (k : C.Der b b') : C.Der (a*b) (a*b' + b*a') := by
  intro z hz
  simp only [map_add,map_mul]
  rw [add_comm, mul_comm]
  exact (h z hz).mul (k z hz)

end

lemma hasDer (a) : ∃ b, C.Der a b := by
  induction C.generates a using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with h|h
    · exact h.symm ▸ ⟨_, C.der_X⟩
    · obtain rfl : x = C.Y := h
      exact ⟨_, C.der_Y⟩
  | algebraMap => exact ⟨_, C.der_const _⟩
  | add _ _ _ _ i j => exact ⟨_, i.choose_spec.add j.choose_spec⟩
  | mul _ _ _ _ i j => exact ⟨_, i.choose_spec.mul j.choose_spec⟩

def D : Derivation qbar C.ring C.ring where
  toFun a := (C.hasDer a).choose
  map_add' a b := (C.hasDer _).choose_spec.unique
    ((C.hasDer a).choose_spec.add (C.hasDer b).choose_spec)
  map_smul' a b := (C.hasDer _).choose_spec.unique (by
    simpa [Algebra.smul_def] using (C.der_const a).mul (C.hasDer b).choose_spec)
  map_one_eq_zero' := (C.hasDer _).choose_spec.unique (by simpa using C.der_const 1)
  leibniz' a b := (C.hasDer _).choose_spec.unique
    ((C.hasDer a).choose_spec.mul (C.hasDer b).choose_spec)

lemma der_D (a) : C.Der a (C.D a) := (C.hasDer a).choose_spec

lemma reduce (f : C.ring) :
    ∃ (a b : qbar) (g : C.ring),
      f = algebraMap qbar C.ring a - algebraMap qbar C.ring b * C.X + C.D g := by
  have h : Coinvariants.Laws C.D (-(C.p₀/2)) (-C.q₀) C.X C.Y := by
    refine ⟨?_,(C.der_D _).unique C.der_X, (C.der_D _).unique C.der_Y⟩
    rw [C.cubic_ring,← map_ofNat (algebraMap qbar C.ring) 2, ← map_mul]
    rw [show 2 * -(C.p₀/2) = -C.p₀ by ring,map_neg,map_neg]
    ring
  exact Coinvariants.reduce h (C.generates _)

variable {C} {τ : ℍ} {w : ℂ} (h : C.Pattern fiber τ w)

def quasi (τ : ℍ) (w z : ℂ) : ℂ :=
  (L τ (z/w) + eta τ * (z/w)) / w

include h

lemma div_off (hz : z ∈ C.punctured) : z/w ∉ lat τ := by
  rw [← h.mem, mul_div_cancel₀ _ h.ne]
  exact hz

lemma deriv_quasi (hz : z ∈ C.punctured) :
    HasDerivAt (quasi τ w) (-C.eval z C.X) z := by
  rw [C.eval_X hz]
  have e := h.X (z/w)
  rw [mul_div_cancel₀ _ h.ne] at e
  rw [e]
  have ho := div_off h hz
  have ds := (hasDerivAt_id' z).div_const w
  convert! ((((L_joint ho).slice.differentiableAt.hasDerivAt.comp z ds).add
    (ds.const_mul (eta τ))).div_const w) using 1
  rw [← deriv_L_defect ho]
  ring

lemma horiz_mem : w ∈ C.periods.lattice := by
  simpa using (h.mem 1).mpr (one_lat τ)

lemma vert_mem : τ * w ∈ C.periods.lattice := by
  rw [mul_comm,h.mem]; exact tau_mem τ

lemma quasi_horiz (hz : z ∈ C.punctured) :
    quasi τ w (z+w) - quasi τ w z = eta τ / w := by
  rw [quasi,quasi,add_div z,div_self h.ne,L_one (div_off h hz)]
  ring

lemma quasi_vert (hz : z ∈ C.punctured) :
    quasi τ w (z+τ*w) - quasi τ w z = τ * (eta τ / w) - tatePeriod / w := by
  rw [quasi,quasi,add_div z,mul_div_cancel_right₀ _ h.ne,L_tau (div_off h hz)]
  ring

/-- Quasi periods for a polynomial integrand. -/
lemma primitives (f : C.ring) :
    ∃ (F : ℂ → ℂ) (a b : qbar), ∀ z ∈ C.punctured,
      HasDerivAt F (C.eval z f) z ∧
      F (z+w) - F z = a * w + b * (eta τ / w) ∧
      F (z+τ*w) - F z = a * (τ*w) + b * (τ * (eta τ / w) - tatePeriod / w) := by
  obtain ⟨a,b,g,rfl⟩ := C.reduce f
  refine ⟨fun z => a*z + b*quasi τ w z + C.eval z g, a,b,fun z hz => ⟨?_, ?_, ?_⟩⟩
  · rw [map_add,map_sub,map_mul,AlgHom.commutes,AlgHom.commutes]
    refine HasDerivAt.add ?_ (C.der_D g z hz)
    simpa [sub_eq_add_neg] using! ((hasDerivAt_id' z).const_mul (a : ℂ)).add
      ((deriv_quasi h hz).const_mul (b : ℂ))
  · dsimp only
    rw [C.eval_add hz (horiz_mem h), ← quasi_horiz h hz]
    ring
  · dsimp only
    rw [C.eval_add hz (vert_mem h), ← quasi_vert h hz]
    ring

omit h

variable (C)

/-- Base point for this algebra. -/
abbrev base := Sp.pt (algebraMap qbar C.ring)

lemma base_eval (z) : C.base.map (C.eval z).toRingHom = fiber := by
  rw [base,Sp.pt_map]
  exact congrArg Sp.pt (RingHom.ext fun x => (C.eval z).commutes x)

lemma base_ev {r} (hr : (Sp qbar).RegOn Set.univ r) :
    C.base.ev r = algebraMap qbar C.ring ((Sp.pt (.id qbar)).eval r) := by
  have : C.base = (Sp.pt (.id qbar)).map (algebraMap qbar C.ring) := by simp
  rw [this,Scheme.pt.ev_map _ _ (fun x _ => hr x trivial),
    Scheme.pt.ev_eq_eval _ (hr _ trivial)]

set_option backward.isDefEq.respectTransparency false in
lemma ring_point (d : C.Law) :
    ∃ x : d.group.pt C.base, ∀ z ∈ C.punctured,
      d.group.map _ (C.base_eval z) x = d.unif fiber z := by
  obtain ⟨a,ha,e⟩ := C.exists_point C.base (i := 2) (v := ![C.X,C.Y,1]) rfl
    (eqn_aff.mpr (by rw [C.base_ev C.rp,C.base_ev C.rq]; exact C.cubic_ring))
  refine ⟨⟨a,ha⟩,fun z hz => AGp.pt.ext ?_⟩
  rw [AGp.val_map,d.unif_val]
  change a.map _ = _
  refine C.unique_point ?_ ?_ (C.rep_e hz)
  · rw [C.π_e,Scheme.pt.pt_map,ha,C.base_eval]
  · rw [Scheme.pt.pt_map]
    convert e.map _ using 1
    funext i
    fin_cases i <;> simp [C.eval_X hz, C.eval_Y hz]

end Cubic

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
