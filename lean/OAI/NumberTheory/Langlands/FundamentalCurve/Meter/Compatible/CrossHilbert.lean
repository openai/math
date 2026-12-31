module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FormsCross

/-!
# Stable height from independent inner products

We turn the cross kernel into a rational PSD space. Rather than using a
free vector space, observe the rows of the kernel already form a subspace
(add points on independent columns). For size, index only by points with
faithful action.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Compatible
open Forms Shadow CategoryTheory

variable {k W : Type} [Field k] {P : Pool W}
  {d : Model k P} {R S : CommAlgCat.{0} k}

private structure Part (m : Meter k d.R) where
  A : Subalgebra k d.R
  comm : ∀ x y : A, x*y = y*x
  rat : ∀ x : A, m.rat x

variable {m : Meter k d.R}

private def Part.ring (D : Part m) : CommAlgCat.{0} k :=
  letI : CommRing D.A := { (inferInstance : Ring D.A) with mul_comm := D.comm }
  .of k D.A

private def Part.inc (D : Part m) : D.ring →ₐ[k] d.R := D.A.val

private lemma Part.ok (D : Part m) : m.Rational D.inc := D.rat

private lemma exists_part {ρ : R →ₐ[k] d.R} (hr : m.Rational ρ) :
    ∃ (D : Part m) (f : R ⟶ D.ring), ∀ x, D.inc (f x) = ρ x := by
  let D : Part m := {
    A := ρ.range
    comm := by
      rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
      apply Subtype.ext
      change ρ x * ρ y = ρ y * ρ x
      rw [← map_mul, ← map_mul, mul_comm]
    rat := by
      rintro ⟨_, x, rfl⟩
      exact hr x }
  let : CommRing D.A := { (inferInstance : Ring D.A) with mul_comm := D.comm }
  exact ⟨D, CommAlgCat.ofHom (ρ.rangeRestrict : R →ₐ[k] D.ring), fun _ => rfl⟩

variable [Points k]

private structure Atom (m : Meter k d.R) where
  D : Part m
  p : Phi D.ring

private def row (m : Meter k d.R) (ρ : R →ₐ[k] d.R) :
    Phi R →ₗ[ℚ] Atom m → ℝ where
  toFun p x := m.cross d ρ x.D.inc p x.p
  map_add' p q := by funext x; simp
  map_smul' a p := by funext x; simp

variable (h : m.Compatible d)
  {ρ : R →ₐ[k] d.R} {σ : S →ₐ[k] d.R}

include h in
private lemma row_map (hr : m.Rational ρ) (hs : m.Rational σ)
    (f : R ⟶ S) (a : P.Move) (hf : ∀ x, σ (f x) = d.move a (ρ x)) (p : Phi R) :
    row m σ (Phi.map f p) = row m ρ p :=
  funext fun x => h.cross_map hr x.D.ok hs f a hf p x.p

private def span (h : m.Compatible d) : Submodule ℚ (Atom m → ℝ) where
  carrier := {x | ∃ (R : CommAlgCat.{0} k) (ρ : R →ₐ[k] d.R), m.Rational ρ ∧
    x ∈ Set.range (row m ρ)}
  zero_mem' := by
    obtain ⟨R, ρ, hr⟩ := h.exists_rat
    exact ⟨_, _, hr, 0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨R, ρ, hr, p, rfl⟩ ⟨S, σ, hs, q, rfl⟩
    have hj := h.rat_pair hr hs
    exact ⟨_, _, hj, _, (map_add _ _ _).trans (congrArg₂ (·+·)
      (row_map h hr hj _ _ (pair_left _ _ _) p)
      (row_map h hs hj _ _ (pair_right _ _ _) q))⟩
  smul_mem' := by
    rintro a _ ⟨R, ρ, hr, p, rfl⟩
    exact ⟨_, _, hr, _, map_smul _ _ _⟩

private def v (h : m.Compatible d) (hr : m.Rational ρ) : Phi R →ₗ[ℚ] span h :=
  LinearMap.codRestrict _ (row m ρ) fun p => ⟨_, _, hr, p, rfl⟩

private lemma v_map (hr : m.Rational ρ) (hs : m.Rational σ)
    (f : R ⟶ S) (a : P.Move) (hf : ∀ x, σ (f x) = d.move a (ρ x)) (p : Phi R) :
    v h hs (Phi.map f p) = v h hr p :=
  Subtype.ext (row_map h hr hs f a hf p)

private def e (h : m.Compatible d) (i : Atom m) : span h :=
  v h i.D.ok i.p

private lemma e_surj : Function.Surjective (e h) := by
  rintro ⟨_, R, ρ, hr, p, rfl⟩
  obtain ⟨D, f, hf⟩ := exists_part hr
  exact ⟨⟨D, Phi.map f p⟩, v_map h hr D.ok f 1 (by simpa only [Model.move_one]) p⟩

private def b (h : m.Compatible d) (x : span h) : span h →ₗ[ℚ] ℝ where
  toFun y := y.val ((e_surj h x).choose)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma b_e (x : span h) (j : Atom m) : b h x (e h j) = x.val j := by
  let i := (e_surj h x).choose
  have hi : e h i = x := (e_surj h x).choose_spec
  calc
    _ = (e h i).val j := h.cross_comm j.D.ok i.D.ok j.p i.p
    _ = _ := by rw [hi]

private lemma b_comm (x y : span h) : b h x y = b h y x := by
  obtain ⟨i, rfl⟩ := e_surj h x
  obtain ⟨j, rfl⟩ := e_surj h y
  rw [b_e, b_e]
  exact h.cross_comm i.D.ok j.D.ok i.p j.p

private def q (h : m.Compatible d) : RatPSD (span h) where
  bil := {
    toFun := b h
    map_add' x y := by
      ext z
      rw [LinearMap.add_apply, b_comm, map_add, b_comm _ z, b_comm _ z]
    map_smul' a x := by
      ext y
      rw [LinearMap.smul_apply, b_comm, map_smul, b_comm _ y]
      rfl }
  comm := b_comm h
  nonneg_diag x := by
    obtain ⟨i, rfl⟩ := e_surj h x
    change 0 ≤ b h _ _
    rw [b_e]
    exact h.cross_nonneg i.D.ok _

private lemma bil_v (hr : m.Rational ρ) (hs : m.Rational σ) (p : Phi R) (p' : Phi S) :
    (q h).bil (v h hr p) (v h hs p') = m.cross d ρ σ p p' := by
  obtain ⟨D, f, hf⟩ := exists_part hs
  have hf' : ∀ x, D.inc (f x) = d.move 1 (σ x) := by simpa only [Model.move_one]
  rw [← v_map h hs D.ok f _ hf']
  change b h _ (e h ⟨D, _⟩) = _
  rw [b_e]
  change m.cross d ρ D.inc p (Phi.map f p') = _
  rw [h.cross_comm hr D.ok, h.cross_map hs hr D.ok f _ hf', h.cross_comm hs hr]

private def rot (m : Meter k d.R) : (Atom m → ℝ) →ₗ[ℚ] (Atom m → ℝ) where
  toFun x j := x ⟨j.D, -Phi.i j.p⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include h in
private lemma rot_row (hr : m.Rational ρ) (p : Phi R) :
    rot m (row m ρ p) = row m ρ (Phi.i p) := by
  funext j
  change m.cross d ρ j.D.inc p (-Phi.i j.p) = _
  rw [← h.cross_i hr j.D.ok, map_neg, Phi.i_i, neg_neg]
  rfl

private def turn (h : m.Compatible d) : span h →ₗ[ℚ] span h :=
  (rot m).restrict (by
    rintro _ ⟨R, ρ, hr, p, rfl⟩
    exact ⟨_, _, hr, _, (rot_row h hr p).symm⟩)

private lemma turn_v (hr : m.Rational ρ) (p : Phi R) :
    turn h (v h hr p) = v h hr (Phi.i p) :=
  Subtype.ext (rot_row h hr p)

private local instance quarter : Quarter (span h) where
  turn := turn h
  turn_turn x := by
    obtain ⟨i, rfl⟩ := e_surj h x
    unfold e
    rw [turn_v, turn_v, Phi.i_i, map_neg]

private local instance : (q h).TurnInvariant where
  eval_turn' x := by
    change (q h).bil (turn h x) (turn h x) = (q h).bil x x
    obtain ⟨i, rfl⟩ := e_surj h x
    unfold e
    rw [turn_v, bil_v, bil_v]
    exact h.cross_i i.D.ok i.D.ok ..

open Classical in
private def model (h : m.Compatible d) : Realization d where
  E := (q h).H
  v ρ := if hr : m.Rational ρ then ((q h).of.comp (v h hr)).toAddMonoidHom else 0

private lemma model_v (hr : m.Rational ρ) (p : Phi R) :
    (model h).v ρ p = (q h).of (v h hr p) := by
  dsimp only [model]
  rw [dite_eq_left hr]
  rfl

private lemma realizes : m.Realizes d (model h) where
  dense := by
    apply (q h).denseRange_of.mono
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, rfl⟩ := e_surj h x
    exact ⟨_, _, i.D.ok, _, model_v h i.D.ok _⟩
  comp hr f p := by
    rw [model_v h (hr.comp f), model_v h hr,
      v_map h (hr.comp f) hr f 1 (fun x => (d.move_one _).symm)]
  move hr a p := by
    rw [model_v h (h.rat_move hr a), model_v h hr]
    congr 1
    simpa using v_map h hr (h.rat_move hr a) (𝟙 _) a (fun _ => rfl) p
  turn hr p := by
    rw [model_v h hr, model_v h hr, ← turn_v]
    exact (q h).of_turn _
  bound hr p := by
    rw [model_v h hr]
    erw [(q h).norm_of_sq, ← RatPSD.bil_diag, bil_v]
    exact h.cross_le hr p
  inner hr hs ht f g a b hab hf hg p p' := by
    rw [model_v h hr, model_v h hs]
    erw [(q h).re_inner, (q h).inner_of, bil_v]
    exact h.cross_eq hr hs ht f g a b hab hf hg p p'

include h in
/-- A move-compatible meter has a stable space. -/
lemma hasSt : m.HasSt d := m.hasSt_of d (realizes h)

section
variable [m.HasSt d]

open scoped InnerProductSpace

include h

lemma inner_v (hr : m.Rational ρ) (hs : m.Rational σ) (p : Phi R) (p' : Phi S) :
    (⟪m.v d ρ p, m.v d σ p'⟫_ℂ).re = m.cross d ρ σ p p' :=
  hr.v_inner d hs (h.rat_pair hr hs)
    (left R S) (right R S) _ _ P.fork.apart (pair_left _ _ _) (pair_right _ _ _) p p'

/-- Stable vector has representatives with ordinary cost as near optimal as desired. -/
lemma exists_near (hr : m.Rational ρ) (p : Phi R) {c : ℝ}
    (hc : ‖m.v d ρ p‖ ^ 2 < c) :
    ∃ (S : CommAlgCat.{0} k) (σ : S →ₐ[k] d.R) (p' : Phi S),
      m.Rational σ ∧ m.v d σ p' = m.v d ρ p ∧ m.q σ p' < c := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)] at hc
  simp only [RCLike.re_to_complex] at hc
  rw [h.inner_v hr hr] at hc
  obtain ⟨S, σ, p', hs, he, hc⟩ := h.cross_density hr p hc
  refine ⟨_, _, _, hs, ?_, hc⟩
  have h1 := he hs p'
  have h2 := he hr p
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [inner_sub_right, inner_sub_left, inner_sub_left]
  simp only [RCLike.re_to_complex]
  rw [Complex.sub_re, Complex.sub_re, Complex.sub_re,
    h.inner_v hs hs, h.inner_v hr hs, h.inner_v hs hr, h.inner_v hr hr, h1, h2]
  ring

end
