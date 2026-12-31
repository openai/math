module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Basic

/-!
# Exchange with loss of precision

`Flutter`: exchange gauges can be transported across the square after applying
the given ring map (typically dropping a couple of digits). `Hush` on the second
tag: sufficient for uniqueness after applying the given ring map.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Gauge (matrix)
open Step

variable {R S : Type} [CommRing R] [CommRing S]

def Flutter (f : R →+* S) (γ α : R) : Prop :=
  ∀ {n : ℕ} {E : Type} {x y : Step n E} {d d' : Square n E R},
  d.Valid x y γ α → d'.Valid x y γ α →
  ∀ {P : x.Edge γ} {Q : y.Edge α}, P.dst * d.g = d'.g * Q.src →
  ∃ U V, (d.map f).Coheres (d'.map f)
    (Edge.map f rfl P) (Edge.map f rfl Q) U V

def Hush (f : R →+* S) (α : R) : Prop :=
  ∀ ⦃x y⦄, α * x = α * y → f x = f y

variable {n : ℕ} {E : Type} {x y : Step n E} {f : R →+* S} {γ α : R}

lemma Hush.shrink (h : Hush f α) {B C : MatFamily n E R}
    (eq : y.shrink α * B = y.shrink α * C) :
    MatFamily.map f B = MatFamily.map f C := by
  have z : α • B = α • C := by
    simpa only [← mul_assoc, rev_shrink_mul_shrink, smul_mul_assoc, one_mul] using
      congrArg (y.rev.shrink α * ·) eq
  ext e i j
  exact h (congrArg (fun Z => Z e i j) z)

lemma Hush.across (h : Hush f α) {B C : MatFamily n E R}
    (eq : y.shrink α * C = B * y.shrink α) :
    y.Across (f α) (MatFamily.map f B) (MatFamily.map f C) := by
  unfold Across SemiconjBy
  simp only [← map_shrink, ← map_mul, eq, true_and]
  apply h.shrink (y := y)
  rw [← mul_assoc, ← mul_assoc, eq, mul_assoc B, shrink_mul_shrink_rev,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

lemma Hush.edge (h : Hush f α) {U U' : y.Edge α} (hs : U.src = U'.src) :
    Gauge.map f U.dst = Gauge.map f U'.dst := by
  apply Gauge.matrix_injective
  rw [Gauge.matrix_map, Gauge.matrix_map]
  apply h.shrink (y := y)
  rw [U.across.1, U'.across.1, hs]

lemma Hush.unique (h : Hush f α) {d d' : Square n E R}
    {P : x.Edge γ} {Q U U' : y.Edge α} {V V' : x.Edge γ}
    (e : d.Coheres d' P Q U V) (e' : d.Coheres d' P Q U' V') :
    Edge.map f rfl U = Edge.map f rfl U' ∧ Edge.map f rfl V = Edge.map f rfl V' := by
  have hs : U.src = U'.src := mul_left_cancel (e.a.symm.trans e'.a)
  have ht : V.dst = V'.dst := mul_right_cancel (e.c.trans e'.c.symm)
  refine ⟨Edge.ext (congrArg (Gauge.map f) hs) (h.edge hs), Edge.ext ?_ (congrArg (Gauge.map f) ht)⟩
  rw [Edge.src_map, Edge.src_map]
  apply mul_left_cancel (a := Gauge.map f d'.b)
  rw [← map_mul, ← map_mul, ← e.b, ← e'.b, map_mul, map_mul, h.edge hs]

/-- Two-letter Hartogs across a lowering map. -/
def Stutter (f : R →+* S) (γ α : R) : Prop :=
  ∀ ⦃a b⦄, γ * a = b * α →
    ∃ c, f a = c * f α ∧ f b = f γ * c

lemma Stutter.symm (h : Stutter f γ α) : Stutter f α γ := by
  intro a b hab
  obtain ⟨c, hb, ha⟩ := h (a := b) (b := a) (by rw [mul_comm, ← hab, mul_comm])
  exact ⟨c, ha.trans (mul_comm ..), hb.trans (mul_comm ..)⟩

lemma Stutter.weaken (h : Stutter f γ α) (p q : Prop) [Decidable p] [Decidable q] :
    Stutter f (if p then γ else 1) (if q then α else 1) := by
  split
  · split
    · exact h
    intro a b hab
    refine ⟨f a, by simp, ?_⟩
    rw [← map_mul, hab, mul_one]
  intro a b hab
  refine ⟨f b, ?_, by simp⟩
  rw [← map_mul, ← hab, one_mul]

lemma Stutter.rung (h : Stutter f γ α) {A B : MatFamily n E R}
    (e : x.shrink γ * A = B * y.shrink α) :
    ∃ Z, MatFamily.map f A = Z * y.shrink (f α) ∧
      MatFamily.map f B = x.shrink (f γ) * Z := by
  choose C ha hb using fun d i j =>
    h.weaken (x.High d i) (y.High d j) (a := A d i j) (b := B d i j)
      (by simpa [shrink] using congrArg (fun Z => Z d i j) e)
  refine ⟨fun d => Matrix.of (C d), ?_, ?_⟩
  · ext d i j
    simpa [shrink, apply_ite f] using! ha d i j
  · ext d i j
    simpa [shrink, apply_ite f] using! hb d i j

variable {l r g g' : Gauge n E R}

private lemma Stutter.mid (h : Stutter f γ α)
    (e : matrix l * two x y γ α g = two x y γ α g' * matrix r) :
    ∃ u v,
      x.shrink (f γ) * u = matrix (Gauge.map f l) * x.shrink (f γ) ∧
      y.shrink (f α) * matrix (Gauge.map f r) = v * y.shrink (f α) ∧
      u * matrix (Gauge.map f g) = matrix (Gauge.map f g') * v := by
  have ee : x.shrink γ * (matrix g' * y.shrink α * matrix r) =
      (matrix l * x.shrink γ * matrix g) * y.shrink α := by
    simpa only [two, mul_assoc] using e.symm
  obtain ⟨Z,hv,hu⟩ := h.rung ee
  simp only [map_mul, ← Gauge.matrix_map, map_shrink] at hv hu
  refine ⟨Z * matrix (Gauge.map f g)⁻¹, matrix (Gauge.map f g')⁻¹ * Z, ?_, ?_, ?_⟩
  · rw [← mul_assoc, ← hu, mul_assoc, Gauge.matrix_mul_matrix_inv, mul_one]
  · rw [mul_assoc, ← hv, mul_assoc (matrix (Gauge.map f g')), drop_matrix]
  · rw [mul_assoc, Gauge.matrix_inv_mul_matrix, mul_one, drop_matrix_inv]

private lemma Hush.inverse (h : Hush f γ)
    {u u' : MatFamily n E R}
    (hu : x.shrink γ * u = matrix l * x.shrink γ)
    (hu' : x.shrink γ * u' = matrix l⁻¹ * x.shrink γ) :
    ∃ w, matrix w = MatFamily.map f u := by
  refine ⟨Gauge.ofMatrix (MatFamily.map f u) (MatFamily.map f u') ?_ ?_, rfl⟩
  all_goals
    rw [← map_mul, ← map_one (MatFamily.map f)]
    apply h.shrink (y := x)
    rw [← mul_assoc, mul_one]
  · rw [hu, mul_assoc, hu', drop_matrix_inv]
  · rw [hu', mul_assoc, hu, drop_matrix]

private lemma edged (h : Hush f γ) (k : Hush f α) {u v u' : MatFamily n E R}
    (hu : x.shrink γ * u = matrix l * x.shrink γ)
    (hu' : x.shrink γ * u' = matrix l⁻¹ * x.shrink γ)
    (hv : y.shrink α * matrix r = v * y.shrink α)
    (e : u * matrix g = matrix g' * v) :
    ∃ (P : x.Edge (f γ)) (Q : y.Edge (f α)),
      P.src = Gauge.map f l ∧ Q.dst = Gauge.map f r ∧
      P.dst * Gauge.map f g = Gauge.map f g' * Q.src := by
  obtain ⟨w, hw⟩ := h.inverse hu hu'
  let z := (Gauge.map f g')⁻¹ * (w * Gauge.map f g)
  have hz : matrix z = MatFamily.map f v := by
    rw [show z = _ * _ from rfl, map_mul, map_mul, hw, Gauge.matrix_map, ← map_mul, e,
      map_mul, ← Gauge.matrix_map, drop_matrix]
  refine ⟨Edge.mk (Gauge.map f l) w ?_, Edge.mk z (Gauge.map f r) ?_, rfl, rfl, (mul_inv_cancel_left ..).symm⟩
  · rw [hw, Gauge.matrix_map]
    exact h.across hu
  · rw [hz, Gauge.matrix_map]
    exact k.across hv

variable {T : Type} [CommRing T] {i : S →+* T}

lemma Stutter.edges (h : Stutter f γ α)
    (hy : Hush i (f α)) (hx : Hush i (f γ))
    (e : matrix l * two x y γ α g = two x y γ α g' * matrix r) :
    ∃ (P : x.Edge ((i.comp f) γ)) (Q : y.Edge ((i.comp f) α)),
      P.src = Gauge.map (i.comp f) l ∧ Q.dst = Gauge.map (i.comp f) r ∧
      P.dst * Gauge.map (i.comp f) g = Gauge.map (i.comp f) g' * Q.src := by
  have e' : matrix l⁻¹ * two x y γ α g' = two x y γ α g * matrix r⁻¹ := by
    simpa only [mul_assoc, Gauge.matrix_mul_matrix_inv, mul_one, drop_matrix] using
      congrArg (fun X => matrix l⁻¹ * (X * matrix r⁻¹)) e.symm
  obtain ⟨u,v,hu,hv,mid⟩ := h.mid e
  obtain ⟨u',_,hu',_⟩ := h.mid e'
  rw [map_inv] at hu'
  have res := edged hx hy hu hu' hv mid
  exact res

lemma Stutter.flutter (h : Stutter f γ α)
    (hx : Hush i (f γ)) (hy : Hush i (f α)) :
    Flutter (i.comp f) γ α := by
  intro n E x y d d' hd hd' P Q mid
  have he := two_edges mid
  rw [hd.two_eq, hd'.two_eq] at he
  let l := d'.a⁻¹ * (P.src * d.a)
  let r := d'.c * Q.dst * d.c⁻¹
  have he' : matrix l * two y x α γ d.b = two y x α γ d'.b * matrix r := by
    simpa only [l, r, map_mul, mul_assoc, Gauge.matrix_mul_matrix_inv, mul_one, drop_matrix] using
      congrArg (fun X => matrix d'.a⁻¹ * (X * matrix d.c⁻¹)) he
  obtain ⟨U,V,hs,ht,e⟩ := h.symm.edges hx hy he'
  refine ⟨U,V,?_,?_,e,?_⟩
  · simp only [Square.map, Edge.dst_map, Edge.src_map, ← map_mul, mid]
  · simp only [Square.map, Edge.src_map, hs, ← map_mul, l, mul_inv_cancel_left]
  · simp only [Square.map, Edge.dst_map, ht, ← map_mul, r, inv_mul_cancel_right]

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
