module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Stroke
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Map

/-!
# Moving a pivot

We construct a hinge: a gauge fixing the predecessor and moving
the output modification by a specified change of the shear.
Depth of hinge is controlled by depth of the change. If the change
is divisible by a second tag (compatibly with the depth cost)
then the hinge fixes any other neighbor by a modification along
that tag.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil

variable {n : ℕ} {E A R A' R' : Type}
  [CommRing A] [CommRing R] [Algebra A R]
  [CommRing A'] [CommRing R'] [Algebra A' R']
variable {s : Step n E} {L M : Coset n E A R} {z : Rˣ}
  {f : Gauge n E R} {a : s.UpperIdx → A}

/-- Exact pivot record. -/
structure Pivot (s : Step n E) (z : Rˣ) (L M : Coset n E A R)
    (f : Gauge n E R) (a : s.UpperIdx → A) : Prop where
  pre : Coset.mk A f = L
  post : Coset.mk A (s.stroke z f a) = M

lemma Pivot.act (h : Pivot s z L M f a) (g) :
    Pivot s z (g • L) (g • M) (g * f) a := by
  rw [← h.pre,← h.post,Coset.smul_mk,Coset.smul_mk]
  exact ⟨rfl, by simp only [Step.stroke,mul_assoc]⟩


lemma act_modifies (h : s.Modifies z L M) (g : Gauge n E R) :
    s.Modifies z (g • L) (g • M) := by
  obtain ⟨x,rfl,rfl⟩ := h
  exact ⟨g*x,rfl,by rw [Coset.smul_mk,mul_assoc]⟩

lemma Pivot.transport (h : Pivot s z L M f a)
    (r : A →+* A') (g : R →+* R') (sq : ∀ x, g (algebraMap A R x) = algebraMap A' R' (r x))
    {z'} (hz : Units.map g.toMonoidHom z = z') :
    Pivot s z' (Coset.map r g sq L) (Coset.map r g sq M) (Gauge.map g f) (fun i => r (a i)) := by
  rw [← h.pre,← h.post,Coset.map_mk,Coset.map_mk]
  refine ⟨rfl, ?_⟩
  simp only [Step.stroke,map_mul,Step.map_diag,hz,Step.map_upper,sq]

def hinge (s : Step n E) (f : Gauge n E R) (e : s.UpperIdx → A) :=
  f * Gauge.map (algebraMap A R) (s.upper e) * f⁻¹

lemma Pivot.fixes (h : Pivot s z L M f a) (e : s.UpperIdx → A) :
    hinge s f e • L = L := by
  rw [← h.pre, Coset.smul_mk, hinge, inv_mul_cancel_right, Coset.mk_mul_map]

lemma Pivot.shift (h : Pivot s z L M f a) {t : A} (hz : algebraMap A R t = z.val)
    {d e : s.UpperIdx → A} (dv : ∀ i, t ∣ d i - e i) :
    Pivot s z L (hinge s f e • M) f (a+d) := by
  refine ⟨h.pre, ?_⟩

  have dv' : ∀ i, t ∣ (a+d) i - (a+e) i := fun i => by simpa using dv i
  rw [s.mk_stroke_eq_of_dvd hz dv', ← h.post,Coset.smul_mk, add_comm a e]
  simp only [hinge,Step.stroke,Step.upper_add,map_mul,mul_assoc,inv_mul_cancel_left]

lemma upper_small (s : Step n E) {J : Ideal A} {e : s.UpperIdx → A} (he : ∀ i, e i ∈ J) :
    Gauge.Congr J (s.upper e) 1 := by
  rw [← s.upper_zero]
  exact s.congr_upper J (fun i => by simpa using he i)

lemma hinge_depth (s : Step n E) (f : Gauge n E R) {I : Ideal R} {e : s.UpperIdx → A}
    (he : ∀ i, e i ∈ I.comap (algebraMap A R)) :
    Gauge.Congr I (hinge s f e) 1 := by
  simp [Gauge.Congr, hinge, show (Gauge.map (Ideal.Quotient.mk I))
    (Gauge.map (algebraMap A R) (s.upper e)) = _ from
      (Gauge.congr_map _).mpr (upper_small s he)]

-- Stabilization

open Step

private lemma src {t : A} {x : Gauge n E A} (cx : Gauge.Congr (Ideal.span {t}) x 1) :
    ∃ u : s.Edge t, Edge.src u = x := by
  apply (Edge.exists_src_iff _).mpr
  have aux : ∃ u : s.Edge t, Edge.src u = 1 := ⟨1,map_one _⟩
  intro i
  simpa using dvd_add (Ideal.mem_span_singleton.mp
      (Gauge.congr_iff.mp cx s.factor i.1 i.2))
    ((Edge.exists_src_iff _).mp aux i)

private lemma dst {t : A} {x : Gauge n E A} (cx : Gauge.Congr (Ideal.span {t}) x 1) :
    ∃ u : s.Edge t, Edge.dst u = x := by
  obtain ⟨u,rfl⟩ := src (s := s.rev) cx
  exact ⟨Edge.mk _ _ (across_rev.mp u.across),rfl⟩

lemma fixes_neighbor (s' : Step n E) {w : Rˣ} {t : A} (hz : algebraMap A R t = w.val)
    (hn : s'.Modifies w (Coset.mk A f) M ∨ s'.Modifies w M (Coset.mk A f))
    {e : s.UpperIdx → A} (he : ∀ i, t ∣ e i) :
    hinge s f e • M = M := by
  let g := hinge s f e
  let G := Gauge.map (algebraMap A R) (n := n) (E := E)
  have pull (y) (hy : Coset.mk A y = Coset.mk A f) :
      ∃ x, Gauge.Congr (Ideal.span {t}) x 1 ∧ g * y = y * G x := by
    obtain ⟨b,rfl⟩ := Coset.mk_eq_mk.mp hy.symm
    refine ⟨b⁻¹ * s.upper e * b, ?_, ?_⟩
    · have hu := upper_small s (fun i => Ideal.mem_span_singleton.mpr (he i))
      simpa using ((Gauge.Congr.refl _ b⁻¹).mul hu).mul (.refl _ b)
    · simp [G,g,hinge,mul_assoc]
  change g • M = _
  rcases hn with ⟨y,hy,rfl⟩ | ⟨y,rfl,hy⟩
  · obtain ⟨x,cx,hx⟩ := pull _ hy
    obtain ⟨u,rfl⟩ := src (s := s') cx
    rw [Coset.smul_mk, ← mul_assoc, hx]
    exact s'.mk_mul_edge hz u y

  · obtain ⟨x,cx,hx⟩ := pull _ hy
    obtain ⟨u,rfl⟩ := dst (s := s') cx
    unfold G at hx
    rw [← mul_assoc, mul_assoc y, ← s'.diag_edge hz, ← mul_assoc y, mul_left_inj] at hx
    rw [Coset.smul_mk,hx,Coset.mk_mul_map]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil
