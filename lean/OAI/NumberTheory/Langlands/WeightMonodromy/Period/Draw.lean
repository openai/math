module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Projected
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Moor
public import OAI.NumberTheory.Langlands.FRep.TraceDefs
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Scaled
import OAI.NumberTheory.Langlands.FinPlace.OverPrime

/-!
# Descent to a sheet

Descend a representation and a coordinate system for a quotient to
sheet data. We keep enough compatibility to transport the probes and
local identities.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open _root_.Matrix _root_.Filter Module

variable {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)) (σ : AlgClosure ℚ →+* QpBar p)
    (E : LField) (d : ℕ)

/-- A sheet descending X. -/
structure Draw where
  s : Sheet E (AbsGal F) d
  j : s.K →+* QpBar p
  iso : Isometry j
  emb (x : E) : j (s.codec.emb x) = σ (E.emb x)
  b : Basis (Fin d) (QpBar p) X
  action (a) : (j.comp s.ι).mapMatrix (s.A a) = X.toMatrix b a

variable {X σ E d}

namespace Draw

open ArithmeticGeometry.Langlands

variable (D : Draw X σ E d)

/-- Embedding of the local integers into the coefficient field. -/
abbrev i := D.j.comp D.s.ι

lemma injective_i : Function.Injective D.i := D.j.injective.comp Subtype.val_injective

lemma injective_mapMatrix :
    Function.Injective (D.i.mapMatrix : BoxMat d _ →+* _) :=
  Matrix.map_injective D.injective_i

lemma ell : D.s.ell = p := PEmbedding.resChar_eq ⟨D.j, D.iso⟩

variable [NumberField F]

lemma unram (u) (h : X.UnramifiedAt u) (a) (ha : a ∈ AbsGal.inertia _) :
    D.s.A (u.loc.galMap a) = 1 := by
  have e : X.ρ (u.loc.galMap a) = 1 := h a ha
  apply D.injective_mapMatrix
  rw [map_one, i, D.action, X.toMatrix_apply, e, LinearMap.toMatrix_one]

open _root_.NumberField in
lemma trace_at (u) (h : X.UnramifiedAt u)
    (t : 𝓞 E) (ht : X.aFrobTrace u = σ (E.emb t)) (a)
    (ha : AbsGal.degree _ a = Multiplicative.ofAdd 1) :
    (D.s.A (u.loc.galMap a)).trace = D.s.codec.int t := by
  rw [← div_mul_cancel a (AbsGal.aFrob u.Comp), map_mul, map_mul, D.unram u h, one_mul]
  · apply D.injective_i
    have : D.i (D.s.codec.int t) = _ := D.emb t
    rw [this, ← ht, FRep.aFrobTrace, X.char_eq_trace_toMatrix D.b,
      ← D.action, FinPlace.aFrob]
    exact AddMonoidHom.map_trace ..
  · rw [AbsGal.mem_inertia, map_div, ha, AbsGal.degree_aFrob, div_self']

end Draw

variable {V Y : Type} [AddCommGroup V] [Module (QpBar p) V]
    [AddCommGroup Y] [Module (QpBar p) Y]

lemma adapt_display (c : Basis (Fin d) (QpBar p) V)
    (π : V →ₗ[QpBar p] Y) (ho : Function.Surjective π) (R : End (QpBar p) Y) :
    ∃ c', ∃ co : Finset (Fin d), Display c' π co ∧
      (∃ t, Adapted c' (Submodule.comap π (LinearMap.range R)) t) ∧
      ∀ T, Stable c T → Stable c' T := by
  obtain ⟨c', s, t, hs, ht, h⟩ := adapt_two c (W := π.ker)
    (U := Submodule.comap π (LinearMap.range R)) (LinearMap.ker_le_comap _)
  exact ⟨_, sᶜ, ⟨ho, by rwa [compl_compl]⟩, ⟨_, ht⟩, h⟩

/-- D has coordinates adapted for probing the action L and the polynomial R
on the quotient. -/
def Draw.Supports (D : Draw X σ E d) (L R : End (QpBar p) Y) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (QpBar p) V)
    (c : Basis (Fin d) (QpBar p) V), ∃ π T,
    Projected D.s D.j c π T L ∧ ∃ t, Adapted c (Submodule.comap π (LinearMap.range R)) t

def MoorAccess : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (σ : AlgClosure ℚ →+* QpBar p) (E : LField),
    Nonempty (Moor σ E)

lemma stable_iff_matrix (c : Basis (Fin d) (QpBar p) V) (T : End (QpBar p) V) :
    Stable c T ↔ ∀ i j, ‖LinearMap.toMatrix c c T i j‖ ≤ 1 := by
  simp only [LinearMap.toMatrix_apply]
  rfl

lemma eventually_draw [NumberField F] (hma : MoorAccess)
    (σ : AlgClosure ℚ →+* QpBar p)
    (hc : X.IsContinuous) (hs : X.Simple)
    {c : Basis (Fin d) (QpBar p) V} {π : V →ₗ[QpBar p] Y} {co : Finset (Fin d)}
    (b : Basis (Fin d) (QpBar p) X) (hb : ∀ a, Stable b (X.ρ a))
    (T N : End (QpBar p) V) (L : End (QpBar p) Y)
    (hd : Display c π co)
    (ht : ∀ x, π (T x) = L (π x)) (hz : ∀ x, π (N x) = 0)
    (ht' : Stable c T) (hn' : Stable c N) (hn : N ^ d = 0)
    (S : Finset (QpBar p)) :
    ∀ᶠ E : LField in atTop, ∃ D : Draw X σ E d,
      D.b = b ∧ Projected D.s D.j c π T L ∧
      D.i.mapMatrix D.s.N = LinearMap.toMatrix c c N ∧ ↑S ⊆ Set.range D.j := by
  rw [stable_iff_matrix] at ht' hn'
  filter_upwards [eventual_fieldData b σ hc hs (fun a => (stable_iff_matrix _ _).mp (hb a)),
    Moor.eventual_matrix σ (LinearMap.toMatrix c c T) ht',
    Moor.eventual_matrix σ (LinearMap.toMatrix c c N) hn',
    eventually_all.mpr fun x : S => Moor.eventual σ x.val] with E hF hT hN hS
  obtain ⟨m⟩ := hma p σ E
  obtain ⟨A⟩ := hF m
  obtain ⟨Φ, hΦ⟩ := hT m
  obtain ⟨M, hM⟩ := hN m
  change m.i.mapMatrix _ = _ at hΦ hM
  have hi : Function.Injective (m.i.mapMatrix : BoxMat d _ →+* _) :=
    Matrix.map_injective m.injective_i
  let s : Sheet E (AbsGal F) d := {
    A with
    K := m.K
    codec := m.codec
    co := co
    Φ := Φ
    N := M
    N_nil := hi (by rw [map_pow, hM, LinearMap.toMatrix_pow, hn, map_zero, map_zero])
    proj_N := hi (by rw [map_mul, mapMatrix_proj, hM, map_zero]; exact hd.proj_zero hz)
    proj_Φ := hi (by rw [map_mul, map_mul, mapMatrix_proj, hΦ]; exact hd.proj_stable ht)
  }
  exact ⟨⟨s, m.j, m.isometry_j, m.j_emb, b, A.A_eq⟩, rfl, ⟨hd, hΦ, ht⟩, hM,
    fun x hx => hS ⟨x, hx⟩ m⟩

variable [NumberField F] {p' : ℕ} [Fact p'.Prime]
    (X σ) (X' : FRep (QpBar p') (AbsGal F)) (σ' : AlgClosure ℚ →+* QpBar p')

open _root_.NumberField

/-- Arithmetic compatibility, before descent. -/
def Link (α : ℕ) (E : LField) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u : FinPlace F in cofinite,
    X.UnramifiedAt u ∧ X'.UnramifiedAt u ∧
      (u.q.Prime → ∃ t : 𝓞 E,
        X.aFrobTrace u = σ (E.emb t) ∧ X'.aFrobTrace u = σ' (E.emb t) ∧
        ∀ τ : E →+* ℂ, ‖τ t‖ ≤ C * (u.q : ℝ) ^ α)

variable {X X' σ σ'} {α : ℕ}

lemma eventually_link (hx : X.FinitelyRamified) (hx' : X'.FinitelyRamified)
    (ht : X.SameTrace σ X' σ')
    {E₀ : IntermediateField ℚ (AlgClosure ℚ)} (hb : X.IntegralBound σ E₀ α) :
    ∀ᶠ E in atTop, Link X σ X' σ' α E := by
  obtain ⟨hf, -, C, hc, h⟩ := hb
  filter_upwards [eventually_ge_atTop (⟨E₀, hf⟩ : LField)] with E he
  refine ⟨C, hc, ?_⟩
  filter_upwards [hx, hx', eventually_degreeOne_iff.mp (h.and ht)] with u hu hu' h
  refine ⟨hu, hu', fun hp => ?_⟩
  have hq : u.q = u.p.val :=
    ((Nat.prime_dvd_prime_iff_eq u.p.property hp).mp
      (by rw [u.q_eq]; exact dvd_pow_self _ u.resDeg_pos.ne')).symm
  obtain ⟨⟨t, ht, h1, hi, hn⟩, y, hy, h2⟩ := h hq
  obtain rfl := σ.injective (h1.symm.trans hy)
  obtain ⟨t, rfl⟩ := LField.mem_subfield.mp (show t ∈ E.subfield from he ht)
  refine ⟨⟨t, ?_⟩, h1, h2, ?_⟩
  · exact (isIntegral_algHom_iff E.emb.toIntAlgHom E.emb.injective).mp hi
  · rw [Real.rpow_natCast] at hn
    exact allNormLe_iff.mp ((allNormLe_map_iff E.emb).mp hn)

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
