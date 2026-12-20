module

public import OAI.NumberTheory.Transcendence.Geo.Log.Ordinary
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Enhancement

/-!
# Adic differential forms

We use `Diff` presentations so as to have automatic functorial de Rham
complexes and sheafification.

Let τ : O → A, p a natural number. In ordinary Kähler differentials,
completion would kill any element divisible by arbitrarily high powers
of p. We impose chain-rule relations in this kernel, provided they are
part of a system of such relations closed under differentiation
(Hessian condition). The result, `adicDiff`, is a presentation suitable
for weakly completed rings, without side conditions on the algebras.
Functoriality needs no continuity hypotheses (all maps preserve p).
A typical source of chain-rule relations is differentiation of a weak
series, with its coefficients declared constant.

For a frame, we first take this presentation on the prescribed weak or
full completion; then extend along localization, **not** killing
infinitely divisible elements after p may have been inverted
(`Frame.diff`).

The key correctness theorem will be that for finite type in benign
frames this differential module is exactly the enhancement (by
extension of scalars) of ordinary differentials.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

open Prelog

variable (p : ℕ)

variable {O O' K K' A B : Type} [CommRing O] [CommRing O'] [CommRing K] [CommRing K']
  [CommRing A] [CommRing B]
variable (F : Frame O K) {G : Frame O' K'} {σ : O →+* O'} {μ : K →+* K'}
  (τ : O →+* A) {ν : O' →+* B}

local notation "Ω" => Diff.over (triv _)

namespace AdicDiff

variable {n : ℕ} (x : Fin n → A)

def Valid (u : A) (du : Fin n → A) : Prop :=
  ∀ m : ℕ, ∃ w, (Ω τ).dx u - ∑ i, du i • (Ω τ).dx (x i) = (p : A) ^ m • w

/-- System of chain rules. -/
structure Closed (P : A → (Fin n → A) → Prop) : Prop where
  valid : ∀ {u du}, P u du → Valid p τ x u du
  dd : ∀ {u du}, P u du → ∃ H : Fin n → Fin n → A, (∀ i j, H i j = H j i) ∧
    ∀ i, P (du i) (H i)

/-- Union of all such systems. -/
def Chain (u : A) (du : Fin n → A) : Prop :=
  ∃ P, Closed p τ x P ∧ P u du

theorem chain_closed : Closed p τ x (Chain p τ x) where
  valid := by
    rintro u du ⟨P, c, h⟩
    exact c.valid h
  dd := by
    rintro u du ⟨P, c, h⟩
    obtain ⟨H, e, t⟩ := c.dd h
    exact ⟨H, e, fun i => ⟨P, c, t i⟩⟩

variable {p τ x} {u : A} {du : Fin n → A} {q : ℕ}

theorem Valid.map (h : Valid p τ x u du) {f : A →+* B} (d : q ∣ p)
    (g : (Ω τ).Allows (Ω ν) (trivHom _ f)) :
    Valid q ν (f ∘ x) (f u) (f ∘ du) := by
  intro m
  obtain ⟨c, ec⟩ := pow_dvd_pow_of_dvd (Nat.cast_dvd_cast (α := B) d) m
  obtain ⟨w, e⟩ := h m
  refine ⟨c • g.omegaMap w, ?_⟩
  rw [← mul_smul, ← ec]
  simpa only [Function.comp_apply, map_sub, map_sum, LinearMap.map_smulₛₗ,
    Diff.Allows.omegaMap_dx, map_pow, map_natCast] using congrArg g.omegaMap e

theorem Chain.map (h : Chain p τ x u du) {f : A →+* B} (d : q ∣ p)
    (g : (Ω τ).Allows (Ω ν) (trivHom _ f)) :
    Chain q ν (f ∘ x) (f u) (f ∘ du) := by
  obtain ⟨P, c, h⟩ := h
  refine ⟨fun v dv => ∃ a da, P a da ∧ f a = v ∧ f ∘ da = dv, ?_,
    u, du, h, rfl, rfl⟩
  constructor
  · rintro _ _ ⟨a, da, ha, rfl, rfl⟩
    exact (c.valid ha).map d g
  · rintro _ _ ⟨a, da, ha, rfl, rfl⟩
    obtain ⟨H, e, t⟩ := c.dd ha
    exact ⟨fun i => f ∘ H i, fun i j => congrArg f (e i j),
      fun i => ⟨_, _, t i, rfl, rfl⟩⟩

end AdicDiff

def adicDiff : Diff (triv A) where
  const := Set.range τ
  logConst _ := False
  chain _ u x du := AdicDiff.Chain p τ x u du
  dd {_ _ x _} := (AdicDiff.chain_closed p τ x).dd

namespace AdicDiff

@[simp] theorem dx (a : O) : (adicDiff p τ).dx (τ a) = 0 :=
  Diff.dx_const _ ⟨_, rfl⟩

theorem from_over : (Ω τ).Allows (adicDiff p τ) (.id _) :=
  Diff.allows_over (dx _ _)

variable {p τ} {q : ℕ} {f : A →+* B} {n : ℕ} {u : A} {x du : Fin n → A}

theorem valid (h : (adicDiff p τ).chain n u x du) : Valid p τ x u du :=
  (chain_closed p τ x).valid h

theorem map_chain (d : q ∣ p) (hf : f.comp τ = ν.comp σ)
    (h : (adicDiff p τ).chain n u x du) :
    (adicDiff q ν).chain n (f u) (f ∘ x) (f ∘ du) :=
  Chain.map h d (Diff.allows_over (by
    intro a; rw [← RingHom.comp_apply, hf, RingHom.comp_apply, Diff.over_dx]))

theorem allows (d : q ∣ p) (hf : f.comp τ = ν.comp σ) :
    (adicDiff p τ).Allows (adicDiff q ν) (trivHom _ f) :=
  .of_raw
    (by rintro _ ⟨a, rfl⟩; exact ⟨σ a, (RingHom.congr_fun hf a).symm⟩)
    (fun _ h => h)
    (fun _ _ _ _ => map_chain d hf)

section

variable {M : Type} [AddCommGroup M] [Module B M]

theorem isDeriv {δ : A → M} {l}
    (h : (Ω τ).IsDeriv f δ l)
    (separated : ∀ z : M, (∀ m : ℕ, ∃ w, z = (p : B) ^ m • w) → z = 0) :
    (adicDiff p τ).IsDeriv f δ l where
  add := h.add
  mul := h.mul
  log_mul := h.log_mul
  α := h.α
  const := h.const
  logConst := h.logConst
  chain e := by
    apply sub_eq_zero.mp
    apply separated
    intro m
    obtain ⟨w, t⟩ := valid e m
    refine ⟨h.lift w, ?_⟩
    simpa only [map_sub, map_sum, LinearMap.map_smulₛₗ, Diff.IsDeriv.lift_dx,
      map_pow, map_natCast] using congrArg h.lift t

end

theorem allows_of_nilpotent {Q : Prelog.{0, 0} B} {E : Diff Q}
    (d : IsNilpotent (p : B)) (h : ∀ a, E.dx (f (τ a)) = 0) :
    (adicDiff p τ).Allows E (trivHom _ f) := by
  have g : (Ω τ).Allows E (trivHom _ f) := Diff.allows_over h
  have s : ∀ z : E.Omega, (∀ m : ℕ, ∃ w, z = (p : B) ^ m • w) → z = 0 := by
    intro z hz
    obtain ⟨m, hm⟩ := d
    obtain ⟨w, rfl⟩ := hz m
    rw [hm, zero_smul]
  have k := isDeriv g.isDeriv s
  exact ⟨k.const, k.logConst, k.chain⟩

end AdicDiff

namespace Frame

/-- Integral presentation on the completion before inverting denominators. -/
abbrev diffW := adicDiff F.p ((F.toW τ).comp τ)

/-- Enhanced differential forms. Constants are supplied by the enhanced
scalars; chain rules come from the integral presentation `diffW`. -/
def diff : Diff (triv (F.enhance τ)) where
  const := Set.range (F.scalars τ)
  logConst _ := False
  chain n u x du := ∃ v y dv, (F.diffW τ).chain n v y dv ∧ F.fromW τ v = u ∧
    F.fromW τ ∘ y = x ∧ F.fromW τ ∘ dv = du
  dd := by
    rintro _ _ _ _ ⟨v, y, dv, h, rfl, rfl, rfl⟩
    obtain ⟨H, e, t⟩ := (F.diffW τ).dd h
    exact ⟨fun i => F.fromW τ ∘ H i, fun i j => congrArg _ (e i j),
      fun i => ⟨_, _, _, t i, rfl, rfl, rfl⟩⟩

@[simp] theorem dx_scalars (k : K) : (F.diff τ).dx (F.scalars τ k) = 0 :=
  Diff.dx_const _ ⟨_, rfl⟩

@[simp] theorem dx_unit (a : O) : (F.diff τ).dx (F.unit τ (τ a)) = 0 := by
  rw [← scalars_ι, dx_scalars]

theorem allows_unit : (Ω τ).Allows (F.diff τ) (trivHom _ (F.unit τ)) :=
  Diff.allows_over (dx_unit _ _)

theorem allows_toW : (Ω τ).Allows (F.diffW τ) (trivHom _ (F.toW τ)) :=
  Diff.allows_over (AdicDiff.dx _ ((F.toW τ).comp τ))

theorem allows_fromW : (F.diffW τ).Allows (F.diff τ) (trivHom _ (F.fromW τ)) := by
  apply Diff.Allows.of_raw
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, F.scalars_ι τ a⟩
  · exact fun _ h => h
  · exact fun _ _ _ _ h => ⟨_, _, _, h, rfl, rfl, rfl⟩

variable {F τ}

theorem allows_diff {f : F.enhance τ →+* B} {Q : Prelog B} {E : Diff Q}
    (hc : ∀ k, E.dx (f (F.scalars τ k)) = 0)
    (h : (F.diffW τ).Allows E (trivHom _ (f.comp (F.fromW τ)))) :
    (F.diff τ).Allows E (trivHom _ f) where
  const := by rintro _ ⟨k, rfl⟩; exact hc k
  logConst := False.elim
  chain := by rintro _ _ _ _ ⟨_, _, _, t, rfl, rfl, rfl⟩; exact h.chain t

theorem allows_diff_of_nilpotent {f : F.enhance τ →+* B}
    {Q : Prelog.{0, 0} B} {E : Diff Q}
    (d : IsNilpotent (F.p : B))
    (h : ∀ k, E.dx (f (F.scalars τ k)) = 0) :
    (F.diff τ).Allows E (trivHom _ f) :=
  allows_diff h (AdicDiff.allows_of_nilpotent d (fun a => by
    change E.dx (f (F.unit τ (τ a))) = 0
    rw [← scalars_ι, h]))

section

variable {g : F.enhance τ →+* G.enhance ν}

theorem push_chain (d : G.p ∣ F.p)
    (f : F.W τ →+* G.W ν)
    (hf : ∀ a, f (F.toW τ (τ a)) = G.toW ν (ν (σ a)))
    (hg : ∀ v, g (F.fromW τ v) = G.fromW ν (f v))
    {n u x du} (h : (F.diff τ).chain n u x du) :
    (G.diff ν).chain n (g u) (g ∘ x) (g ∘ du) := by
  obtain ⟨v, y, dv, hv, rfl, rfl, rfl⟩ := h
  refine ⟨f v, f ∘ y, f ∘ dv, ?_, (hg _).symm,
    funext fun _ => (hg _).symm, funext fun _ => (hg _).symm⟩
  exact AdicDiff.map_chain (σ := σ) d (RingHom.ext hf) hv

theorem allows_push (d : G.p ∣ F.p)
    (f : F.W τ →+* G.W ν)
    (hf : ∀ a, f (F.toW τ (τ a)) = G.toW ν (ν (σ a)))
    (hg : ∀ v, g (F.fromW τ v) = G.fromW ν (f v))
    (hμ : ∀ k, g (F.scalars τ k) = G.scalars ν (μ k)) :
    (F.diff τ).Allows (G.diff ν) (trivHom _ g) :=
  .of_raw
    (by rintro _ ⟨k, rfl⟩; exact ⟨_, (hμ k).symm⟩)
    (fun _ h => h)
    (fun _ _ _ _ => push_chain d f hf hg)

end

namespace Compatible

variable (c : F.Compatible G σ μ)

theorem allows_extend (f : F.W τ →+* G.W ν)
    (hf : ∀ a, f (F.toW τ (τ a)) = G.toW ν (ν (σ a))) :
    (F.diff τ).Allows (G.diff ν) (trivHom _ (c.extend f hf)) :=
  allows_push c.dvd f hf (c.extend_fromW f hf) (c.extend_scalars f hf)

variable (f : A →+* B) (hf : f.comp τ = ν.comp σ)

theorem allows_map :
    (F.diff τ).Allows (G.diff ν) (trivHom _ (c.map f hf)) :=
  c.allows_extend (c.mapW f hf) fun a =>
    (c.mapW_toW f hf (τ a)).trans (congrArg (G.toW ν) (RingHom.congr_fun hf a))

theorem map_chain {n u x du} (h : (F.diff τ).chain n u x du) :
    (G.diff ν).chain n (c.map f hf u) (c.map f hf ∘ x) (c.map f hf ∘ du) :=
  push_chain c.dvd _ (fun a => (c.mapW_toW f hf (τ a)).trans
    (congrArg (G.toW ν) (RingHom.congr_fun hf a))) (c.map_fromW f hf) h

theorem allows_mapW :
    (F.diffW τ).Allows (G.diffW ν) (trivHom _ (c.mapW f hf)) :=
  AdicDiff.allows c.dvd (σ := σ) (RingHom.ext fun a =>
    (c.mapW_toW f hf (τ a)).trans (congrArg (G.toW ν) (RingHom.congr_fun hf a)))

end Compatible

variable (F) {π : O →+* B} (f : A →+* B) (hf : f.comp τ = π)

theorem allows_map :
    (F.diff τ).Allows (F.diff π) (trivHom _ (F.map f hf)) :=
  (Compatible.id F).allows_map f hf

theorem allows_mapW :
    (F.diffW τ).Allows (F.diffW π) (trivHom _ (F.mapW f hf)) :=
  (Compatible.id F).allows_mapW f hf

end Frame
end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
