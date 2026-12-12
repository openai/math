module

public import OAI.NumberTheory.Transcendence.Geo.Log.Ordinary
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange

/-!
# Base change of Ω

We formulate base change for theories of differentials via `IsBC`, and
give a general comparison with ordinary differentials:
if ordinary differentials base-change, the prelog map is strict, and no
new constraints of vanishing-on-log-constants arise, then log differentials
base-change. The last condition is empty in most cases; for differentials
relative to some base, it follows from strictness of the map on bases.

This yields in particular invariance under logification.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

open Prelog Function

universe u v w z

variable {A : Type u} {B : Type w} {C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable {P : Prelog.{u, v} A} {Q : Prelog.{w, z} B} {R : Prelog C} {f : A →+* B} {g : B →+* C}

structure OmegaBC (D : Diff P) (E : Diff Q) (φ : P.Hom Q f) : Prop where
  allows : D.Allows E φ
  bc : IsBC f allows.omegaMap

variable {D : Diff P} {E : Diff Q} {F : Diff R} {φ : P.Hom Q f} {ψ : Q.Hom R g}

namespace OmegaBC

lemma id (D : Diff P) : D.OmegaBC D (.id _) :=
  ⟨.id D, by rw [Allows.omegaMap_id]; exact .id⟩

lemma comp (k : E.OmegaBC F ψ) (h : D.OmegaBC E φ) :
    D.OmegaBC F (ψ.comp φ) where
  allows := k.allows.comp h.allows
  bc := (k.bc.comp h.bc).congr rfl (fun x => (k.allows.omegaMap_comp h.allows x).symm)

lemma of_comp (k : D.OmegaBC F (ψ.comp φ)) (h : D.OmegaBC E φ) (a : E.Allows F ψ) :
    E.OmegaBC F ψ where
  allows := a
  bc := h.bc.of_comp a.omegaMap (k.bc.congr rfl (a.omegaMap_comp h.allows))

lemma ofEq (h : D.OmegaBC E φ) {f' : A →+* B} {φ' : P.Hom Q f'}
    (e : f = f') (e' : φ.map = φ'.map) : D.OmegaBC E φ' := by
  cases e; cases Prelog.Hom.ext e'; exact h

lemma of_id {D' : Diff P} (h : D.Allows D' (.id _)) (k : D'.Allows D (.id _)) :
    D.OmegaBC D' (.id _) := by
  refine ⟨h, (IsBC.iff_bijective_id _).mpr ?_⟩
  have a : LeftInverse k.omegaMap h.omegaMap := by
    intro x
    rw [← k.omegaMap_comp h]
    change (Allows.id D).omegaMap x = x
    rw [Allows.omegaMap_id]; rfl
  have b : LeftInverse h.omegaMap k.omegaMap := by
    intro x
    rw [← h.omegaMap_comp k]
    change (Allows.id D').omegaMap x = x
    rw [Allows.omegaMap_id]; rfl
  exact ⟨a.injective, b.surjective⟩

lemma ext (h : D.OmegaBC E φ) {N : Type*} [AddCommGroup N] [Module C N]
    {u v : E.Omega →ₛₗ[g] N}
    (dx : ∀ x, u (E.dx (f x)) = v (E.dx (f x)))
    (dlog : ∀ x, u (E.dlog (φ.map x)) = v (E.dlog (φ.map x))) : u = v := by
  let : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  have e : u.comp h.allows.omegaMap = v.comp h.allows.omegaMap :=
    omega_ext (by simp only [LinearMap.comp_apply, Allows.omegaMap_dx]; exact dx)
      (by simp only [LinearMap.comp_apply, Allows.omegaMap_dlog]; exact dlog)
  exact h.bc.ext (DFunLike.congr_fun e)

lemma extend (h : D.OmegaBC E φ) {N : Type*} [AddCommGroup N] [Module B N]
    {δ : A → N} {τ : P.M → N} (d : D.IsDeriv f δ τ) :
    ∃ δ' τ', E.IsDeriv (RingHom.id B) δ' τ' ∧ (∀ x, δ' (f x) = δ x) ∧
      (∀ x, τ' (φ.map x) = τ x) := by
  obtain ⟨l, hl⟩ := h.bc.exists_lift d.lift
  refine ⟨_, _, E.isDeriv.map l, fun x => ?_, fun x => ?_⟩
  · rw [← h.allows.omegaMap_dx, hl, d.lift_dx]
  · rw [← h.allows.omegaMap_dlog, hl, d.lift_dlog]

lemma criterion (a : D.Allows E φ)
    (extend : ∀ (N : Type (max u v w z)) [AddCommGroup N] [Module B N]
      (δ : A → N) (τ : P.M → N), D.IsDeriv f δ τ →
      ∃ δ' τ', E.IsDeriv (RingHom.id B) δ' τ' ∧ (∀ x, δ' (f x) = δ x) ∧
        (∀ x, τ' (φ.map x) = τ x))
    (ext : ∀ (N : Type (max u v w z)) [AddCommGroup N] [Module B N]
      (u v : E.Omega →ₗ[B] N),
      (∀ x, u (E.dx (f x)) = v (E.dx (f x))) →
      (∀ x, u (E.dlog (φ.map x)) = v (E.dlog (φ.map x))) → u = v) :
    D.OmegaBC E φ := by
  refine ⟨a, IsBC.of_lift_unique _ ?_⟩
  intro N _ _ u
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup B
  obtain ⟨δ, τ, d, e, t⟩ := extend N _ _ (D.isDeriv.map u)
  have he : d.lift.comp a.omegaMap = u :=
    omega_ext (by simp [e]) (by simp [t])
  have he' : ∀ x, d.lift (a.omegaMap x) = u x := DFunLike.congr_fun he
  refine ⟨_, he', fun v hv => ext N _ _ ?_ ?_⟩
  · intro x
    rw [← a.omegaMap_dx, hv, he']
  · intro x
    rw [← a.omegaMap_dlog, hv, he']

/-- If base change for ordinary differentials, strictness, and
no new log constants constraint, then base change. -/
lemma of_strict
    (b : D.ordinary.OmegaBC E.ordinary (trivHom _ f))
    (s : φ.IsStrict)
    (a : D.Allows E φ)
    (log : ∀ (N : Type (max u v w z)) [AddCommGroup N] [Module B N]
      (δ : B → N) (τ : Q.M → N),
      E.IsOrd (RingHom.id B) δ → LogPart Q (RingHom.id B) δ τ →
      (∀ x, D.logConst x → τ (φ.map x) = 0) → ∀ y, E.logConst y → τ y = 0) :
    D.OmegaBC E φ := by
  apply criterion a
  · intro N _ _ δ τ d
    obtain ⟨δ', _, d', e, _⟩ := b.extend d.isOrd.ordinary
    have h := ordinary_isOrd.mp d'.isOrd
    have l : LogPart P f (fun x => δ' (f x)) τ := by rw [funext e]; exact d.logPart
    obtain ⟨τ', l', e'⟩ := h.exists_logPart s l
    refine ⟨_, _, h.combine l' (log _ _ _ h l' ?_), e, e'⟩
    exact fun x hx => (e' x).trans (d.logConst hx)
  · intro N _ _ u v dx dl
    refine omega_ext_strict s ?_ dl
    have e : u.comp E.ordinary_allows.omegaMap = v.comp E.ordinary_allows.omegaMap :=
      b.ext (by simp [dx]) (by simp)
    intro x
    simpa using DFunLike.congr_fun e (E.ordinary.dx x)

lemma of_strict_image
    (b : D.ordinary.OmegaBC E.ordinary (trivHom _ f))
    (s : φ.IsStrict)
    (a : D.Allows E φ)
    (image : ∀ y, E.logConst y → ∃ x, D.logConst x ∧ φ.map x = y) :
    D.OmegaBC E φ := by
  refine of_strict b s a ?_
  intro _ _ _ _ _ _ _ h y hy
  obtain ⟨x, hx, rfl⟩ := image y hy
  exact h x hx

/-- In particular, changing the log structure by a strict map
over the identity and keeping the presentation gives the same forms. -/
lemma of_strict_id {Q : Prelog A} {E : Diff Q} {φ : P.Hom Q (RingHom.id A)}
    (s : φ.IsStrict) (a : D.Allows E φ) (ord : D.ordinary = E.ordinary)
    (image : ∀ y, E.logConst y → ∃ x, D.logConst x ∧ φ.map x = y) :
    D.OmegaBC E φ := by
  refine of_strict_image ?_ s a image
  rw [ord, show trivHom _ (RingHom.id A) = Prelog.Hom.id (triv A) from Subsingleton.elim ..]
  exact .id _

end OmegaBC

section Relative

variable {A₀ B₀ : Type*} [CommRing A₀] [CommRing B₀]
variable {i : A₀ →+* A} {j : B₀ →+* B} {g₀ : A₀ →+* B₀}
variable {P₀ : Prelog A₀} {Q₀ : Prelog B₀}

lemma allows_rel_square {a : P₀.Hom P i} {b : Q₀.Hom Q j}
    (φ₀ : P₀.Hom Q₀ g₀) (e : ∀ x, f (i x) = j (g₀ x))
    (h : ∀ x, φ.map (a.map x) = b.map (φ₀.map x)) :
    (rel a).Allows (rel b) φ :=
  allows_rel (by simp [e]) (by simp [h])

lemma OmegaBC.rel
    (hb : (over (triv A) i).OmegaBC (over (triv B) j) (trivHom _ f))
    {a : P₀.Hom P i} {b : Q₀.Hom Q j}
    (φ₀ : P₀.Hom Q₀ g₀) (e : ∀ x, f (i x) = j (g₀ x))
    (h : ∀ x, φ.map (a.map x) = b.map (φ₀.map x))
    (s : φ.IsStrict) (s₀ : φ₀.IsStrict) :
    (rel a).OmegaBC (rel b) φ := by
  refine of_strict hb s (allows_rel_square φ₀ e h) ?_
  intro N _ _ δ τ d l hs
  rintro _ ⟨y, rfl⟩
  have k (x) : τ (b.map (φ₀.map x)) = 0 := by
    rw [← h]; exact hs _ ⟨_, rfl⟩
  exact (l.comp b).zero_of_strict s₀ (fun x => d.const ⟨_, rfl⟩) k y

/-- Trivial logs both sides recover ordinary differentials. -/
lemma OmegaBC.of_trivial_rel (a : P₀.Hom P i)
    (hp : ∀ x, IsUnit (P.α x)) (hp₀ : ∀ x, IsUnit (P₀.α x)) :
    (over (triv A) i).OmegaBC (Diff.rel a) (trivHom P (RingHom.id A)) := by
  refine of_strict ?_ (.of_trivial _ (by intro; exact isUnit_one) hp) ?_ ?_
  · change (over (triv A) i).OmegaBC (over (triv A) i) _
    exact (id _).ofEq rfl rfl
  · exact allows_over (fun x => rel_dx a x)
  · intro N _ _ δ τ d l _
    rintro _ ⟨y, rfl⟩
    have s : (trivHom P₀ (RingHom.id A₀)).IsStrict :=
      .of_trivial _ (by intro; exact isUnit_one) hp₀
    refine (l.comp a).zero_of_strict s (fun x => d.const ⟨_, rfl⟩) ?_ y
    intro x; exact (l.comp a).one

end Relative

/-- Retarget a presentation to another log structure. -/
def relog (D : Diff P) {Q : Prelog A} (φ : P.Hom Q (RingHom.id A)) : Diff Q where
  const := D.const
  logConst y := ∃ x, D.logConst x ∧ φ.map x = y
  chain := D.chain
  dd := D.dd

lemma allows_relog (D : Diff P) {Q : Prelog A} (φ : P.Hom Q (RingHom.id A)) :
    D.Allows (D.relog φ) φ :=
  .of_raw (fun _ h => h) (fun x h => ⟨x, h, rfl⟩) (fun _ _ _ _ h => h)

lemma bijective_relog (D : Diff P) {Q : Prelog A} {φ : P.Hom Q (RingHom.id A)} (s : φ.IsStrict) :
    Bijective (D.allows_relog φ).omegaMap :=
  (OmegaBC.of_strict_id s (D.allows_relog _) rfl (fun _ h => h)).bc.bijective bijective_id

lemma bijective_assoc (D : Diff P) : Bijective (D.allows_relog P.toAssoc).omegaMap :=
  D.bijective_relog P.toAssoc_strict

end OAI.NumberTheory.Transcendence.Diff
