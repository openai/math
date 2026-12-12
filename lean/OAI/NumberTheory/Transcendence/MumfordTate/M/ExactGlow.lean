module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactMatches
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactExtends
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSync
public import OAI.NumberTheory.Transcendence.Deep.Lisse.MarkTransfer

/-!
# Cusp marking transfer
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)


open AlgebraicGeometry MeasureET ArithKit Site LaurentSeries L.Base

variable {B : L.Base} {A : Cover B.line}
  {n j : Type} [Fintype n] [DecidableEq n] [Fintype j] [DecidableEq j]
  {ρ : Γ B →* GL n ZHat} {τ : Γ B →* GL j ZHat}
  {m k : ℕ} [NeZero m] [NeZero k]

def act (ρ : Γ B →* GL n ZHat) (m : ℕ) [NeZero m] :=
  (Report.action m n).comp
    ((GeneralLinearGroup.map (ZHat.mod m)).comp (glDual.comp ρ))

lemma act_eq (g) (w) :
    act ρ m g w = w ᵥ* ((ρ g)⁻¹.val.map (ZHat.mod m)) :=
  mulVec_transpose ..

lemma markCover (h : Continuous ρ) (m : ℕ) [NeZero m] : Nonempty (MarkCover ρ m) := by
  have c : Continuous (GeneralLinearGroup.map (n := n) (ZHat.mod m)) :=
    Units.continuous_map (continuous_id.matrix_map (ZHat.continuous_mod m))
  obtain ⟨A,⟨D⟩⟩ := ArithKit.realize B (act ρ m) (((IsLocallyConstant.iff_continuous _).mpr
    (c.comp (continuous_glDual.comp h))).comp (Report.action m n))
  exact ⟨⟨A, D.equiv, fun g w => by rw [D.action,act_eq]⟩⟩

lemma MarkCover.decode (C : MarkCover ρ m)
    (l : AnchorFiber B A → n → ZMod m)
    (e : ∀ (g : Γ B) t, l (g.trSol t) = act ρ m g (l t)) :
    ∃ f : C.A →ₐ[B.line.R] A, ∀ t : AnchorFiber B A, t.comp f = C.sheet (l t) :=
  EtSite.full (fun t => C.sheet (l t)) fun g t => by rw [e,C.action,act_eq]

lemma MarkCover.reduce (C : MarkCover ρ m) (d : m ∣ k) (D : MarkCover ρ k) :
    ∃ f : C.A →ₐ[B.line.R] D.A, ∀ w, (D.sheet w).comp f =
      C.sheet (ZMod.castHom d (ZMod m) ∘ w) := by
  let r := ZMod.castHom d (ZMod m)
  obtain ⟨f,e⟩ := C.decode (fun t => r ∘ D.sheet.symm t) (by
    intro g t
    obtain ⟨w,rfl⟩ := D.sheet.surjective t
    rw [D.action, Equiv.symm_apply_apply, Equiv.symm_apply_apply,act_eq]
    have h : ((ρ g)⁻¹.val.map (ZHat.mod k)).map r = (ρ g)⁻¹.val.map (ZHat.mod m) :=
      Matrix.ext fun _ _ => ZHat.cast_mod d _
    funext i
    rw [Function.comp_apply,RingHom.map_vecMul,h])
  exact ⟨f, fun w => by rw [e,Equiv.symm_apply_apply]⟩

variable [EtaleAnFacts]

def Glow (ρ : Γ B →* GL n ZHat) (v : n → ℤ) : Prop :=
  ∀ m : ℕ, ∀ [NeZero m], Nonempty (Lamp (glDual.comp ρ) v m)

variable {v : n → ℤ}

lemma Glow.bright (u : Glow ρ v) (C : MarkCover ρ m) :
    ∃ s, Bright (C.sheet (fun i => (v i : ZMod m))) s := by
  obtain ⟨W⟩ := u m
  have k : Bright W.seed W.expand := ⟨W.sums,W.denom⟩
  obtain ⟨f,e⟩ := C.decode W.put W.action
  rw [← W.put_seed, ← e]
  exact ⟨_,k.comp f⟩

lemma Glow.marked (u : Glow ρ v) (h : Continuous ρ) : Marked ρ v := by
  refine ⟨markCover h, ?_, ?_, ?_⟩
  · intro m _ C
    obtain ⟨s,b⟩ := u.bright C
    exact ⟨s,b.matches_seed,fun _ a => Matches.unique a b.matches_seed⟩
  · intro m _ C s a
    obtain ⟨t,b⟩ := u.bright C
    rw [Matches.unique a b.matches_seed]
    exact extends_point b.denom
  · intro m k _ _ d C D
    obtain ⟨f,e⟩ := C.reduce d D
    refine ⟨f,e, fun s t a b => ?_⟩
    have c := Matches.comp b f
    rw [e,show ZMod.castHom d (ZMod m) ∘ _ = _ from funext fun i => map_intCast _ (v i)] at c
    exact c.unique a

local notation "ih" => algebraMap ℤ ZHat

lemma Glow.pull (u : Glow ρ v) (b : Matrix n j ℤ)
    (h : ∀ g, (ρ g).val * b.map ih = b.map ih * (τ g).val) :
    Glow τ (v ᵥ* b) := by
  intro m _
  obtain ⟨W⟩ := u m
  let r := algebraMap ℤ (ZMod m)
  refine ⟨⟨W.M, fun t => W.put t ᵥ* b.map r, ?_, W.expand, W.denom, W.seed, ?_, W.sums⟩⟩
  · intro g t
    rw [W.action]
    change act ρ m g _ ᵥ* _ = act τ m g _
    rw [act_eq,act_eq,vecMul_vecMul,vecMul_vecMul]
    have s := congrArg (fun M => M.map (ZHat.mod m)) (h g⁻¹)
    simp only [map_inv,Matrix.map_mul,icast] at s
    rw [s]
  · rw [W.put_seed]
    exact (funext (r.map_vecMul b v)).symm

lemma glow_dual (h : ∀ m : ℕ, ∀ [NeZero m], Nonempty (Lamp ρ v m)) :
    Glow (glDual.comp ρ) v := by
  have e : glDual.comp (glDual.comp ρ) = ρ := MonoidHom.ext fun _ => glDual_glDual _
  rwa [Glow,e]

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
