module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Slide
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Spar

/-!
# Melody: two-stage arc criterion

A crest is correct if on arcs with legs shrinking, forecast by the meromorphic
coordinates over W indeed matches activation up to an actual Spar, specializing
as predicted both to the satellite along the leg (forecast over O) and on the actor
portion (at κ).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open scoped Ultra

namespace TwoStage
variable {G : Ground} {F : FieldOver G} {I : Type} {Δ : UFrame I} (T : TwoStage F Δ)
  {A : Type} [CommRing A] [Algebra G.k A]

lemma descend_coordinates
    (u : A →ₐ[G.k] Δ.H F.K) (v : A →ₐ[G.k] T.W) (s : Set A)
    (span : ∀ a, ∃ n : ℕ, a ^ (G.p ^ n) ∈ Algebra.adjoin G.k s)
    (h : ∀ a ∈ s, F.faint Δ (u a - T.generic (v a))) :
    ∃ w : A →ₐ[G.k] T.W, T.generic.comp w = u ∧ T.spec.comp w = T.spec.comp v := by
  let Desc (a) := ∃ x : T.W, T.generic x = u a ∧ T.spec x = T.spec (v a)
  have form a (ha : a ∈ Algebra.adjoin G.k s) : Desc a := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨z,e⟩ := (T.gen_mem _).mpr (h a ha).integral.soft
      refine ⟨z + v a, by rw [map_add, e, sub_add_cancel], ?_⟩
      rw [map_add, (T.spec_zero z).mpr (e.symm ▸ h a ha), zero_add]
    | algebraMap a =>
      refine ⟨algebraMap G.k T.W a, ?_, ?_⟩ <;> simp
    | add a b _ _ ia ib =>
      obtain ⟨x, ex, hx⟩ := ia
      obtain ⟨y, ey, hy⟩ := ib
      refine ⟨x+y, ?_, ?_⟩ <;> simp [ex, ey, hx, hy]
    | mul a b _ _ ia ib =>
      obtain ⟨x, ex, hx⟩ := ia
      obtain ⟨y, ey, hy⟩ := ib
      refine ⟨x*y, ?_, ?_⟩ <;> simp [ex, ey, hx, hy]
  have all a : Desc a := by
    obtain ⟨n,hn⟩ := span a
    obtain ⟨x,e,k⟩ := form _ hn
    obtain ⟨y,hy⟩ := (iterateFrobeniusEquiv T.W G.p n).surjective x
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at hy
    refine ⟨y, iterateFrobenius_inj _ G.p n ?_, iterateFrobenius_inj _ G.p n ?_⟩
    · rw [iterateFrobenius_def, ← map_pow, hy, e, map_pow, iterateFrobenius_def]
    · rw [iterateFrobenius_def, ← map_pow, hy, k, map_pow, map_pow, iterateFrobenius_def]
  choose f e k using all
  let w : A →ₐ[G.k] T.W :=
    { toFun := f
      map_zero' := T.gen_inj (by simp [e])
      map_one' := T.gen_inj (by simp [e])
      map_add' := fun a b => T.gen_inj (by simp [e])
      map_mul' := fun a b => T.gen_inj (by simp [e])
      commutes' := fun c => T.gen_inj (by simp [e]) }
  exact ⟨w, AlgHom.ext e, AlgHom.ext k⟩

end TwoStage

open _root_.CategoryTheory AG Space Shape Filter

namespace Deck

open AlgebraicGeometry.Langlands

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {O : Layer S} {σ : Type} {Y : Deck O σ} {W : Setting R} {r : Reading W O}
  {ct : Y.Activation r C}
  {D : CFF.FunctionField R.k} {T : Finset D.Places}
  {b : BG Y.special D T} {j : Y.Chart b} {U : Finset D.Places} {δ : ℝ}
  {I : Type} {Δ : UFrame I}

namespace Chart

namespace Arc
variable (x : j.Arc ct U δ) (z : x.Spot)

def sample : j.algebra ⟶ F.osc.bar := x.y ≫ (F.eval z).bar

lemma spot_sample : x.spot z = Y.space.map (x.sample z) j.render :=
  (Y.space.map_comp _ _ _).symm

lemma sample_bound (a : j.algebra) (ha : a ∈ j.gens) :
    ‖(x.sample z a : F.K) - D.eval (x.Γ.branch z) (j.bg a)‖ ≤ Real.exp (-δ) := by
  have h := le_trans ((F.eval z).bound _) (x.close _ ha)
  rw [map_sub, F.eval_evalReg] at h
  exact h

end Arc

namespace Slide
variable (s : j.Slide ct Δ U δ) (P : TwoStage F Δ)

lemma coordinates :
    ∃ w : j.algebra ⟶ P.AW, (∀ a, P.generic (w a) =
      Δ.cls fun i => ((s.x i).sample (s.z i) a : F.K)) ∧
      w ≫ P.wκ = j.bg ≫ s.reg P ≫ P.wκ := by
  let u := UFrame.family (fun i => (s.x i).sample (s.z i)) ≫ Δ.ult _
  obtain ⟨w,e,f⟩ := P.descend_coordinates u.hom (j.bg ≫ s.reg P).hom _ j.span (by
    intro a ha
    change F.faint Δ (Δ.cls (fun i => ((s.x i).sample (s.z i) a : F.K)) -
      P.generic (s.mist.reg P (j.bg a)))
    rw [s.mist.generic_reg, Δ.cls_sub, F.faint_cls]
    exact ⟨_, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr s.pos),
      .of_forall fun i => (s.x i).sample_bound _ _ ha⟩)
  exact ⟨CommAlgCat.ofHom w, DFunLike.congr_fun e, by ext a; exact DFunLike.congr_fun f a⟩

/-- Coordinates over W, namely ultralimit of arc chart coordinate functions
evaluated at the distinguished spot. -/
def coord : j.algebra ⟶ P.AW := (s.coordinates P).choose

lemma generic_coord (a) :
    P.generic (s.coord P a) = Δ.cls fun i => ((s.x i).sample (s.z i) a : F.K) :=
  (s.coordinates P).choose_spec.1 a

lemma spec_coord : s.coord P ≫ P.wκ = j.bg ≫ s.reg P ≫ P.wκ :=
  (s.coordinates P).choose_spec.2

def mer := Y.space.map (s.coord P) j.render

lemma mer_rep :
    Δ.Rep (Y.space.map P.wH (s.mer P)) (fun i => (s.x i).spot (s.z i)) := by
  have h := (UFrame.rep_affine (a := s.coord P ≫ P.wH)
    (as := fun i => (s.x i).sample (s.z i))).mpr (s.generic_coord P)
  rw [mer, ← Y.space.map_comp]
  exact (h.app (ofPoint j.render)).congr (.of_forall fun i => ((s.x i).spot_sample _).symm)

lemma mer_spec :
    Y.space.map P.wκ (s.mer P) =
      Y.spIncl.app (b.main.map (s.reg P ≫ P.wκ)).pt := by
  rw [mer, ← Y.space.map_comp, s.spec_coord, Y.space.map_comp, j.lift, ← Y.spIncl.naturality]
  rfl

/-- Agreement of an actual point with both forecasts. -/
structure Arrives (g : s.Route) (J : Y.Spar) (p : Y.space (Δ.up F.ring)) : Prop where
  connects : ∃ a, J.Connects (s.mer P) (Y.space.map P.vW p) a ∧
    Actor.map P.wκ a = (Actor.map P.wκ (g.seam P)).lower le_top
  special : Y.space.map P.vO p = Y.spIncl.app (g.fore.map P.vO).pt

end Slide
end Chart

/-- Two-stage correctness criterion on short arcs. -/
def Crest.Correct (cr : Y.Crest ct) (J : Y.Spar) : Prop :=
  ∀ {D : CFF.FunctionField R.k} {T : Finset D.Places}
    {b : BG Y.special D T} {j : Y.Chart b} {U : Finset D.Places} {δ : ℝ}
    {I : Type} {Δ : UFrame I}
    (s : j.Slide ct Δ U δ) (P : TwoStage F Δ) (g : s.Route)
    {d : I → W.Stone} {f : I → C.Framed} {v : I → F.Vec σ} {p},
    (∀ᶠ i in Δ.f, d i ∈ b.event r) →
    (∀ᶠ i in Δ.f, cr.friend (s.x i) (s.z i) (d i) (f i) (v i)) →
    Δ.Rep p (fun i => ct.pt (d i) (f i) (v i)) →
    s.Arrives P g J p

end Deck
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
