module

public import OAI.NumberTheory.Langlands.CohomBridge
public import OAI.NumberTheory.Langlands.Hyper.FreeStable

/-!
# Stabilization of ring coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Palette

open CategoryTheory Hyper PTensor

variable {A B : Arena} {L : Type} [AddCommGroup L] [Module ℂ L]
  {C : Type 1} [SmallCategory C] (T : Trial ℂ C L)
  {P : Palette A L} {Q : Palette B L} {X : C}

/-- To stabilize the generators, allow mere linear maps over the same trial. -/
structure Wire (P : Palette A L) (Q : Palette B L) where
  op : A →L[ℂ] B
  pres : A.gr.Pres B.gr op
  label (x : A.gr.piece 2) : Q.σ ⟨op x, pres x.prop⟩ = P.σ x

namespace Wire
variable (f : P.Wire Q)

def part : A.gr.piece 2 →L[ℂ] B.gr.piece 2 :=
  (f.op.comp (Submodule.subtypeL _)).codRestrict _ (fun x => f.pres x.prop)

def arg : B.Tests →ₗ[ℂ] A.Tests where
  toFun φ := φ.comp f.op
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma arg_scale (φ t) :
    f.arg (B.testGr.scale t φ) = A.testGr.scale t (f.arg φ) := by
  rw [B.testGr_scale, A.testGr_scale, map_smul]
  congr 1
  refine ContinuousLinearMap.ext fun x => ?_
  exact congrArg φ (f.pres.eq t x)

lemma arg_degree :
    B.testGr.Degree A.testGr 0 f.arg :=
  Grade.degree_zero_iff.mpr fun t φ => (f.arg_scale φ t).symm

def mapQ : A.Q →L[ℂ] B.Q := map f.part f.op

def packets : P.family.packets T X →ₗ[ℂ] Q.family.packets T X :=
  Q.family.build T (f.mapQ.toLinearMap.comp (P.family.label T))
    { toFun := fun x => (P.family.valF T x).comp f.arg
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
    (fun x => B.test_limited ((P.family.valF T x).comp f.arg))
    (fun x φ => by
      change T.p X (P.family.valF T x (φ.comp f.op)) =
        Q.σ (rightSlice φ (map f.part f.op (P.family.label T x)))
      rw [Family.lift, rightSlice_map]
      exact (f.label _).symm)

lemma packets_label (x : P.family.packets T X) :
    Q.family.label T (f.packets T x) = f.mapQ (P.family.label T x) := rfl

lemma packets_valF (x : P.family.packets T X) (φ) :
    Q.family.valF T (f.packets T x) φ = P.family.valF T x (f.arg φ) := rfl

lemma packets_pres {x i} (hx : (P.family.packetGr T X).Homog i x) :
    (Q.family.packetGr T X).Homog i (f.packets T x) := by
  rw [Family.packet_homog] at hx ⊢
  constructor
  · rw [packets_label]
    exact B.label_homog.mpr (f.pres.twist f.part (A.label_homog.mp hx.1))
  · intro t φ
    rw [packets_valF, packets_valF, f.arg_scale]
    exact hx.2 _ _

variable (g : Q.Wire P) {i : ℤ}
  (h : ∀ x, A.gr.Homog (i-1) x → g.op (f.op x) = x)
include h

lemma arg_back {φ} (hφ : A.testGr.Homog i φ) :
    f.arg (g.arg φ) = φ := by
  have hφ := A.test_homog.mp hφ
  ext x
  change φ (g.op (f.op x)) = _
  rw [← A.gr.dual_apply_proj hφ, g.pres.proj, f.pres.proj, h _ (A.gr.homog_proj _ x),
    A.gr.dual_apply_proj hφ]

lemma val_back {x} (hx : (P.family.packetGr T X).Homog i x) (φ) :
    P.family.valF T x (f.arg (g.arg φ)) = P.family.valF T x φ := by
  have s : A.testGr.Single i (P.family.valF T x) :=
    ((P.family.packet_homog T).mp hx).2
  induction φ using A.testGr.induction with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | homog j φ hφ =>
    by_cases hj : j = i
    · subst j; rw [f.arg_back g h hφ]
    rw [s.kill (f.arg_degree.pres (g.arg_degree.pres hφ)) hj, s.kill hφ hj]

lemma label_back (h₂ : ∀ x, A.gr.Homog 2 x → g.op (f.op x) = x)
    {q} (hq : A.labelGr.Homog i q) : g.mapQ (f.mapQ q) = q := by
  have hq := A.label_homog.mp hq
  refine CGrade.Homog.twist_induction hq (isClosed_eq
    (g.mapQ.continuous.comp f.mapQ.continuous) continuous_id') ?_ ?_
  · intro a v hv
    have : g.part (f.part a) = a := Subtype.ext (h₂ _ a.prop)
    rw [mapQ, mapQ, map_tmul, map_tmul, h v hv, this]
  · intro _ _ hx hy; rw [map_add, map_add, hx, hy]

lemma packets_back (h₂ : ∀ x, A.gr.Homog 2 x → g.op (f.op x) = x)
    {x} (hx : (P.family.packetGr T X).Homog i x) :
    g.packets T (f.packets T x) = x :=
  P.family.packets_ext T
    (f.label_back g h h₂ ((P.family.packet_homog T).mp hx).1)
    (f.val_back T g h hx)
end Wire

lemma stable (f : A.Hom B)
    (hf : ∀ x, Q.σ (f.grade 2 x) = P.σ x) {n : ℤ} (hn : 2 ≤ n)
    (g : B →L[ℂ] A) (hg : B.gr.Pres A.gr g)
    (l : ∀ i, i ≤ n → ∀ x, A.gr.Homog i x → g (f x) = x)
    (r : ∀ i, i ≤ n → ∀ x, B.gr.Homog i x → f (g x) = x)
    (b : P.Bridge T Q T f (LinearMap.id (M := T.M.obj X))) :
    ((P.stage T).internal.gr X).Through ((Q.stage T).internal.gr X) n b.map := by
  let f' : P.Wire Q := ⟨f.L, f.pres, hf⟩
  let g' : Q.Wire P :=
    ⟨g, hg, fun x => by
      rw [← hf]
      exact congrArg _ (Subtype.ext (r _ hn _ x.prop))⟩
  have eq (x) : b.packets x = f'.packets T x := rfl
  have tu : (P.family.packetGr T X).Through (Q.family.packetGr T X) (n-1) b.packets := by
    refine ⟨b.degree.degree, ?_, ?_⟩
    · intro i x hi hx e
      rw [eq] at e
      rw [← f'.packets_back T g' (l _ (by omega)) (l _ hn) hx, e, map_zero]
    · intro i y hi hy
      refine ⟨_, g'.packets_pres T hy, ?_⟩
      rw [eq]
      exact g'.packets_back T f' (r _ (by omega)) (r _ hn) hy
  have tf : A.signed.Through B.signed.toGrade n f.L.toLinearMap :=
    ⟨f.isMap.degree.degree,
      fun hi hx e => by
        change f _ = 0 at e
        rw [← l _ hi _ hx, e, map_zero],
      fun hi hy => ⟨_, hg hy, r _ hi _ hy⟩⟩
  exact P.slot.stage_stable T A.relation Q.slot B.relation X
    A.gr.from_zero B.gr.from_zero (P.generators_from T X) (Q.generators_from T X)
    f.isMap.hom.toHom b.packets tf tu b.isMap.hom.toHom b.base b.gen b.internal.degree

lemma from_zero (P : Palette A L) (X) : ((P.stage T).internal.gr X).From 0 :=
  P.slot.stage_nonneg T A.relation X A.gr.from_zero (P.generators_from T X)

end OAI.NumberTheory.Langlands.Palette
