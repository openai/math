module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Census
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Product
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Twist

/-!
# Sign line from finite double cover of sheets
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites
variable {S G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

abbrev Poles := {z : ℂ // z ^ 2 = 1}

namespace Poles

def pos : Poles := ⟨1,by simp⟩
def swap (u : Poles) : Poles := ⟨-u.val,by rw [neg_sq,u.property]⟩

theorem cases (u : Poles) : u = pos ∨ u = swap pos := by
  rcases sq_eq_one_iff.mp u.property with h|h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

instance : Finite Poles :=
  Finite.of_surjective (fun b : Bool => if b then pos else swap pos) fun u => by
    rcases cases u with rfl|rfl
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩

theorem odd (f : Poles → ℂ) :
    (∀ u, f (swap u) = -f u) ↔ ∀ u, f u = u.val * f pos := by
  constructor
  · intro h u
    rcases cases u with rfl|rfl
    · simp [pos]
    rw [h]; simp [swap,pos]
  · intro h u
    rw [h (swap u), h u]
    simp [swap]

end Poles

/-- Sign multiplier for transport from a sheet s. -/
def polarity (ν : Sheeting G (S × Poles)) (g : G) (s : S) : ℂ :=
  (ν g (s, Poles.pos)).2.val

/-- A double cover with signed transitions (i.e. projections compatible,
and on the two labels a permutation). -/
structure Polar (σ : Sheeting G S) (ν : Sheeting G (S × Poles)) : Prop where
  proj : SheetEquivariance ν σ Prod.fst
  swap : SheetEquivariance ν ν (fun z => (z.1, Poles.swap z.2))

namespace Polar

variable {σ : Sheeting G S} {ν : Sheeting G (S × Poles)} (h : Polar σ ν)

theorem sq (ν : Sheeting G (S × Poles)) (g s) :
    polarity ν g s ^ 2 = 1 :=
  (ν g (s, Poles.pos)).2.property

include h in
theorem shift (g s u) : (ν g (s,u)).2.val = u.val * polarity ν g s :=
  (Poles.odd (fun v => (ν g (s,v)).2.val)).mp
    (fun v => congrArg (fun p => p.2.val) (h.swap g (s,v) |>.symm)) u

include h in
theorem mul (g g' s) :
    polarity ν (g*g') s = polarity ν g (σ g' s) * polarity ν g' s := by
  rw [mul_comm]
  have e := h.shift g (ν g' (s, Poles.pos)).1 (ν g' (s, Poles.pos)).2
  rw [Prod.mk.eta, show (ν g' (s, Poles.pos)).1 = _ from h.proj _ _] at e
  simpa [polarity] using e

def unit (u : Poles) : FrameGL Unit :=
  let m : Matrix Unit Unit ℂ := Matrix.of fun _ _ => u.val
  have e : m * m = 1 := by
    ext ⟨⟩ ⟨⟩
    simpa [Matrix.mul_apply,m, pow_two] using u.property
  ⟨m,m,e,e⟩

/-- The sign line, i.e. odd functions on the two sheets, evaluated at pos.
See `odd_transition`. This applies also if the finite cover is taken
on a flow quotient. -/
def line (h : Polar σ ν) : SheetRep σ Unit where
  mat := ⟨fun g s => unit (ν g (s, Poles.pos)).2,
    (continuous_of_discreteTopology
      (f := fun v : Shuffle (S × Poles) => fun s => unit (v (s, Poles.pos)).2)).comp ν.continuous⟩
  mat_one _ := by
    ext ⟨⟩ ⟨⟩
    simp [unit,Poles.pos]
  mat_mul g g' s := by
    ext ⟨⟩ ⟨⟩
    rw [Units.val_mul, Matrix.mul_apply, Fintype.sum_unique]
    exact h.mul ..

theorem line_val (g s) :
    (h.line.mat g s).val () () = polarity ν g s := rfl

/-- The line transition from s acts on the odd function as required:
odd function u ↦ u*z goes to the same value at the transported u. -/
theorem odd_transition (g s u z) :
    (ν g (s,u)).2.val * ((h.line.mat g s).val () () * z) = u.val * z := by
  rw [h.shift, line_val, mul_assoc, ← mul_assoc (polarity ..), ← pow_two, sq, one_mul]


include h in
theorem withTime (J : Type) [Group J] [TopologicalSpace J] :
    Polar (σ.withTime J) (ν.withTime J) :=
  ⟨fun g => h.proj g.1, fun g => h.swap g.1⟩

end Polar


/-- A sign character at the stabilizer is realized by a finite double cover. -/
theorem polar_exists [Finite S] [IsTopologicalGroup G] {σ : Sheeting G S}
    (tr : SheetTransitive σ) {i : H →ₜ* G} {s : S} (p : IsSheetStab σ s i)
    (χ : H →ₜ* ℂ) (hχ : ∀ x, χ x ^ 2 = 1) :
    ∃ ν, Polar σ ν ∧ ∀ x, polarity ν (i x) s = χ x := by
  let c := tr.cross s
  let f (g : G) (z : S × Poles) : S × Poles :=
    (σ g z.1, ⟨χ (c.back p g z.1) * z.2.val,
      by rw [mul_pow, hχ, z.2.property, one_mul]⟩)
  have o z : f 1 z = z := by cases z; ext <;> simp [f]
  have m g g' z : f (g*g') z = f g (f g' z) := by
    ext <;> simp [f,mul_assoc]

  let : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  have b : Continuous f := by
    refine continuous_pi fun z => ?_
    exact ((locallyDiscrete σ.continuous).comp (fun a => a z.1)).continuous.prodMk
      (((χ.continuous.comp (c.continuous_back p z.1)).mul continuous_const).subtype_mk _)

  let ν : Sheeting G (S × Poles) := {
    toFun g := .ofPerm ⟨f g, f g⁻¹,
      fun z => by rw [← m,inv_mul_cancel,o],
      fun z => by rw [← m,mul_inv_cancel,o]⟩
    map_one' := Shuffle.ext o
    map_mul' g g' := Shuffle.ext (m g g')
    continuous_toFun := by
      apply IsLocallyConstant.continuous
      rw [IsLocallyConstant.iff_eventually_eq]
      exact fun g => ((locallyDiscrete b).eventually_eq g).mono fun _ e =>
        Shuffle.ext (congrFun e) }
  refine ⟨ν, ⟨fun _ _ => rfl, fun g z => Prod.ext rfl (Subtype.ext ?_)⟩, ?_⟩
  · exact (mul_neg _ _).symm
  · intro x
    change χ (c.back p (i x) s) * 1 = _
    simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
open Shape Sites

variable {k : Type} [Field k] {C : Canvas k} [GalCompact C.K]
    {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {χ : AbsGal F →ₜ* ℂ} {S : Cof}

/-- Recipe input. Beyond the given field cover at stage S:
a finite cover (over the base) and specifying its absolute Galois set
(`read`: compatibility). Two **morphisms of these covers**,
the projection and the swap in the given sheet labels. And a condition
on the Galois set: realizing the requested sign character
on the fiber of the projection over the base leaf.
Thus all conditions are on covers, the pointed Galois sets and their maps. -/
structure PolarCard (a : C.Has (KF C.K ι) (right S)) (χ : AbsGal F →ₜ* ℂ) where
  cover : Sheeting (C.Band (right S)) (Leaves (KF C.K ι) × Poles)
  gal : Sheeting (AbsGal ℚ) (Leaves (KF C.K ι) × Poles)
  read : C.Services cover gal
  polar : Polar a.sheets cover
  realizes (x) : polarity gal (ι.galMap x) (↑(1 : C.K)) = χ x

theorem PolarCard.base_sign {a : C.Has (KF C.K ι) (right S)}
    (r : PolarCard a χ) (x : KF C.K ι) :
    polarity r.cover (C.pi (right S) x.val) (↑(1 : C.K)) = χ (KF.gal C.K ι x) := by
  rw [← r.realizes, KF.galMap_gal]
  unfold polarity
  rw [r.read]

/-- Such a finite cover can be used after some further deletion. -/
theorem Census.polarCard (c : C.Census) (a : C.Has (KF C.K ι) (right S))
    (χ : AbsGal F →ₜ* ℂ) (hχ : ∀ x, χ x ^ 2 = 1) :
    ∃ T, ∃ (_ : T.val ⊆ S.val) (b : C.Has (KF C.K ι) (right T)),
      Nonempty (PolarCard b χ) := by
  obtain ⟨τ,r,-⟩ := c.read a.sheets
  obtain ⟨tr,e⟩ := c.model ι a r
  have p : IsSheetStab τ (↑(1 : C.K)) ι.galMap :=
    ⟨(ι.galMap.continuous.isClosedEmbedding (ι.injective_galMap ι.finite)).isEmbedding,
      fun x => (e _).mpr ⟨_,rfl⟩, fun h => (e _).mp h⟩
  obtain ⟨ν,h,s⟩ := polar_exists tr p χ hχ
  obtain ⟨U,σ,g⟩ := c.complete ν

  let T := U.inter S
  have d : ok (right T) (right S) := Set.inter_subset_right
  have f : ok (right T) (right U) := Set.inter_subset_left
  have b := C.has_mono _ d a
  have r' := c.change d r
  rw [b.sheets_pull d a] at r'
  have g' := c.change f g
  exact ⟨T, d, b, ⟨_,_,g', ⟨(c.arrows _ g' r').mp h.proj, (c.arrows _ g' g').mp h.swap⟩, s⟩⟩


open Songbook

variable {a : C.Has (KF C.K ι) (right S)}

/-- Linearized odd functions on the double cover. -/
def PolarCard.timed (r : PolarCard a χ) : TimedVerse (i:=⟨right S⟩) a Unit :=
  (r.polar.withTime _).line

theorem PolarCard.signLine (r : PolarCard a χ) :
    SignLine r.timed (fun x => χ (KF.gal C.K ι x)) :=
  ⟨fun _ => Polar.sq r.cover _ _, r.base_sign⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
