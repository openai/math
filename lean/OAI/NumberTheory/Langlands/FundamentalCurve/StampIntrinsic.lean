module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hymn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Rigid

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Stages

/-! Stamp. Global scalars and deletion convention. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Standard Shape Forms Sites Shadow

namespace Standard.Canvas
variable {k : Type} [Field k] (C : Canvas k)

structure Scalars : Prop where
  rigid (i) : (C.stage i).Rigid
  upstairs (i) : (C.sheet.obj i).Global
  downstairs (i) : (C.span.obj i).Global

private theorem supported (i) {I a} (h : a ∈ (C.stage i).word I) :
    C.read i a ∈ C.d.onWord I := by
  cases i <;> exact Stage.Obs.supp h (C.tone _)

theorem scalars_of (h : C.D.sc.PureScalar C.d) : C.Scalars := by
  have r (i) : (C.stage i).Rigid := by
    have := C.D.sc.nontrivial
    refine ⟨(C.read i).toRingHom.domain_nontrivial, fun a u => ?_⟩
    obtain ⟨I,J,d,k,l⟩ := Stage.disjoint_words a u
    obtain ⟨c,e⟩ := h _ (C.rat ..) I J (C.supported i k) (C.supported i l) d
    exact ⟨_,C.injective _ (e.trans (AlgHom.commutes _ c).symm)⟩
  refine ⟨r,fun i => (r i.obj.obj).global,fun i => ?_⟩
  intro a ha
  let q := (C.deck i).deck.incl
  obtain ⟨t,k,u⟩ := (r i.obj).global (fun x => a (q.obj x)) (fun f => by
    have h' := ha (q.map f)
    erw [q.base_map] at h'
    exact h')
  exact ⟨t,fun x => k ((C.deck i).deck.up x),fun c hc => u c fun x => hc (q.obj x)⟩

end Standard.Canvas
namespace Tower

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

theorem canvas_scalars [T.high.ExtraScores] : T.canvas.Scalars :=
  T.canvas.scalars_of T.high.pureScalar

end Tower

namespace Forms.Markings

variable {k : Type} [Field k] {D : Display k} {M : Markings D}

theorem omit_finset (s : Finset ℕ) : M.Omission (s.inf M) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; exact .top
  | @insert _ _ _ ih => rw [Finset.inf_insert]; exact .inf (.one _) ih

theorem finset_omit {V} (o : M.Omission V) : ∃ s : Finset ℕ, s.inf M = V := by
  induction o with
  | top => exact ⟨_, Finset.inf_empty⟩
  | one i => exact ⟨_, Finset.inf_singleton⟩
  | inf _ _ i j =>
    obtain ⟨s,rfl⟩ := i
    obtain ⟨t,rfl⟩ := j
    exact ⟨_, Finset.inf_union⟩

def Principal.stages (h : M.Principal) (X : D.Test) (b : Prop) :
    ((M.native b).dec X).Stages where
  S := Finset ℕ
  patch s := (s.inf M).on X
  anti _ _ e := (Finset.inf_mono e : _ ≤ Finset.inf _ M) X
  small s := by
    obtain ⟨g,p⟩ := (omit_finset s).principal h X
    exact ⟨g, ⟨_,omit_finset s,p.le⟩,p.ge⟩
  large _ := by
    rintro ⟨V,m,e⟩
    obtain ⟨s,rfl⟩ := finset_omit m
    exact ⟨_,e⟩

end Forms.Markings


namespace Standard.Canvas

variable {k : Type} [Field k] {C : Canvas k} {U : Deco.Family C.span.total}

theorem mid_principal (h : Rightful C.span U) (S e) : (C.midMarks S e).Principal :=
  fun i X => h.principal S e i ((C.sheet.map
    (show C.Arrow (mid S) (right S) from arrow C.K (Set.Subset.refl _) 1 1)).obj X)

end Standard.Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve
