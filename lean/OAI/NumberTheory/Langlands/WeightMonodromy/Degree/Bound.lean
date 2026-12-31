module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Matrix
public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Torus
public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Weyl
import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Full

/-!
# Degree bound by testing on each component
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open Module LAG GM

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ (AlgClosure ℚ)}
  {X V W : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {σ τ : Gal(AlgClosure ℚ/E)}
variable {n : Type} [Fintype n] [DecidableEq n]
variable {b : Basis n (QpBar p) X} {δ : comps X b}

theorem taut_faithful (G : Subgroup (Gl n (QpBar p))) :
    Function.Injective (taut G).ρ := by
  intro x y h
  rw [taut_ρ, taut_ρ] at h
  exact Subtype.ext (Units.ext (Matrix.toLin'.injective h))

abbrev r {G : Subgroup (Gl n (QpBar p))} (T : Subgroup G) :=
  Nat.card (weights (taut G) T.subtype)

variable [TraceTheorem] [PNT.FrobeniusDensity]

section

variable {J : Type} [Finite J]

theorem record (h : HY X ι E) (y : Fiber (quotient X b) δ)
    (f : J → Gal(AlgClosure ℚ/E)) : Record X ι f y X.dim Unit := by
  have c := h.ok.1
  have q := quotient_ok b c
  obtain ⟨g,-,z⟩ := exists_test h f (rigid y c) Set.Subset.rfl (q.slice_open y) (q.slice_nonempty y)
  obtain ⟨s,p,-⟩ := (model y c).point (closed_cut _ _) g
  exact z.simple h p

theorem record_first (h : HY X ι E) (y : Fiber (quotient X b) δ) (e : δ = 1)
    (f : J → Gal(AlgClosure ℚ/E)) :
    ∃ T, Maximal (Torus (taut (connected X b))) T ∧ Record X ι f y (r T) (Weyl T) := by
  subst δ
  let G := cut (1 : comps X b)
  have c := h.ok.1
  obtain ⟨U,o,ne,t⟩ := open_full (continuous_map y c) (dense_one y) (taut_algebraic G)
  obtain ⟨g,hg,z⟩ := exists_test h f (rigid y c) (by simp [slice_one]) o ne
  obtain ⟨s,pnt,eq⟩ := (model y c).point (closed_cut _ _) g
  have : Affine (QpBar p) G := (closed_cut _ _).affine
  obtain ⟨T,tor,al⟩ := exists_torus (taut_algebraic G) pnt.split
    (by unfold Stable; rw [eq]; exact (t g hg).1)
    (by unfold Most; rw [eq]; exact (t g hg).2)
  obtain ⟨w,hw⟩ := weyl_realize tor.1.split (taut_faithful _) al
  let P (H : Subgroup (Gl n (QpBar p))) :=
    ∃ T, Maximal (Torus (taut H)) T ∧ Record X ι f y (r T) (Weyl T)
  apply (congrArg P (show G = connected X b from cut_one)).mp
  exact ⟨T, tor, z.record h pnt al.card.le w hw⟩

end

/-- Bound for a reference, basis and relative degree. -/
def Bound (X : FRep (QpBar p) (AbsGal F)) (b : Basis n (QpBar p) X)
    (d : ℕ) : Prop :=
  ∃ T, Maximal (Torus (taut (connected X b))) T ∧ Finite (Weyl T) ∧
    d * Nat.card (Weyl T) ≤ (r T).factorial *
      X.dim.factorial ^ (Nat.card (Classes (comps X b)) - 1)

theorem bound (b : Basis n (QpBar p) X) (h : HY X ι E) :
    Bound X b (rel E (dataField X ι E) le_dataField) := by
  have := dataField_finite h
  obtain ⟨f,hf⟩ := existsFamily E (dataField X ι E) le_dataField
  have q := quotient_ok b h.ok.1
  let y (i) := (q.nonempty (delta i)).some
  obtain ⟨T,tor,r⟩ := record_first h (y _) delta_one f
  refine ⟨T, tor, finite_weyl tor.1.split (taut_faithful _), ?_⟩
  simpa only [Nat.card_fin] using count h q f hf y r (fun i => record h _ f)
