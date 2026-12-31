module

public import OAI.NumberTheory.Langlands.Beat
public import OAI.NumberTheory.Langlands.ED.FieldPass
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
import OAI.NumberTheory.Langlands.ED.FieldPass.FieldPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Peaks
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ED.FieldPass.Landing
import OAI.NumberTheory.Langlands.ED.FieldPencil

/-! # Echoes matched through passage -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace
open Arith Filter Topology

variable {I : Type} {R : Arith} {s : Scalar R}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {U : UFrame I} {S : Arith}
variable {p : Passage U (fun _ => R) S} {t : Scalar S}

/-- Scalar compatibility. -/
structure Pitch (p : Passage U (fun _ => R) S) (s : Scalar R) (t : Scalar S) : Prop where
  left : s.Valid
  right : t.Valid
  scalar (r) : p.unit.mor p.unit (fun _ => s r) = t r

variable [Division]
variable {J : I → V →ₗᵢ[ℂ] s.H}
variable {d : Type} [Fintype d]

/-- Land a specific width family B. -/
def Ringing (p : Passage U (fun _ => R) S) (s : Scalar R) (B : Diagram d S.B)
    (A : I → Diagram d R.B) : Prop :=
  Nonempty (FieldPass p A B) ∧ ∀ i, s.Horizontal (A i)

/-- Match at vector level with a specified reference family. -/
structure Matches (p : Passage U (fun _ => R) S) (s : Scalar R) (t : Scalar S)
    (J : I → V →ₗᵢ[ℂ] s.H)
    (B : Diagram d S.B) (x : d → ℂ) (v : V) : Prop where
  horizontal : t.Horizontal B
  tracks : ∃ A, Ringing p s B A ∧ Tracks U.f J (fun i => s.vec (A i) x) v

variable {B : Diagram d S.B} {x : d → ℂ} {v : V}

theorem Matches.inner [Division.Laws] [PencilExtension.{0}]
    (h : Matches p s t J B x v)
    {e : Type} [Fintype e] {B' : Diagram e S.B} {y : e → ℂ} {w : V}
    (k : Matches p s t J B' y w) (a : Pitch p s t) :
    ⟪t.vec B x, t.vec B' y⟫_ℂ = ⟪v, w⟫_ℂ := by
  obtain ⟨A,⟨⟨f⟩,ha⟩,u,hu,eq⟩ := h.tracks
  obtain ⟨A',⟨⟨f'⟩,ha'⟩,u',hu',eq'⟩ := k.tracks
  refine tendsto_nhds_unique (f.tendsto_inner f' (fun _ => a.left) a.right a.scalar
    ha h.horizontal ha' k.horizontal x y) ?_
  refine (hu.inner hu').congr fun i => ?_
  dsimp only at eq eq'
  rw [eq, eq', (J i).inner_map_map]

theorem Matches.lands [LiftRules p] (h : Matches p s t J B x v) :
    ∃ X, Lands p X B := by
  obtain ⟨A,⟨⟨f⟩,_⟩,_⟩ := h.tracks
  exact ⟨_, ⟨f.landing⟩⟩

/-- Produce horizontal limits matching all rows. -/
theorem Sounds.matches_all [LiftRules p] (a : Pitch p s t)
    {X : I → RelDiagram d R} {u : (d → ℂ) → V} {r : Width d → ℝ}
    (h : Sounds U.f s J X u r) :
    ∃ B, Lands p X B ∧ t.Horizontal B ∧
      (∀ W, Bundle.Firm (R := S) (B W) (r W)) ∧
      ∀ y, Matches p s t J B y (u y) := by
  obtain ⟨A,rfl,h⟩ := h
  obtain ⟨i⟩ := U.f.nonempty_of_neBot
  let := p.coherent_src i
  let := p.coherent
  let f := fieldPass p A (fun W => (h.peaks W).ui)
  have hx := f.horizontal a.scalar (fun i => (h.horizontal i).pencil)
    zero_lt_one (h.peaks 0).rank
  exact ⟨_, ⟨f.landing⟩, hx, fun W => (h.peaks W).firm (f.bridge W),
    fun y => ⟨hx,A,⟨⟨f⟩,h.horizontal⟩, h.tracks y⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
