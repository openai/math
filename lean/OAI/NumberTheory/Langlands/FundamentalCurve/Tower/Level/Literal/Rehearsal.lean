module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Part

/-!
# Combining parts for a close performance
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X Y Z : L.Spool}
variable {d e : Type} [Fintype d] [Fintype e]
variable {n : ℕ}

attribute [local instance low] InnerProductSpace.complexToReal

open Forms
variable [SecondCountableTopology T.K]
variable [B.Valid] [T.Valid] [HaveHeightSpectrum]
variable [Points B.k] [Points.FramesAPI B.k] [L.CoreScores] [L.Running]


open Align
variable {D : Type} {v : D → Legs n L.height} {δ : ℝ} {I J : Set (Fin n)}
variable {a : Instrument n d X} {b : Instrument n e Y}
variable {r : D → d → ℚ} {s : D → e → ℚ}

abbrev padMark (L : T.Level) [L.CoreScores] (n : ℕ) : ScriptMark L n :=
  L.metering.marking (room L n)

abbrev North (L : T.Level) [L.CoreScores] [L.Running] :=
  Facing (L := L) (H := L.harmonic) L.metering (.id)

local notation "H" => house L
local notation "b₀" => room L n
local notation "m₀" => padMark L n

lemma voice_part (hc : North L)
    {Q : B.R.NG} {a : Instrument n d (hard L Q)} {i A}
    (ga : a.Good) (ha : a.Voice i A) (hd : 0 ≤ δ)
    (he : ∀ j, L.rowDefect A.family (rationalRow (r j)) (v j i) ≤ δ ^ 2) :
    Part m₀ {i} v δ a r := by
  rintro t ⟨g,hg,hte⟩
  let p := a.frame.map t
  have hi x : p.phi x ∈ (H).leg b₀ i := by
    dsimp only [p]; rw [Framed.phi_map]
    refine (H).mem_leg_of_map _ _ _ (fun c u w eq => ?_) _
    change view u (t c) = view w (t c)
    rw [hte,hte,ha.act eq]
  let u : RowMap L n d := ((H).single b₀ i).comp (p.phi.codRestrict _ hi)
  have eq (x) (j) : accent m₀ u x j =
      (m₀).put (if j = i then p.phi (rationalRow x) else 0) := rfl

  have hp : Pitch A.family i (accent m₀ u) := by
    constructor
    · intro x j hij
      rw [eq, ite_eq_right hij]
      exact map_zero _
    · intro x y
      rw [eq, ite_eq_left rfl]
      exact hc.calibrated (ρ := a.act 1) (φ := t)
        ha.horizontal ha.strict ha.reads ha.strictAct hg (hte 1) _ _
  refine ⟨u,fun _ => (H).total_single ..,.solo ga ha.toSolo hp,?_⟩
  constructor
  · exact fun j l h => hp.support _ h
  · rintro j l (e : l = i)
    subst l
    exact le_of_sq_le_sq ((hp.agrees ..).trans_le (he j)) hd

variable {K : Club L n}

/-- A part for any nonempty set of legs. -/
lemma reaches (hc : North L) (hg : Gear K) (ha : Audition K)
    [Fintype D] (v : D → Legs n L.height) (hd : 0 < δ) (hne : I.Nonempty) :
    ∃ (d : Type) (_ : Fintype d) (X : L.Spool) (a : Instrument n d X) (r : D → d → ℚ),
      K.Ready a ∧ Part m₀ I v δ a r := by
  let P (I : Set (Fin n)) := ∃ (d : Type) (_ : Fintype d) (X : L.Spool)
      (a : Instrument n d X) (r : D → d → ℚ), K.Ready a ∧ Part m₀ I v δ a r
  have one (i) : P {i} := by
    obtain ⟨_,_,_,_,_,_,ra,va,e⟩ := ha i D (fun j => v j i) _ hd
    exact ⟨_,_,_,_,_,ra,voice_part hc ra.1 va hd.le e⟩
  have union {I J} : P I → P J → Disjoint I J → P (I ∪ J) := by
    rintro ⟨_,_,_,_,_,ra,pa⟩ ⟨_,_,_,_,_,rb,pb⟩ dis
    obtain ⟨_,_,_,_,hz,rc,blend⟩ := hg.blend ra rb
    have rb := hg.seat rb hz
    exact ⟨_,_,_,_,_,rc,pa.mix (pb.seat hz rb.1) ra.1.pos rb.1.pos dis rc.1 blend⟩
  have fin := I.toFinite
  induction I,fin using Set.Finite.induction_on with
  | empty => simp at hne
  | @insert i I hi _ ih =>
    obtain rfl | hn := I.eq_empty_or_nonempty
    · rw [Set.insert_eq, Set.union_empty]; exact one i
    rw [Set.insert_eq]
    exact union (one i) (ih hn) (Set.disjoint_singleton_left.mpr hi)

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
