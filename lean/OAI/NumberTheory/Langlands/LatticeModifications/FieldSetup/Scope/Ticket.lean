module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Coupon

/-!
# Placing wallet coins in the Persona box office
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL BoxOffice MulOpposite

private lemma fixed_stone
    {J D : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    [MulAction Jᵐᵒᵖ D] {U : Subgroup J} {s : Set D}
    (P : Plaques J D) (h : s ∈ P.large) (f : Plaques.Fixed U s) :
    Plaques.Fixed U (P.extend s) := by
  intro j hj
  have e : P.diagram ⁻¹' ((op j • ·) ⁻¹' P.extend s) = s := by
    calc
      _ = (op j • ·) ⁻¹' (P.diagram ⁻¹' P.extend s) := by
        ext; simp only [Set.mem_preimage, P.diagram_smul]
      _ = _ := by rw [P.diagram_preimage_extend h,f j hj]
  have cl := (P.clopen_extend h).preimage (continuous_const_smul (op j))
  exact (P.extend_preimage_diagram cl).symm.trans (congrArg _ e)

variable [HaveLocale]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {U : Set (AutoSpace S.n F)}

lemma Till.token (h : l.Till U) :
    letI := (l.setting Unit).action
    ∃ t : Token (l.setting Unit),
      ((l.setting Unit).plaques.diagram ⁻¹' t.U = {d | d () ∈ U}) ∧
      l.maproll (l.chip U h) = t.weight := by
  let := l.action
  let D := l.setting Unit
  let := D.action
  let s : Set D.D := {d | d () ∈ U}
  have a : s ∈ D.plaques.small :=
    l.geometry_OK.one_small.mpr ((l.geometry_OK.matches.small U).mpr h.1)
  have f : Plaques.Fixed (l.roster Unit).JBox s := by
    intro j hj
    ext d
    exact Set.ext_iff.mp (h.2 (j ()) (hj _ (Set.mem_univ ()))) (d ())
  have m := D.plaques.sub a
  have e := D.plaques.diagram_preimage_extend m
  let t : Token D :=
    ⟨_, ⟨D.plaques.clopen_extend m, fixed_stone _ m f⟩, e.symm ▸ a⟩
  refine ⟨t,e,Subtype.ext (Plaques.bfun_ext fun d => ?_)⟩
  have ee : D.plaques.diagram ⁻¹' t.U = s := e
  change (l.chip U h).val (d ()) = (D.plaques.diagram ⁻¹' t.U).indicator (fun _ => 1) d
  rw [chip_val, ee]
  by_cases p : d () ∈ U <;> simp [s,p]

lemma Mint.spanned {w : l.Weight} (m : l.Mint w) :
    Spanned (D := l.setting Unit) (l.maproll w) := by
  obtain ⟨_,_,h,c,rfl⟩ := m
  choose t _ e using fun i => Till.token (h i)
  let := (l.setting Unit).action
  refine ⟨_, inferInstance, t, c, ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,e]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
