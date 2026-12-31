module

public import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect
public import OAI.NumberTheory.Langlands.LatticeModifications.Grades
import OAI.NumberTheory.Langlands.LatticeModifications.Reverse

/-! # Jet arrows along a chain over perfect affines -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k}

section

open scoped Pointwise

variable {R B : Type} [CommRing R] [CommRing B]
variable {V : Type} [AddCommGroup V] [Module R V]
variable {z : R} {π : R →+* B} {r : ℕ} {L M : Submodule R V}

lemma IsModification.red_split (h : IsModification z π r L M) :
    Nonempty (Change π L ≃ₗ[B] stepKernel π L M × StepQuot π L M) :=
  h.hasRank.toFiniteProjective.equiv_prod (LinearMap.exact_subtype_mkQ _)
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)

lemma IsModification.red_iso (h : IsModification z π r L M)
    (H : Leg z π) (hz : Function.Injective (fun x : V ↦ z • x)) (hl : HasRank R L n) :
    Nonempty (Change π L ≃ₗ[B] Change π M) := by
  obtain ⟨f⟩ := h.red_split
  obtain ⟨g⟩ := (h.reverse H hl).red_split
  exact ⟨f ≪≫ₗ .prodComm .. ≪≫ₗ (stepQuotUp H hz h.le_divide).prodCongr
    (stepQuotReverse H h.le).symm ≪≫ₗ g.symm⟩

end

section

variable {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]

lemma Lat.Down.red_iso {L M : Lat p n R} {r} (h : Lat.Down r L M) :
    Nonempty (L.Red ≃ₗ[R] M.Red) :=
  IsModification.red_iso h (leg_p p R) (inverts_p ..).1 L.rank

omit [Finite E] in
lemma Lats.Edge.red_iso {L M : Lats p n E R} {s} (h : Lats.Edge s L M) (i : E) :
    Nonempty ((L i).Red ≃ₗ[R] (M i).Red) := by
  by_cases hi : i = s.factor
  · subst i
    cases hs : s.down
    · exact (h.up hs).red_iso.map (·.symm)
    · exact (h.down hs).red_iso
  · rw [h.inactive i hi]
    exact ⟨.refl ..⟩

omit [Finite E] in
lemma Chain.red_iso (x : Chain p w R) (i : E) :
    Nonempty ((x.src i).Red ≃ₗ[R] (x.tgt i).Red) := by
  rw [← x.v_length]
  suffices ∀ j ≤ w.length, Nonempty ((x.src i).Red ≃ₗ[R] (x.v j i).Red) from this _ le_rfl
  intro j hj
  induction j with
  | zero => rw [x.v_zero]; exact ⟨.refl ..⟩
  | succ j ih =>
    obtain ⟨f⟩ := ih (by omega)
    exact ((x.edge j hj).red_iso i).map f.trans

end

variable {A : CommAlgCat.{0} k} [PerfectRing A p]

lemma chain.exists_edge (x : chain p k w A) (l : ℕ∞) :
    ∃ a, (isoJet.gd p k n E l).Edge a x.src x.tgt := by
  obtain ⟨x,rfl⟩ := Chain.pt_bijective.surjective x
  let f (i : E) :
      (isoJet.Q p k n i).obj x.pt.src ≃ₗ[A] (isoJet.Q p k n i).obj x.pt.tgt :=
    (lat.redEquiv (L := x.src i) rfl).symm ≪≫ₗ (x.red_iso i).some ≪≫ₗ lat.redEquiv rfl
  obtain ⟨_, h, -⟩ := isoJet.exists_oneAct f
  obtain ⟨g, hg, -⟩ := isoJet.edge_exists_pt x.pt_src.symm x.pt_tgt.symm h zero_lt_one
  exact ⟨_, isoJet.edge_pt rfl rfl hg⟩

lemma chain.exists_jet (x : Spec A ⟶ chain p k w) (l : ℕ∞) :
    ∃ j : Spec A ⟶ isoJet p k n E l, j ≫ isoJet.src .. = x ≫ chain.src .. ∧
      j ≫ isoJet.tgt .. = x ≫ chain.tgt .. := by
  obtain ⟨a, h⟩ := exists_edge (x.app (𝟙 A)) l
  refine ⟨ofPoint a, ext_spec ?_, ext_spec ?_⟩ <;>
    erw [comp_app, ofPoint_id]
  · exact h.src
  · exact h.tgt

end OAI.NumberTheory.Langlands.LatticeModifications
