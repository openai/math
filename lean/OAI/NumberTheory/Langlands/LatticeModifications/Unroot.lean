module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Toll
import OAI.NumberTheory.Langlands.LatticeModifications.MintMark

/-!
# Unframed toll and its relation to lens pricing
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Set

open MulOpposite

namespace Wall.Shape.Center

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  (c : S.Center) (C : Scene S F) (t : Tag R.p F.K) (h : ∀ j, C.tag j = t)
  {L : Type*} [MulAction R.JAllᵐᵒᵖ L] (Z : Set L)

lemma toll_eq_lens (D) (x : C.Strings) (l : L) :
    c.toll C t h Z D x l = lens (c.tube C t h) Z D x l := by
  apply le_antisymm
  · rw [c.toll_le_iff]
    refine ⟨lens_nonneg, ?_⟩
    intro j hj
    apply depth_le_of
    intro d hd h
    rcases le_or_gt d 0 with h'|h'
    · exact h'.trans lens_nonneg
    · exact le_lens h' hd j hj (h.resolve_left (not_le.mpr h'))
  · rw [lens_le_iff]
    obtain ⟨v,w⟩ := (c.toll_le_iff C t h Z (D:=D) (x:=x) (l:=l)).mp le_rfl
    exact ⟨v, fun d _ hd j hj ht => le_trans (c.le_depth C t h hd (.inr ht)) (w j hj)⟩

/-- Restrict to roots for lens pricing. -/
lemma toll_unroot {U : Set L} (sub : Z ⊆ U)
    (hit : ∀ d ∈ U, ∃ k ∈ R.JBox, op k • d ∈ Z)
    (D) (x : C.Strings) (l : L) :
    c.toll C t h U D x l = lens (c.tube C t h) Z D x l := by
  rw [toll_eq_lens]
  refine le_antisymm ?_ (lens_transport_le fun _ => fun v => sub v)
  refine lens_le_iff.mpr ⟨lens_nonneg, ?_⟩
  intro d hd leD j hu ht
  obtain ⟨k,hk,hz⟩ := hit _ hu
  apply le_lens hd leD (j*k)
  · rwa [op_mul,mul_smul]
  · rw [mul_inv_rev,mul_smul]
    exact c.smul_tube C t h (R.JBox.inv_mem hk) ht

lemma lens_le_toll {W : ℝ → Set C.Strings} {U : Set L}
    (sub : Z ⊆ U) (hW : ∀ d > 0, W d ⊆ c.tube C t h d)
    (D) (x : C.Strings) (l : L) :
    lens W Z D x l ≤ c.toll C t h U D x l := by
  rw [toll_eq_lens]
  exact lens_mono hW sub le_rfl

end Wall.Shape.Center

namespace FieldSetup.FanMap

open MGL Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  (s : S.FanMap) (l : S.Scope p)

variable [HaveLocale]

lemma rootLabels_subset_panel : s.rootLabels l ⊆ s.panel l := by
  let := l.action
  intro d hd
  change d () ∈ s.land
  rw [← s.cart_land l]
  exact ((s.rootLabels_iff l d).mp hd).mem

lemma hit_rootLabels :
    letI := (l.setting Unit).action
    ∀ d ∈ s.panel l, ∃ k ∈ (l.roster Unit).JBox, op k • d ∈ s.rootLabels l := by
  let := (l.setting Unit).action
  let := l.action
  intro d hd
  change d () ∈ s.land at hd
  rw [← s.cart_land l] at hd
  obtain ⟨j,hj⟩ := (s.cart l).mem_land.mp hd
  have hi := l.unitK.inv_mem hj.1
  refine ⟨(fun _ => j⁻¹), (l.roster Unit).mem_JBox.mpr (fun _ => hi),
    (s.rootLabels_iff l _).mpr ?_⟩
  have h := hj.smul l.geometry_OK hi
  rw [mul_inv_cancel] at h
  exact h

variable {S' : Shape (l.roster Unit)} (c : S'.Center) (C : Scene S' l.field)
  (t : Tag (l.roster Unit).p l.field.K) (h : ∀ j, C.tag j = t)

lemma toll_tube (D) (x : C.Strings) (d : AutoSpace S.n F) :
    letI := (l.setting Unit).action
    s.toll l (c.tube C t h) D x d =
      c.toll C t h (s.panel l) D x (fun _ => d) :=
  letI := (l.setting Unit).action
  (c.toll_unroot C t h _ (s.rootLabels_subset_panel l)
    (s.hit_rootLabels l) D x (fun _ => d)).symm

lemma toll_tube_represents (D) (x : C.Strings) (d : AutoSpace S.n F)
    {U} (hU : s.Represents l U) :
    letI := (l.setting Unit).action
    s.toll l (c.tube C t h) D x d =
      c.toll C t h U D x ((l.setting Unit).plaques.diagram (fun _ => d)) := by
  let := (l.setting Unit).action
  rw [toll_tube, c.toll_eq_lens, c.toll_eq_lens]
  apply lens_transport
  intro j
  rw [← (l.setting Unit).plaques.diagram_smul, hU]
  rfl

omit [HaveLocale] in
lemma toll_mono {W W' : ℝ → Set C.Strings} (hW : ∀ d > 0, W d ⊆ W' d)
    (D) (x : C.Strings) (d : AutoSpace S.n F) :
    s.toll l W D x d ≤ s.toll l W' D x d :=
  letI := (l.setting Unit).action
  lens_mono hW subset_rfl le_rfl

end FieldSetup.FanMap

end OAI.NumberTheory.Langlands.LatticeModifications
