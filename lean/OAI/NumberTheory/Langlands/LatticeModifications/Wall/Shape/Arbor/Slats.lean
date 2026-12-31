module

public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros
public import OAI.NumberTheory.Langlands.LatticeModifications.LatGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Tickets

/-!
# Slatted roofs

Between a blocked upper unipotent and its parabolic, with finite-field
constraints on the diagonal blocks. For the virtually-p argument only
the zeroes and finite fields on specified pairs of indices matter.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor

open _root_.CategoryTheory AG Space

structure Slats (n : ℕ) where
  black : Fin n → Fin n → Prop
  gray : Fin n → Fin n → Prop
  d : ℕ
  big : 1 < d
  rows (i : Fin n) : ∃ a b : ℕ, a ≤ i ∧ (i:ℕ) < b ∧
    (∀ j k : Fin n, a ≤ j → (k:ℕ) < a → black j k) ∧
    (∀ j k : Fin n, b ≤ j → (k:ℕ) < b → black j k) ∧
    (∀ j k : Fin n, a ≤ j → (j:ℕ) < b → a ≤ k → (k:ℕ) < b → gray j k)

namespace Slats
variable {n : ℕ}

def roof (s : Slats n) {A : Type} [CommRing A] (m : Matrix (Fin n) (Fin n) A) : Prop :=
  (∀ i j, s.black i j → m i j = 0) ∧
    ∀ i j, s.gray i j → m i j ^ s.d = m i j

open Polynomial in
lemma band (s : Slats n) {Γ k : Type} [Group Γ] [Field k]
    (m : Γ →* Matrix (Fin n) (Fin n) k) (h : ∀ g, s.roof (m g)) (i : Fin n) :
    ∃ t : Band _ _ m, t.lo ≤ i ∧ (i:ℕ) < t.hi := by
  classical
  obtain ⟨a,b,ai,ib,l,r,f⟩ := s.rows i
  refine ⟨{
    lo := a
    hi := b
    left := fun g _ _ x y => (h g).1 _ _ (l _ _ x y)
    right := fun g _ _ x y => (h g).1 _ _ (r _ _ x y)
    bound := ?_
  }, ai,ib⟩
  intro i j ai bi aj bj
  let P : Polynomial k := X ^ s.d - X
  have hp : P ≠ 0 := sub_ne_zero.mpr fun e => s.big.ne' (by
    simpa using congrArg natDegree e)
  refine P.roots.toFinset.finite_toSet.subset ?_
  rintro _ ⟨g,rfl⟩
  refine Multiset.mem_toFinset.mpr ((mem_roots hp).mpr ?_)
  simpa [IsRoot,P,sub_eq_zero] using (h g).2 i j (f i j ai bi aj bj)

end Slats

namespace Stem
variable {R : Roster} {S : Shape R} (t : Stem S)
  {l : ℕ} (hl : 0 < (l:ℕ∞)) {A B : R.Alg}

def inkpot (e : t.E) : t.trunk l A →* MatUnit t.n A where
  toFun g := MatUnit.map (R.digit₀ hl A) (g e)
  map_one' := map_one _
  map_mul' _ _ := map_mul _ _ _

lemma inkpot_map (e : t.E) (φ : A ⟶ B) (g : t.trunk l A) :
    MatUnit.map φ.hom.toRingHom (t.inkpot hl e g) =
    t.inkpot hl e ((t.trunk l).map φ g) := by
  ext
  exact R.map_digit₀ ..

lemma fill [PerfectRing A R.p] (x : t.E → MatUnit t.n A) :
    ∃ g : t.trunk l A, ∀ e, t.inkpot hl e g = x e := by
  let f := R.digit₀ hl A
  have surj (a : A) : ∃ b, f b = a := by
    obtain ⟨b,rfl⟩ := (ConcreteCategory.bijective_of_isIso (core.proj R.p A)).2 a
    exact ⟨JetRing.of (WittVector.teichmuller _ b),by
      unfold f Ground.digit₀
      rw [RingHom.comp_apply, JetRing.residue_of]
      simp⟩
  have one e : ∃ g : MatUnit t.n (R.Jet l A), MatUnit.map f g = x e := by
    choose u h using fun i j => surj ((x e).val i j)
    let U := Matrix.of u
    have eq : f.mapMatrix U = (x e).val := Matrix.ext h
    have ok : IsUnit U := by
      refine (Matrix.isUnit_iff_isUnit_det _).mpr (R.unit_digit₀ hl ?_)
      rw [f.map_det,eq,← Matrix.isUnit_iff_isUnit_det]; exact (x e).isUnit
    exact ⟨ok.unit,Units.ext eq⟩
  choose g hg using one
  exact ⟨g,hg⟩

def color (e : t.E) (i j : Fin t.n) (d : Option ℕ) :
    (QC.unit (t.trunk l)).Sec where
  eval x := match d with
    | none => (t.inkpot hl e x).val i j
    | some a => (t.inkpot hl e x).val i j ^ a - (t.inkpot hl e x).val i j
  naturality {A B x y} φ h := by
    subst y
    rw [← t.inkpot_map]
    cases d
    · rfl
    · exact (map_sub φ.hom _ _).trans (congrArg₂ (·-·) (map_pow ..) rfl)

variable (s : t.E → Slats t.n)

def hatch : Set (t.trunk l).Pt :=
  ⋂ e,
    (⋂ i, ⋂ j, ⋂ _ : (s e).black i j, (t.color hl e i j none).zeroSet) ∩
    (⋂ i, ⋂ j, ⋂ _ : (s e).gray i j, (t.color hl e i j (some (s e).d)).zeroSet)

lemma hatch_field {K : Type} [Field K] [Algebra R.k K]
    (g : t.trunk l (CommAlgCat.of R.k K)) :
    point g ⊥ ∈ t.hatch hl s ↔ ∀ e, (s e).roof (t.inkpot hl e g).val := by
  simp only [hatch,Set.mem_iInter,Set.mem_inter_iff,Slats.roof]
  refine forall_congr' fun e => and_congr ?_ ?_
  · exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      QC.Sec.zeroSet_field _ _
  · refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      (QC.Sec.zeroSet_field _ _).trans ?_
    exact sub_eq_zero

lemma closed_hatch : IsClosed (t.hatch hl s) := by
  unfold hatch
  refine isClosed_iInter fun e => IsClosed.inter ?_ ?_
  all_goals
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      QC.Sec.isClosed_zeroSet _ (QC.unit_isLine _).isBundle

end Stem
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor
