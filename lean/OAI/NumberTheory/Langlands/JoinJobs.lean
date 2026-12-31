module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Blade
public import OAI.NumberTheory.Langlands.GenericTensor

/-!
# Joining job families
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Lab

section
variable {K : LabelKit} {L L' : Lab K} {ι κ : Type*}
variable (A : (ι ⊕ κ) → Lab K)
variable (p : Parts L (fun i => A (.inl i))) (q : Parts L' (fun i => A (.inr i)))

/-- Juxtapose two label presentations on the left and right indices. -/
def Lab.Parts.lr : Parts (L.prod L') A where
  get
    | .inl i => fun x => p.get i x.1
    | .inr i => fun x => q.get i x.2
  isMap
    | .inl i => (p.isMap i).comp (.fst L L')
    | .inr i => (q.isMap i).comp (.snd L L')
  bij := by
    constructor
    · intro x y h
      exact Prod.ext (p.eq_of_get_eq fun i => congrFun h (.inl i))
        (q.eq_of_get_eq fun i => congrFun h (.inr i))
    · intro f
      obtain ⟨x,hx⟩ := p.bij.2 (fun i => f (.inl i))
      obtain ⟨y,hy⟩ := q.bij.2 (fun i => f (.inr i))
      exact ⟨(x,y), funext (fun | .inl i => congrFun hx i | .inr i => congrFun hy i)⟩

variable {D : Lab K → Type*}

lemma LatticeModifications.Weaver.weave_lr [Fintype ι] [Fintype κ]
    (G : Weaver D) (x : ∀ i, D (A i)) :
    G.weave (Parts.lr A p q) x =
      G.mul (G.weave p (fun i => x (.inl i))) (G.weave q (fun i => x (.inr i))) := by
  apply Weaver.tile_id_eq.mp
  rw [G.tile_weave,G.tile_mulPayload,G.tile_weave,G.tile_weave,Fintype.prod_sum_type]
  rfl

end

namespace LatticeModifications.Rates

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}

section
variable {ι κ : Type} (J : ι → LeafJob h) (J' : κ → LeafJob h)

abbrev sumRoutes (z : Routes J p) (z' : Routes J' p) :
    Routes (Sum.elim J J') p :=
  fun
    | .inl i => z i
    | .inr i => z' i

abbrev sumParts {L L' : Lab K} (P : Parts L (fun i => (J i).lab R))
    (Q : Parts L' (fun i => (J' i).lab R)) :
    Parts (L.prod L') (fun i => (Sum.elim J J' i).lab R) :=
  Parts.lr _ P Q

variable [Fintype ι] [Fintype κ]

lemma strum_sum [GenericKit.{0}] {C : Ac.{0}}
    [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    (D : Vox R p C) {L L' : Lab K} (P : Parts L (fun i => (J i).lab R))
    (Q : Parts L' (fun i => (J' i).lab R))
    (z : Routes J p) (z' : Routes J' p) :
    strum D (Sum.elim J J') (sumParts J J' P Q) (sumRoutes J J' z z') =
      D.weave.mul (strum D J P z) (strum D J' Q z') := by
  erw [strum,sumParts,D.weave.weave_lr]
  rfl

variable {J J'}

omit [Fintype Leg] [Fintype ι] [Fintype κ] in
lemma BladeSight.sum {z y : Routes J p} {z' y' : Routes J' p} {H : ℝ}
    (h : BladeSight J H z y) (h' : BladeSight J' H z' y') :
    BladeSight (Sum.elim J J') H (sumRoutes J J' z z') (sumRoutes J J' y y') where
  sane
    | .inl i => h.sane i
    | .inr i => h'.sane i
  bounded
    | .inl i => h.bounded i
    | .inr i => h'.bounded i
  see
    | .inl i => h.see i
    | .inr i => h'.see i

local notation "Ω" => Tilt p.val (Cp p.val)

omit [Fintype Leg] [Fintype ι] [Fintype κ] in
lemma BladeOn.sum {S} {V} {A} {z : Ω → Routes J p} {z' : Ω → Routes J' p}
    (h : BladeOn J S V A z) (h' : BladeOn J' S V A z') :
    BladeOn (Sum.elim J J') S V A (fun v => sumRoutes J J' (z v) (z' v)) where
  sane v hv := fun
    | .inl i => h.sane v hv i
    | .inr i => h'.sane v hv i
  bounded v hv := fun
    | .inl i => h.bounded v hv i
    | .inr i => h'.bounded v hv i
  plays
    | .inl i => h.plays i
    | .inr i => h'.plays i

end

variable {I : Type*} {U : UFrame I}
open Filter Topology

lemma FastJobs.sum {ι κ : I → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    {J : ∀ i, ι i → LeafJob h} {J' : ∀ i, κ i → LeafJob h}
    (h : FastJobs U J) (h' : FastJobs U J') :
    FastJobs U (fun i => Sum.elim (J i) (J' i)) where
  small := by
    simp only [Fintype.sum_sum_type]
    have H := h.small.add h'.small
    rw [add_zero] at H
    exact H
  aperture := by
    obtain ⟨C,hC⟩ := h.aperture
    obtain ⟨D,hD⟩ := h'.aperture
    use C + D
    filter_upwards [hC,hD] with i hi hi'
    rw [Fintype.sum_sum_type]
    exact add_le_add hi hi'
  uniform t := by
    filter_upwards [h.uniform t, h'.uniform t] with i hi hi'
    exact fun | .inl j => hi j | .inr j => hi' j

end LatticeModifications.Rates
end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

/-- Binary weaving realized by integral isomorphisms. -/
def Vox.Fused (D : Vox R p C) :=
  ∀ A B, ∃ e : IsoA (D.wire A ⊗ₒ D.wire B) (D.wire (A.prod B)), ∀ x y,
    D.weave.mul x y = ((gen C).map e.hom).push (x.tensor y)

end OAI.NumberTheory.Langlands.LatticeModifications
