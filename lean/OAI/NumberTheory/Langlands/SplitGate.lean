module

public import OAI.NumberTheory.Langlands.Panel
public import OAI.NumberTheory.Langlands.AF.AFTransport
import OAI.NumberTheory.Langlands.RelA.Distance

/-!
# Block-dependent gates

They commute with blockwise relations and with copied grading cuts. For two aligned
splittings of one object, choices of corresponding gates have low-rank difference.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {C D : Ac} {X Y : C} {ι κ : Type*}

namespace AT

variable {F G : AF C D}

theorem blockwise (a : AT F G) (S : Split X ι) :
    (a.app X).Blockwise (F.splitMap S) (G.splitMap S) :=
  fun _ => a.natural _

variable [Abel D] [Finite ι]

/-- Choose a natural transformation on each block. -/
def mix (S : Split X ι) (a : ι → AT F G) : Mor (F X) (G X) :=
  Mor.mix fun i => (a i).blockwise S

theorem mix_blockwise (S : Split X ι) (a : ι → AT F G) :
    (mix S a).Blockwise (F.splitMap S) (G.splitMap S) :=
  Mor.mix_blockwise _

theorem mix_apply (S : Split X ι) (a : ι → AT F G) (i) {x}
    (hx : x ∈ (F.splitMap S).block i) : mix S a x = (a i).app X x :=
  Mor.mix_apply _ _ hx

theorem mix_map [Finite κ] (S : Split X ι) (f : ι → κ) (a : κ → AT F G) :
    mix (S.map f) a = mix S (a ∘ f) :=
  (F.splitMap S).ext_mor_block fun i x hx => by
    rw [mix_apply _ (a ∘ f) _ hx]
    exact mix_apply _ _ (f i)
      ((F.splitMap S).block_le_part (show i ∈ f ⁻¹' {f i} from rfl) hx)

@[simp] theorem mix_const (S : Split X ι) (a : AT F G) :
    mix S (fun _ => a) = a.app X :=
  (F.splitMap S).ext_mor_block fun i _ hx => mix_apply _ _ i hx

theorem mix_maps [Abel C] {S : Split X ι} {T : Split Y ι} {R : RelA X Y}
    (hr : R.Blockwise S T) (a : ι → AT F G) :
    (F.relMap R).Maps (G.relMap R) (mix S a) (mix T a) := by
  intro x y h
  apply (G.relMap R).core_le (G.splitMap S) (G.splitMap T)
  rw [RelA.core_rel]
  intro i
  rw [← (mix_blockwise S a).apply, ← (mix_blockwise T a).apply,
    mix_apply _ _ i ⟨_, rfl⟩, mix_apply _ _ i ⟨_, rfl⟩]
  exact (a i).relMap_maps _ (F.relMap_blockwise hr {i} h)

end AT

namespace Panel

variable {Ω : Type} [Abel C] [Measured C] [Abel D] [Measured D] (P : Panel Ω C D)
variable [Finite ι]

section
variable (S : Split X ι)

def splitGateHom (e : ι → Equiv.Perm Ω) : Mor (P.J X) (P.J X) :=
  AT.mix S fun i => (P.gate (e i)).hom

theorem splitGateHom_mul (e d : ι → Equiv.Perm Ω) :
    splitGateHom P S (e * d) = splitGateHom P S e ≫ₐ splitGateHom P S d := by
  apply (P.J.splitMap S).ext_mor_block
  intro i x hx
  unfold splitGateHom
  rw [Mor.seq_apply, AT.mix_apply _ _ i hx,
    AT.mix_apply _ _ i ((AT.mix_blockwise _ _).block _ hx), AT.mix_apply _ _ i hx]
  rw [← Mor.seq_apply]
  exact congrArg (fun f : Mor (P.J X) _ => f x) (P.laws.gate_mul (e i) (d i) X)

theorem splitGateHom_one :
    splitGateHom P S 1 = aid _ :=
  (AT.mix_const S (P.gate 1).hom).trans (P.laws.gate_one X)

/-- Act with the chosen gate in each block. -/
def splitGate (e : ι → Equiv.Perm Ω) : IsoA (P.J X) (P.J X) where
  hom := splitGateHom P S e
  inv := splitGateHom P S e⁻¹
  hom_inv := by rw [← splitGateHom_mul, mul_inv_cancel, splitGateHom_one]
  inv_hom := by rw [← splitGateHom_mul, inv_mul_cancel, splitGateHom_one]

theorem splitGate_mul (e d) :
    (P.splitGate S (e * d)).hom = (P.splitGate S e).hom ≫ₐ (P.splitGate S d).hom :=
  splitGateHom_mul ..

@[simp] theorem splitGate_one :
    (P.splitGate S 1).hom = aid _ :=
  splitGateHom_one ..

theorem splitGate_inv (e) :
    (P.splitGate S e⁻¹).hom = (P.splitGate S e).inv :=
  rfl

theorem splitGate_map [Finite κ] (f : ι → κ) (e) :
    P.splitGate (S.map f) e = P.splitGate S (e ∘ f) :=
  IsoA.ext (AT.mix_map S f _)

@[simp] theorem splitGate_const (e : Equiv.Perm Ω) :
    P.splitGate S (fun _ => e) = (P.gate e).app X :=
  IsoA.ext (AT.mix_const _ _)

theorem splitGate_blockwise (e) :
    (P.splitGate S e).hom.Blockwise (P.J.splitMap S) (P.J.splitMap S) :=
  AT.mix_blockwise _ _

theorem splitGate_apply (e) (i) {x} (hx : x ∈ (P.J.splitMap S).block i) :
    (P.splitGate S e).hom x = ((P.gate (e i)).app X).hom x :=
  AT.mix_apply _ _ i hx

end

theorem splitGate_maps {S : Split X ι} {T : Split Y ι} {R : RelA X Y}
    (hr : R.Blockwise S T) (e) :
    (P.J.relMap R).Maps (P.J.relMap R) (P.splitGate S e).hom (P.splitGate T e).hom :=
  AT.mix_maps hr _

theorem splitGate_natural {S : Split X ι} {T : Split Y ι} {R : RelA X Y}
    (hr : R.Blockwise S T) (e) :
    P.J.relMap R ≫ᵣ (P.splitGate T e).hom.asRel =
      (P.splitGate S e).hom.asRel ≫ᵣ P.J.relMap R :=
  RelA.Maps.natural _ _ (P.splitGate_maps hr e) (P.splitGate_maps hr e⁻¹)

theorem splitGate_push {S : Split X ι} {T : Split Y ι} {R : RelA X Y}
    (hr : R.Blockwise S T) (e) (A : Sb (P.J X)) :
    (P.splitGate T e).hom.push ((P.J.relMap R).push A) =
      (P.J.relMap R).push ((P.splitGate S e).hom.push A) := by
  rw [← RelA.asRel_push, ← RelA.seq_push, P.splitGate_natural hr,
    RelA.seq_push, RelA.asRel_push]

theorem splitGate_grSub [LinearOrder κ] [Fintype κ]
    {S : Split X ι} {T : Split Y ι} {G : Grading X Y κ}
    (hg : G.Blockwise S T) (e) (A : Sb (P.J X)) :
    (P.splitGate T e).hom.push ((P.exactJ.gradingMap G).grSub A) =
      (P.exactJ.gradingMap G).grSub ((P.splitGate S e).hom.push A) := by
  simp only [Grading.grSub, AF.Exact.gradingMap_cut]
  induction Finset.univ (α := κ) using Finset.induction_on with
  | empty => simp
  | @insert k s _ ih => rw [Finset.sup_insert, Finset.sup_insert, Mor.push_sup, ih,
      P.splitGate_push (hg k)]

private theorem scales_splitGate : P.J.Scales 1 :=
  ⟨P.exactJ, fun X => (P.len_J X).trans (one_mul _).symm, zero_le_one⟩

open RelA

/-- Conjugate block-dependent gates into central coordinates. -/
def turnRel (L : Layout X ι) (e : ι → Equiv.Perm Ω) : RelA (P.J X) (P.J X) :=
  (P.J.relMap L.pack).flip ≫ᵣ (P.splitGate L.split e).hom.asRel ≫ᵣ P.J.relMap L.pack

@[simp] theorem turnRel_split (S : Split X ι) (e) :
    P.turnRel S.layout e = (P.splitGate S e).hom.asRel := by
  simp [turnRel, Split.layout]

theorem turnRel_map [Finite κ] (L : Layout X ι) (f : ι → κ) (e) :
    P.turnRel (L.map f) e = P.turnRel L (e ∘ f) := by
  simp only [turnRel, Layout.map, splitGate_map]

theorem turnRel_defect (L : Layout X ι) (e) :
    (P.turnRel L e).defect (len D) ≤ 2 * L.defect (len C) := by
  unfold turnRel
  apply le_trans (defect_seq ..)
  apply le_trans (add_le_add (le_refl _) (defect_seq ..))
  simp [P.scales_splitGate.defect_eq, Layout.defect, two_mul,
    defect_monic _ (P.splitGate L.split e).hom_monic]

theorem turnRel_aligns {L M : Layout X ι} {ε : ℝ}
    (h : L.Aligns (len C) M ε) (e) :
    (P.turnRel L e).dist₁ (len D) (P.turnRel M e) ≤ 2 * ε := by
  obtain ⟨R, h, _, h₁, h₂⟩ := h
  have h1 : (P.J.relMap L.pack).dist₁ (len D) (P.J.relMap R ≫ᵣ P.J.relMap M.pack) ≤ ε := by
    rwa [← P.exactJ.relMap_seq, P.scales_splitGate.dist₁_eq]
  have h2 : ((P.J.relMap L.pack).flip ≫ᵣ P.J.relMap R).dist₁ (len D)
      (P.J.relMap M.pack).flip ≤ ε := by
    rwa [dist₁_comm, ← dist₁_flip, flip_seq, RelA.flip_flip, RelA.flip_flip,
      ← AF.relMap_flip, ← P.exactJ.relMap_seq, P.scales_splitGate.dist₁_eq]
  rw [two_mul]
  unfold turnRel
  apply le_trans (dist₁_triangle ..)
  refine add_le_add ((dist₁_seq_right ..).trans ((dist₁_seq_right ..).trans h1)) ?_
  rw [← RelA.seq_assoc _ (P.J.relMap R), ← P.splitGate_natural h, RelA.seq_assoc (P.J.relMap R),
    ← RelA.seq_assoc]
  exact (dist₁_seq_left ..).trans h2

theorem turnRel_refines [Finite κ] {L : Layout X ι} {M : Layout X κ} {f : ι → κ} {ε : ℝ}
    (h : L.Refines (len C) M f ε) (e) :
    (P.turnRel L (e ∘ f)).dist₁ (len D) (P.turnRel M e) ≤ 2 * ε := by
  rw [← turnRel_map]
  exact P.turnRel_aligns h e

theorem rk_splitGate_aligns {S T : Split X ι} {ε : ℝ}
    (h : S.layout.Aligns (len C) T.layout ε) (e) :
    (len D).rk ((P.splitGate S e).hom - (P.splitGate T e).hom) ≤ ε := by
  have d := P.turnRel_aligns h e
  rw [turnRel_split, turnRel_split, dist₁_asRel_asRel] at d
  exact le_of_mul_le_mul_left d zero_lt_two

theorem rk_splitGate_refines [Finite κ] {S : Split X ι} {T : Split X κ} {f : ι → κ} {ε : ℝ}
    (h : S.layout.Refines (len C) T.layout f ε) (e) :
    (len D).rk ((P.splitGate S (e ∘ f)).hom - (P.splitGate T e).hom) ≤ ε := by
  rw [← splitGate_map]
  exact P.rk_splitGate_aligns h e

end Panel
end OAI.NumberTheory.Langlands
