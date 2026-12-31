module

public import OAI.NumberTheory.Langlands.MixedCut
import OAI.NumberTheory.Langlands.RelA.Conveys
import OAI.NumberTheory.Langlands.Grading.GradeMono
import OAI.NumberTheory.Langlands.Layout.Align

/-!
# Linking layout boards

Lifting a central movement to laid-out subobjects. Used for the session movement API.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Panel
open scoped Ac

variable {Ω : Type} {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D] (P : Panel Ω C D)
variable {X Y Z : C} {ι κ σ : Type} (L : Layout X ι)

abbrev Board := Sb (P.J L.obj)
abbrev steady (a : P.Board L) := (P.J.splitMap L.split).Stable a
abbrev stamp (a : P.Board L) := (P.J.relMap L.pack).push a

variable [Finite ι]

abbrev twist (e : ι → Equiv.Perm Ω) (a : P.Board L) : P.Board L :=
  (P.splitGate L.split e).hom.push a

abbrev mark (x : ι → BookPoint Ω) (t : ℝ) : P.Board L :=
  P.mixedCut L.split x t

theorem steady_twist (e) {a} (ha : P.steady L a) :
    P.steady L (P.twist L e a) :=
  (P.splitGate_blockwise L.split e).asRel.stable_push ha

theorem twist_mul (e d) (a) :
    P.twist L (e*d) a = P.twist L d (P.twist L e a) := by
  rw [twist, splitGate_mul, Mor.seq_push]

theorem twist_one (a) : P.twist L 1 a = a := by simp [twist, splitGate_one]

theorem stamp_twist_const (e) (a) :
    P.stamp L (P.twist L (fun _ => e) a) =
      ((P.gate e).app X).hom.push (P.stamp L a) := by
  unfold twist stamp
  rw [splitGate_const, ← RelA.asRel_push, ← RelA.seq_push, ← AI.relMap_natural, RelA.seq_push]
  rfl

theorem stamp_twist_error (e) (a) :
    dist ((P.turnRel L e).push (P.stamp L a)) (P.stamp L (P.twist L e a)) ≤
      L.defect (len _) := by
  unfold turnRel stamp twist
  rw [RelA.seq_push, RelA.seq_push, ← RelA.asRel_push]
  apply (RelA.dist_push_right ..).trans
  apply (RelA.dist_push_right ..).trans
  exact (RelA.dist_push_push ..).trans (P.scales_J.defect_eq _).le

variable [Finite κ]

/-- A lift of the movement to boards, with approximate stamp and mark compatibility. -/
structure Bridge (M : Layout Y κ) (f : ι → κ) (g : Sb (P.J X) → Sb (P.J Y))
    (δ : ℝ) (h : P.Board L → P.Board M) : Prop where
  steady {a} : P.steady L a → P.steady M (h a)
  twist (e a) : h (P.twist L (e ∘ f) a) = P.twist M e (h a)
  stamp (a) : dist (g (P.stamp L a)) (P.stamp M (h a)) ≤ δ
  mark (x t) : dist (h (P.mark L (x ∘ f) t)) (P.mark M x t) ≤ δ
  dist_le (a b) : dist (h a) (h b) ≤ dist a b
  central (a b) : dist (g a) (g b) ≤ dist a b

def Link (M : Layout Y κ) (f : ι → κ) (g : Sb (P.J X) → Sb (P.J Y))
    (δ : ℝ) : Prop := ∃ h, P.Bridge L M f g δ h

variable {L} {M : Layout Y κ}

section
variable {P} {f : ι → κ} {g : Sb (P.J X) → Sb (P.J Y)} {δ ε : ℝ}

theorem Link.mono (hl : P.Link L M f g δ) (hle : δ ≤ ε) : P.Link L M f g ε := by
  obtain ⟨h,hh⟩ := hl
  exact ⟨h,{ hh with
    stamp := fun a => (hh.stamp a).trans hle
    mark := fun x t => (hh.mark x t).trans hle }⟩

theorem Link.trans [Finite σ] {N : Layout Z σ} (hl : P.Link L M f g δ)
    {u v} (hm : P.Link M N u v ε) : P.Link L N (u ∘ f) (v ∘ g) (δ + ε) := by
  obtain ⟨h,hh⟩ := hl
  obtain ⟨k,hk⟩ := hm
  refine ⟨k ∘ h, fun ha => hk.steady (hh.steady ha), ?_, ?_, ?_,
    fun _ _ => (hk.dist_le ..).trans (hh.dist_le ..),
    fun _ _ => (hk.central ..).trans (hh.central ..)⟩
  · intro e a
    simp only [← Function.comp_assoc, Function.comp_apply, hh.twist, hk.twist]
  · intro a
    exact (dist_triangle _ _ _).trans (add_le_add ((hk.central ..).trans (hh.stamp a)) (hk.stamp _))
  · intro x t
    exact (dist_triangle _ _ _).trans (add_le_add ((hk.dist_le ..).trans (hh.mark (x ∘ u) t)) (hk.mark x t))

end

theorem link_post (L : Layout X ι) (R : RelA X Y) :
    P.Link L (L.post R) id (P.J.relMap R).push 0 := by
  refine ⟨fun a => a, fun h => h, fun _ _ => rfl, ?_,
    fun _ _ => dist_le_zero.mpr rfl, fun _ _ => le_rfl, RelA.dist_push_right _⟩
  intro a
  change dist _ ((P.J.relMap (L.pack ≫ᵣ R)).push a) ≤ _
  rw [P.exactJ.relMap_seq, RelA.seq_push]
  exact dist_le_zero.mpr rfl

theorem link_map (L : Layout X ι) (f : ι → κ) : P.Link L (L.map f) f id 0 := by
  refine ⟨fun a => a, ?_, ?_, fun _ => dist_le_zero.mpr rfl, ?_,
    fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  · intro a ha
    exact ha.map f
  · intro e a
    exact congrArg (fun i : IsoA _ _ => i.hom.push a) (P.splitGate_map _ f e).symm
  · exact fun _ _ => dist_le_zero.mpr (P.mixedCut_map ..).symm

theorem link_align {N : Layout X ι} {ε : ℝ}
    (h : L.Aligns (len C) N ε) : P.Link L N id id ε := by
  obtain ⟨R,hr,hd,he,-⟩ := h
  refine ⟨(P.J.relMap R).push, fun ha => (P.J.relMap_blockwise hr).stable_push ha,
    fun e a => (P.splitGate_push hr e a).symm, ?_,
    fun x t => (P.push_mixedCut_error hr x t).trans hd,
    RelA.dist_push_right _, fun _ _ => le_rfl⟩
  intro a
  rw [id_eq, stamp, stamp, ← RelA.seq_push, ← P.exactJ.relMap_seq]
  apply (RelA.dist_push_left ..).trans
  rw [P.scales_J.dist₁_eq]
  exact he

theorem link_refine {N : Layout X κ} {ε : ℝ} {f}
    (h : L.Refines (len C) N f ε) : P.Link L N f id ε :=
  ((P.link_map L f).trans (P.link_align h)).mono (by simp)

theorem link_grade [Fintype σ] [LinearOrder σ] {N : Layout Y ι} {ε : ℝ}
    (G : Grading X Y σ) (h : G.Copies (len C) L N ε) :
    P.Link L N id (P.exactJ.gradingMap G).grSub (3 * ε) := by
  obtain ⟨_,_,S,T,H,R,hb,hd,hL,hN⟩ := h
  have mid : P.Link ⟨_,S,R⟩ ⟨_,T,H.grRel G R⟩ id (P.exactJ.gradingMap G).grSub ε := by
    refine ⟨(P.exactJ.gradingMap H).grSub, ?_, fun e a => (P.splitGate_grSub hb e a).symm,
      ?_, fun x t => (dist_le_zero.mpr (P.gr_mixedCut hb x t)).trans
        ((RelA.defect_nonneg ..).trans hd),
      Grading.dist_grSub _, Grading.dist_grSub _⟩
    · exact fun ha => (P.exactJ.gradingMap_blockwise hb).grSub ha
    · intro a
      have h := Grading.dist_push (P.exactJ.gradingMap H) (P.exactJ.gradingMap G) (P.J.relMap R) a
      rw [← P.exactJ.relMap_grRel, P.scales_J.defect_eq] at h
      exact h.trans hd
  exact (((P.link_align hL).trans mid).trans (P.link_align hN.symm)).mono (by linarith)

theorem Bridge.stamp_mark {P : Panel Ω C D} {f : ι → κ} {g δ h}
    (hb : P.Bridge L M f g δ h) (x t) :
    dist (g (P.stamp L (P.mark L (x ∘ f) t))) (P.stamp M (P.mark M x t)) ≤ δ + δ :=
  (dist_triangle _ _ _).trans (add_le_add (hb.stamp _)
    ((RelA.dist_push_right ..).trans (hb.mark x t)))

end OAI.NumberTheory.Langlands.Panel
