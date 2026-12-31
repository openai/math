module

public import OAI.NumberTheory.Langlands.GM.Evaluation

/-!
# Rational coordinates: monotonicity
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open LocalWD Comparison

open Module
open scoped TensorProduct Kronecker

variable {k Γ W S : Type} [Field k] [CharZero k] [Group Γ] [Group W]
  [TopologicalSpace W] [WeilDegree W] [CommRing S] [Algebra k S]
  {C : Comparison k Γ W S}

variable {n : Type} [Fintype n] [DecidableEq n]
  {G : Subgroup (Gl n k)} {p : Γ →* G}

variable {J : Subgroup (Gl n k)}

omit [CharZero k] in
theorem restrict_alg (h : G ≤ J) {X : FRep k J} (hx : X.Algebraic) :
    (X.comp (Subgroup.inclusion h)).Algebraic :=
  tensorGenerated_iff.mp ((tensorGenerated_iff.mpr hx).comp (Subgroup.inclusion h))

namespace Coordinates

variable (c : Coordinates C p) (h : G ≤ J)

def up : Coordinates C ((Subgroup.inclusion h).comp p) where
  iso hx _ F := c.iso (restrict_alg h hx) F
  natural hx hy _ _ F F' f :=
    c.natural (restrict_alg h hx) (restrict_alg h hy) F F' (f.restrict _)
  tensor hx hy _ _ F F' := c.tensor (restrict_alg h hx) (restrict_alg h hy) F F'
  constant hx hd _ F :=
    c.constant (restrict_alg h hx) (by
      intro x hx
      exact hd (show Subgroup.inclusion h x ∈ _ from idComp_mono h hx)) F

theorem read_up [IsAlgClosed k] (e : Works C p)
    (d : Works C ((Subgroup.inclusion h).comp p)) (i : W ⊕ k) :
    ((c.up h).read d i).val = (c.read e i).val := by
  obtain ⟨D,⟨F⟩⟩ := d.adm (taut_algebraic J)
  exact ((c.up h).taut_eval d F i).symm.trans (c.taut_eval e F i)

end Coordinates

variable [IsAlgClosed k]

variable (C p) in
def HasGood (B : Subfield k) : Prop :=
  ∃ (e : Works C p) (c : Coordinates C p), c.Good e B

namespace HasGood

variable {B E : Subfield k}

theorem mono (h : HasGood C p B) (le : B ≤ E) : HasGood C p E := by
  obtain ⟨e,c,g⟩ := h
  exact ⟨e,c,g.mono le⟩

theorem up (h : HasGood C p B) (le : G ≤ J) {q : Γ →* J}
    (eq : ∀ g, (q g).val = (p g).val)
    (d : Works C q) : HasGood C q B := by
  obtain ⟨e,c,g⟩ := h
  have he : q = (Subgroup.inclusion le).comp p :=
    MonoidHom.ext (fun g => Subtype.ext (eq g))
  subst q
  exact ⟨d,c.up le,
    fun w => by rw [c.read_up le e]; exact g.1 w,
    by rw [c.read_up le e]; exact g.2⟩

theorem of_conj (e : Works C p) (c : Coordinates C p)
    {a : Gl n k} (ha : a ∈ idComp k G)
    (hw : ∀ w, Over B (a * (c.r e w).val * a⁻¹))
    (hn : Over B (a * (c.read e (.inr 1)).val * a⁻¹)) :
    HasGood C p B := by
  refine ⟨e,c.act ⟨a,idComp_le ha⟩ ha,fun w => ?_,?_⟩
  · rw [Coordinates.read_act]
    exact hw w
  · rw [Coordinates.read_act]
    exact hn

end HasGood

end OAI.NumberTheory.Langlands.GM
