module

public import OAI.NumberTheory.Langlands.LocalArcExists
import OAI.NumberTheory.Langlands.LField.Closure
import OAI.NumberTheory.Langlands.ProlongExists

/-!
# Common refinements of local arcs
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace LocalArc

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : Place F} {P : Prolong K ι v}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {w : Place E} {Q : Prolong K ι' w}
  {L : Type} [Field L] [NumberField L] {ι'' : ClosureHom ℚ L}
  {u : Place L} {R : Prolong K ι'' u}

lemma k_injective (b c : LocalArc P Q) (h : b.a.k = c.a.k) : b = c := by
  refine a_injective (MotionArc.ext (ι.comp_right_cancel ι.finite ?_) h)
  have e := b.a.eq
  rw [h] at e
  exact (ClosureHom.auto _).comp_right_cancel (ClosureHom.finite _) (e.trans c.a.eq.symm)

private lemma larger (b : LocalArc P Q) {M : LField} (h : LField.of (b.a.f.comp ι) ≤ M)
    {t : Place M} {S : Prolong K M.base t} (e : S.pt = P.pt) :
    ∃ b' : LocalArc Q S, (b'.comp b).a.k = 1 := by
  have he : ((LField.map h).comp ι').comp (.auto (GalCompact.gal K b.a.k⁻¹)) = M.base := by
    have h' : ι'.comp (.auto (GalCompact.gal K b.a.k⁻¹)) = b.a.f.comp ι := by
      conv_lhs => enter [1]; rw [← b.a.eq]
      rw [map_inv, ClosureHom.comp_assoc, ← ClosureHom.auto_mul, mul_inv_cancel,
        ClosureHom.auto_one,ClosureHom.comp_id]
    rw [ClosureHom.comp_assoc,h',LField.map_comp]
  let a : MotionArc K ι' M.base := ⟨_,_,he⟩
  have hc : a.k ∈ PlacePt.transport S.pt Q.pt := by
    rw [e]
    exact PlacePt.inv_mem_transport b.carries
  obtain ⟨b',hb'⟩ := exists_carries a hc
  exact ⟨b',by simp [hb',a]⟩

theorem common (b : LocalArc P Q) (c : LocalArc P R) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (ιM : ClosureHom ℚ M)
      (t : Place M) (S : Prolong K ιM t)
      (b' : LocalArc Q S) (c' : LocalArc R S), b'.comp b = c'.comp c := by
  let M := LField.of (b.a.f.comp ι) ⊔ LField.of (c.a.f.comp ι)
  obtain ⟨S,e⟩ := Prolong.exists_pt M.base _ P.pt rfl
  obtain ⟨b',hb⟩ := larger b le_sup_left e
  obtain ⟨c',hc⟩ := larger c le_sup_right e
  exact ⟨_,_,_,_,_,S,b',c',k_injective _ _ (hb.trans hc.symm)⟩

end OAI.NumberTheory.Langlands.LocalArc
