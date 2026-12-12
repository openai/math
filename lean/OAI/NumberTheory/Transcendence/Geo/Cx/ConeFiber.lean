module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Cone
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-! Comparison between cone and fiber criteria and their long exact sequences. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx} {Y : Cx} {Z : Cx} {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z} {i j k : ℤ}

lemma coneFiber_δ (H : Homotopy (g.comp f) 0)
    (h : i+1=j) (z : (cone f).H i) :
    fiber.δ g h ((cone.desc g H).H i z) =
      (fiber.lift f H).H j (cone.δ f h z) := by
  subst j
  obtain ⟨z,hz,rfl⟩ := cl_surj z
  have m : X.Cycle (-cone.snd z) := (cone.cycle_snd hz).neg
  rw [Hom.H_cl _ hz, fiber.δ_cl _ (hz.map _), cone.δ_cl _ hz, reindex_refl, Hom.H_cl _ m,
    cl_eq_cl (fiber.cycle_δ_mk rfl (hz.map _)) (m.map _), bdry_iff rfl]
  refine ⟨fiber.mk (-cone.fst z) 0, ?_⟩
  ext <;> simp
  exact neg_eq_of_add_eq_zero_right ((cone.cycle_iff _).mp hz).1

lemma coneFiber_maps (H : Homotopy (g.comp f) 0) :
    (cone.les f).Maps (fiber.les g) (fiber.lift f H).H (Hom.id _).H (cone.desc g H).H where
  comm_f _ := by rw [← Hom.comp_H, ← Hom.comp_H, fiber.π_lift, Hom.id_comp]
  comm_g _ := by rw [← Hom.comp_H, ← Hom.comp_H, cone.desc_ι, Hom.comp_id]
  comm_δ _ _ h := AddMonoidHom.ext (coneFiber_δ H h)

lemma qiso_lift_iff_desc (H : Homotopy (g.comp f) 0) :
    (fiber.lift f H).Qiso ↔ (cone.desc g H).Qiso :=
  ⟨fun h => (coneFiber_maps H).right h Hom.qiso_id, (coneFiber_maps H).left Hom.qiso_id⟩

variable {X' : Cx} {Y' : Cx} {Z' : Cx} {f' : X' ⟶ₖ Y'} {g' : Y' ⟶ₖ Z'}

lemma cone_map_iff_fiber_map
    (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : f'.comp a = b.comp f) :
    (cone.map a b w).Qiso ↔ (fiber.map a b w).Qiso :=
  (qiso_iff_square (cone.iso_naturality a b w).symm (iso_qiso _) (iso_qiso _)).trans
    (Hom.qiso_shift _)

namespace FiberSeq

section

variable {H : Homotopy (g.comp f) 0} (s : FiberSeq f g H)
include s

lemma qiso_desc : (cone.desc g H).Qiso := (qiso_lift_iff_desc _).mp s.qiso

lemma δ_desc (h : i+1=j) (z : (cone f).H i) :
    s.δ h ((cone.desc g H).H i z) = cone.δ f h z := by
  apply (s.qiso j).1
  rw [s.lift_δ, coneFiber_δ]

lemma qiso_f_iff : f.Qiso ↔ Z.Acyclic := s.les.bijective_f_iff
lemma qiso_g_iff : g.Qiso ↔ X.Acyclic := s.les.bijective_g_iff

end

variable {w : g.comp f = 0} (s : FiberSeq f g (.ofEq w))
include s
omit s in
lemma cycle_g_of_lift (w : g.comp f = 0) (h : i+1=j) {x : X.E j} {y : Y.E i}
    (e : f.f j x = Y.d h y) : Z.Cycle (g.f i y) := by
  rw [cycle_iff h, g.comm, ← e]
  exact congrArg (fun k => k.f _ x) w

lemma δ_ofEq (h : i+1=j) {x : X.E j} {y : Y.E i}
    (hx : X.Cycle x) (e : f.f j x = Y.d h y) :
    s.δ h (Z.cl (g.f i y)) = X.cl x := by
  subst j
  have a : (cone f).Cycle (cone.mk y (-x)) := by simp [hx,e]
  have b := s.δ_desc rfl ((cone f).cl (cone.mk y (-x)))
  rw [Hom.H_cl _ a, cone.δ_cl _ a] at b
  simpa using b

lemma lift_class (h : i+1=j) (z : Z.H i) :
    ∃ y x, X.Cycle x ∧ f.f j x = Y.d h y ∧ Z.cl (g.f i y) = z := by
  subst j
  obtain ⟨z,rfl⟩ := (s.qiso_desc i).2 z
  obtain ⟨z,hz,rfl⟩ := cl_surj z
  rw [Hom.H_cl _ hz]
  simp only [cone.desc_f_apply, Homotopy.ofEq_s, AddMonoidHom.zero_apply, map_zero, add_zero]
  refine ⟨cone.fst z, -cone.snd z, (cone.cycle_snd hz).neg, ?_, rfl⟩
  rw [map_neg]
  exact neg_eq_of_add_eq_zero_left ((cone.cycle_iff _).mp hz).1

end FiberSeq
end OAI.NumberTheory.Transcendence.Cx
