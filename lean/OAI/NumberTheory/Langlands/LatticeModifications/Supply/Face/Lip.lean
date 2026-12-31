module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.FaceLab
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Wedge

/-!
# Widen the palette while keeping fee on the wedge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face

open XP Euler Lab
set_option autoImplicit false

variable (F G : Face) {R : Type} [CommSemiring R]

def seam : (Option F → R) →ₗ[R] (Option G → R) where
  toFun v := duo (F.extendTo G (v ∘ some)) (v none)
  map_add' x y := by
    change duo (F.extendTo G (x ∘ some + y ∘ some)) (x none + y none) = _
    rw [map_add, duo_add]
  map_smul' r v := by
    change duo (F.extendTo G (r • (v ∘ some))) (r • v none) = r • duo _ (v none)
    rw [map_smul, duo_smul]

lemma seam_duo (v : F → R) (s) : F.seam G (duo v s) = duo (F.extendTo G v) s := rfl

lemma rx_seam : rx (F.seam G) = F.seam G := by
  apply Euler.linearMap_ext
  intro i
  rw [← qr_axis, rx_qr]
  obtain ⟨x,s,e⟩ := exists_duo (axis (k := ℚ) i)
  rw [e, qr_duo, seam_duo, seam_duo, qr_duo, extendTo_qr]

lemma cx_seam : cx (F.seam G) = F.seam G := by
  apply Euler.linearMap_ext
  intro i
  rw [← rc_axis, cx_rc]
  obtain ⟨x,s,e⟩ := exists_duo (axis (k := ℝ) i)
  rw [e, rc_duo, seam_duo, seam_duo, rc_duo, extendTo_rc]

def hem : Route (Option F) (Option G) := Route.ofRat (F.seam G)

lemma hem_vec : (F.hem G).vec = F.seam G :=
  F.rx_seam G

lemma hem_lin : (F.hem G).lin = F.seam G := by
  rw [hem, Route.ofRat_lin, rx_seam, cx_seam]

lemma hem_apply (z) : F.hem G z = F.seam G z := by
  rw [hem, Route.ofRat_apply, rx_seam, cx_seam]

lemma extendTo_axis (sub : F ⊆ G) (i : F) :
    F.extendTo G (axis (k := R) i) = axis ⟨i.val, sub i.property⟩ := by
  classical
  funext j
  simp only [extendTo_apply, extend_apply, axis_eq_single, Pi.single_apply,
    Subtype.ext_iff]
  split
  · rfl
  · split
    · exact False.elim (by grind)
    · rfl

lemma hem_safe [Nonempty F] [Nonempty G] (sub : F ⊆ G) {a : ℚ} (ha : 0 < a) :
    (F.hem G).Safe (wedge F a).cone (wedge G a).cone := by
  apply (wedge_full ha).safe_of_map (wedge_full ha)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Plank.mem_map.mp hy
  rcases wedge_mem.mp hx with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [seam_duo, extendTo_axis F G sub]
    exact low_mem _ _
  · rw [seam_duo, extendTo_axis F G sub]
    exact high_mem _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face
