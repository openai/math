module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Stamp
public import OAI.NumberTheory.Langlands.BracketMarks
import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Pull
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FracRestrict

/-!
# Testing product orders by one factor
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open CategoryTheory FundamentalCurve Sites Orders

variable {k : Type} [CommRing k] {D : Display k} {X : D.Test}

section

variable {P Q : Type} [AddCommGroup P] [Module ℝ P] [Lattice P] {L : Orders D P} [L.Law]
variable [AddCommGroup Q] [Module ℝ Q] {L' : Orders D Q}
variable {s t : L.S} {x : X.base.unop} {p q : P}

lemma Stamp.res (h : Stamp L X s x p q) (e : s ≤ t) : Stamp L X t x p q := by
  obtain ⟨u,r,a,b⟩ := h
  refine ⟨unitsMap (L.res e X) u, ?_, a.res e, ?_⟩
  · change L.res e X u.val = _
    rw [r, ← ConcreteCategory.comp_apply,L.inc_res]
  · rw [← map_inv]; exact b.res e

lemma Stamp.transport {f : P →ₗ[ℝ] Q} {v : L'.S} (h : Stamp L X s x p q)
    (i : L.Transports L' (.id _) f s v) :
    Stamp L' X v x (f p) (f q) := by
  obtain ⟨u,r,a,b⟩ := h
  refine ⟨unitsMap (i.map X) u, ?_, i.bound a, ?_⟩
  · change i.map X u.val = _
    rw [r]
    exact ConcreteCategory.congr_hom (Reg.inc_resO (i.patch X)) x
  · erw [← map_inv, ← map_neg]; exact i.bound b

lemma transport_id : L.Transports L (.id _) .id s s where
  fit := id
  patch := le_rfl
  ideal hp := by erw [Frac.restrict_id,Frac.image_refl,hp.ideal_mul_M]; rfl

end


open TopologicalSpace CompactlySupported

variable {Y : Type} [TopologicalSpace Y] {x : X.base.unop}

section
variable {M : Marks Y D} {s t : Compacts Y} {p q : C_c(Y, ℝ)}

public lemma stamp_marks (r : M.Fracs)
    (hs : tsupport p ⊆ (s : Set Y)) (hp : 0 ≤ p)
    (a : x ∈ ((M.ord (Pattern.bulge s p)).on X))
    (ht : tsupport q ⊆ (t : Set Y)) (hq : 0 ≤ q)
    (b : ∀ y ∈ ((M.ord (Pattern.bulge t q)).on X), x ∣ y)
    (e : s ≤ t) :
    Stamp M.orders X t x p q := by
  let := r.orders_law
  have h := r.patch_le_basic b
  rw [Pattern.foot_bulge ht] at h
  obtain ⟨v,hv⟩ : IsUnit (M.orders.inc t X x) := Reg.inc_unit h
  refine ⟨v,hv,?_,r.upper_bound ht hq b (by rw [← hv]; simp)⟩
  rw [hv, ← M.orders.inc_res e X, ConcreteCategory.comp_apply]
  exact (r.lower_bound hs hp a).res e
end

variable {Z : Type} [TopologicalSpace Z] {P : Permission Z} {M : P.Marking Y D}

public lemma stamp_piece (r : ∀ i, (M i).Fracs)
    (s : P.Support Y) (i : P.Marker) (p q : i.Part Y) {t}
    (h : Stamp (M i).orders X t x p.val q.val) (e : t ≤ (s i).val) :
    Stamp M.orders X s x (i.incl Y p) (i.incl Y q) := by
  let := (r i).orders_law
  let := M.ordLaws r
  obtain ⟨v,w,⟨a,b⟩,⟨c,d⟩⟩ := h.res e
  have st : Stamp (M.parts.orders i) X (s i) x p q :=
    ⟨v,w,⟨a,b⟩,c,d⟩
  exact st.transport (M.parts.transports_to_factor i transport_id
    (fun _ => i.proj_incl ..)
    (fun _ ne _ => Permission.Marker.proj_incl_of_ne ne _))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
