/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Cross
public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Dye
public import OAI.NumberTheory.RankCircuits.Lens.Stencil

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


namespace InclineLens
open Square Stairs

section
variable {z : Station} {s t : Slot} {p : HPrime} {k : ℕˢ}

lemma left (h : z.Pairing s t p k) (x) : z.Pairing (s.thin x) t p k := by
  refine ⟨h.low.mono (s.thin_le x),h.high,h.has,h.pos,?_⟩
  simp only [Slot.a,Slot.b,Slot.thin_I]
  exact ⟨h.left,h.right⟩

lemma right (h : z.Pairing s t p k) (x) : z.Pairing s (t.thin x) p k := by
  refine ⟨h.low,h.high.mono (t.thin_le x),h.has,h.pos,?_⟩
  simp only [Slot.a,Slot.b,Slot.thin_I]
  exact ⟨h.left,h.right⟩

end

variable {z : Station} {s t r u a b : Slot} {p : HPrime} {k : ℕˢ}



lemma focus_surj (h : z.Pairing s t p k) (l : r ≤ s) (m : u ≤ t)
    (g : z.Pairing r u p k) :
    (z.focus s t r u p).Surjective := by
  have e := (z.lo_surj g).comp (z.resY_surj_canon h.low l h.has)
  rw [← (z.focus_comm h l m g).1] at e
  rw [Hom.surjective_iff]
  intro y
  obtain ⟨x,a⟩ := Hom.surjective_iff.mp e y
  rw [Hom.comp_apply] at a
  exact ⟨_,a⟩

lemma grow (h : z.Pairing s t p k) (l : r ≤ s) (m : u ≤ t)
    (g : z.Pairing r u p k) (v : a ≤ r) (w : b ≤ u)
    (j : z.Pairing a b p k) :
    (z.focus s t r u p).ker ≤ (z.focus s t a b p).ker := by
  refine ker_le (g:=z.focus r u a b p) ?_
  apply Aperture.cancel_epi (z.lo_surj h)
  rw [Hom.comp_assoc,(z.focus_comm h l m g).1,
      ← Hom.comp_assoc,(z.focus_comm g v w j).1,
      Hom.comp_assoc,z.resY_comp h.low l h.has z.valid_canon v,
      (z.focus_comm h (v.trans l) (w.trans m) j).1]


lemma dim_left (h : z.Pairing s t p k) {x} (a : StairFrac x) :
    (z.Lens (s.thin x) t p).dim = z.G.res x * (z.Lens s t p).dim := by
  rw [z.dim_Lens (left h x), z.dim_Lens h, ← Scale.res_mul, s.thin_t a]
  · congr 1; ring
  · trop
  · trop [h.low,h.high,h.has]

lemma dim_right (h : z.Pairing s t p k) {x} (a : StairFrac x) :
    (z.Lens s (t.thin x) p).dim = z.G.res x * (z.Lens s t p).dim := by
  rw [z.dim_Lens (right h x), z.dim_Lens h, ← Scale.res_mul]
  · simp only [Slot.nu,Slot.a,Slot.b,t.thin_I,t.thin_t a]
    congr 1; ring
  · trop
  · trop [h.low,h.high,h.has]


def lo (h : z.Pairing s t p k) : Slope (z.Lens s t p) where
  tail x := (z.focus s t (s.thin x) t p).ker
  legal := by legal
  nested _ _ a b l := grow h (s.thin_le _) le_rfl (left h _) (s.thin_mono a b l) le_rfl (left h _)
  fair a := by
    rw [ker_dim (focus_surj h (s.thin_le _) le_rfl (left h _)),dim_left h a]; ring

lemma lo_suffix (h : z.Pairing s t p k) (x) :
    (z.lo s t p).image (z.suffixY s p .canon x) ≤ (lo h).tail x :=
  move_ker (z.focus_comm h (s.thin_le _) le_rfl (left h x)).1


def hi (h : z.Pairing s t p k) : Slope (z.Lens s t p) where
  tail x := (z.focus s t s (t.thin x) p).ker
  legal := by legal
  nested _ _ a b l := grow h le_rfl (t.thin_le _) (right h _) le_rfl (t.thin_mono a b l) (right h _)
  fair a := by
    rw [ker_dim (focus_surj h le_rfl (t.thin_le _) (right h _)),dim_right h a]; ring

lemma hi_suffix (h : z.Pairing s t p k) (x) :
    (z.hi s t p).image (z.suffixY t p .canon x) ≤ (hi h).tail x :=
  move_ker (z.focus_comm h le_rfl (t.thin_le _) (right h x)).2



lemma cross (h : z.Pairing s t p k) : 0 ≤ (lo h).flag.npair (hi h).flag := by
  refine Slope.pair_nonneg _ _ fun x y a b => ?_
  have e := right (left h x) y
  have l := s.thin_le x
  have r := t.thin_le y
  have d := Sub.dim_mono (sup_le
    (grow h l le_rfl (left h x) le_rfl r e)
    (grow h le_rfl r (right h y) l le_rfl e))
  rw [ker_dim (focus_surj h l r e),dim_right (left h x) b,dim_left h a] at d
  change ((lo h).tail x ⊔ (hi h).tail y).dim ≤ _ at d
  linear_combination d

lemma focus_natural (h : z.Pairing s t p k) (l : r ≤ s) (m : u ≤ t)
    (g : z.Pairing r u p k)
    (b : (z.Lens s t p) ⟶ₕ (z.Lens s t p)) (d : (z.Lens r u p) ⟶ₕ (z.Lens r u p))
    (e : (z.Y s p .canon) ⟶ₕ (z.Y s p .canon)) (f : (z.Y r p .canon) ⟶ₕ (z.Y r p .canon))
    (hb : b.comp (z.lo s t p) = (z.lo s t p).comp e)
    (hd : d.comp (z.lo r u p) = (z.lo r u p).comp f)
    (hef : (z.resY s r p .canon).comp e = f.comp (z.resY s r p .canon)) :
    (z.focus s t r u p).comp b = d.comp (z.focus s t r u p) := by
  apply Aperture.cancel_epi (z.lo_surj h)
  rw [Hom.comp_assoc,hb,← Hom.comp_assoc,(z.focus_comm h l m g).1,Hom.comp_assoc,hef,
      ← Hom.comp_assoc,← hd,Hom.comp_assoc,← (z.focus_comm h l m g).1,Hom.comp_assoc]

end InclineLens
end OAI.NumberTheory.RankCircuits.Collision
