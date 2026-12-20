/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.BarModel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth HX HX.Obj Square

set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} [C.Rolls] {X Y : C.Obj} {g : Scale}

/-- Visibility on the prefix of depth d. -/
abbrev seen (d : G.R) (U : X.Sub) := U ⊔ X.rollIm d

/-- Length visible on a hot prefix. -/
abbrev mass (d : G.R) (U : X.Sub) := U.leak (X.rollIm d)

@[legal] theorem legal_seen : Legal (@seen G _ C _) := by unfold seen; legal
@[legal] theorem legal_mass : Legal (@mass G _ C _) := by unfold mass; legal

namespace Seen
variable {d : G.R} {U V W : X.Sub}

theorem lower (d : G.R) (U : X.Sub) : U ≤ seen d U := le_sup_left

theorem mono (d : G.R) (h : U ≤ V) : seen d U ≤ seen d V := sup_le_sup h le_rfl

theorem formula (d : G.R) (U : X.Sub) :
    mass d U = (seen d U).dim - (X.rollIm d).dim := Sub.leak_eq ..

theorem mass_mono (d : G.R) (h : U ≤ V) :
    mass d U ≤ mass d V := Sub.leak_mono_left h _

theorem mass_pos (d : G.R) (U : X.Sub) :
    0 ≤ mass d U := Sub.leak_nonneg ..

theorem approx (h : seen d U ⊆ₐ[g] seen d V) :
    (mass d U).val ≤ₐ[g.v] (mass d V).val := by
  rw [formula,formula]
  rtrop -triggers only [h.approx_dim]

theorem close (h : seen d U ⊆ₐ[g] seen d V)
    (m : (mass d V).val ≤ₐ[g.v] (mass d U).val) :
    seen d U ≡ₐ[g] seen d V := by
  rw [formula,formula] at m
  apply h.eq_of_approx_dim
  rtrop -triggers only [m]

theorem incl (h : U ⊆ₐ[g] seen d V) : seen d U ⊆ₐ[g] seen d V := by
  intro x hx
  obtain ⟨u,hu,r,hr,rfl⟩ := Sub.mem_sup.mp hx
  exact (seen d V).add_mem (h hu) ((show X.rollIm d ≤ seen d V from le_sup_right) hr)

theorem through (f : X ⟶ₕ Y) (d : G.R) : f.image (X.rollIm d) ≤ Y.rollIm d := by
  rw [f.image_rollIm]
  exact Sub.roll_le_rollIm ..

theorem through_seen (f : X ⟶ₕ Y) (d : G.R) (U) :
    f.image (seen d U) ≤ seen d (f.image U) := by
  rw [seen,f.image_sup]; exact sup_le_sup le_rfl (through f d)

theorem image (f : X ⟶ₕ Y) (h : seen d U ⊆ₐ[g] seen d V) :
    seen d (f.image U) ⊆ₐ[g] seen d (f.image V) :=
  incl <| Hom.image_leAt.mpr <| (LeAt.of_le (lower d U)).trans
    (h.trans <| Hom.image_leAt.mp <| LeAt.of_le (through_seen f d V))

theorem congr (f : X ⟶ₕ Y) (h : seen d U ≡ₐ[g] seen d V) :
    seen d (f.image U) ≡ₐ[g] seen d (f.image V) :=
  ⟨image f h.1,image f h.2⟩

theorem reduce {κA : HX.Sig G} {A : HX G κA} {Z : A.Obj} {R : Z.Sub → X.Sub} {B : G.R}
    (b : BarModel B R) (p : 0 ≤ d) (m : g.Mod d.val)
    {I J : Z.Sub} (h : I ⊆ₐ[g] J) :
    seen d (R I) ⊆ₐ[g] seen d (R J) := by
  apply incl
  have a : (R I).leak (seen d (R J)) ≤ d * I.leak J := b.leak_sup le_rfl p _ _
  rw [Sub.leAt_eye]
  rtrop -triggers only [a,m,h.tiny,(R I).leak_nonneg (seen d (R J))]

theorem mass_gap (d : G.R) (h : U ≤ V) :
    mass d V - mass d U = V.leak (seen d U) := by
  rw [mass, mass, ← sup_eq_left.mpr h, Sub.sup_leak,add_sub_cancel_right,sup_eq_left.mpr h]

theorem mass_gap_image (d : G.R) (f : X ⟶ₕ Y) (h : U ≤ V) :
    mass d (f.image V) - mass d (f.image U) ≤ mass d V - mass d U := by
  rw [mass_gap d h, mass_gap d (f.image_mono h)]
  exact (Sub.leak_anti_right _ (through_seen f d U)).trans (f.leak_image_le ..)

theorem mass_sup (d : G.R) (U V : X.Sub) :
    mass d (U ⊔ V) ≤ mass d U + mass d V := by
  unfold mass
  rw [Sub.sup_leak]
  exact add_le_add (Sub.leak_anti_right _ le_sup_right) le_rfl

theorem pack (h : U ≤ V ⊔ W) (r s : ℝˢ)
    (lo : r + s ≤ₐ[g.v] (mass d U).val)
    (hi : (mass d V).val ≤ₐ[g.v] r)
    (hi' : (mass d W).val ≤ₐ[g.v] s) :
    (mass d V).val =ₐ[g.v] r ∧ seen d V ⊆ₐ[g] seen d U := by
  have e : (mass d (V ⊔ W)).val ≤ₐ[g.v] (mass d V).val + (mass d W).val := by
    rtrop -triggers only [mass_sup d V W]
  constructor
  · rtrop -triggers only [lo,hi,hi',e,mass_mono d h]
  · exact (LeAt.of_le (mono d le_sup_left)).trans
      (close (LeAt.of_le (mono d h)) (e.trans ((hi.add hi').trans lo))).2

omit [C.Rolls] in
theorem image_add (f r : X ⟶ₕ Y) (U : X.Sub) :
    (f + r).image U ≤ f.image U ⊔ r.image U := by
  intro s y hy
  obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp hy
  exact Sub.mem_sup.mpr ⟨_,Hom.mem_image.mpr ⟨x,hx,rfl⟩,
    _,Hom.mem_image.mpr ⟨x,hx,rfl⟩,by simp⟩
end Seen
end OAI.NumberTheory.RankCircuits.VF
