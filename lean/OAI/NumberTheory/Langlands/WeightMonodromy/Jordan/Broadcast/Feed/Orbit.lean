module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Broadcast.Feed

/-!
# Orbit names and transport
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Broadcast

open Label Filter

set_option autoImplicit false

variable {G E : Type} [Group G] [Field E] [NumberField E]
variable {S : Script G E} {a : ℤ} {r : ℝ} {k : ℕ} {b : Base}
variable {K : Net S a r k b}

namespace Feed

variable {s : FieldAt b} {t i : ℕ} (F : Feed K s t i)

abbrev Vert (s : FieldAt b) (p : Slice K) := {x : s.K.G // s.res x ∈ p.keys}

def equiv (p : Slice K) : Setoid (Vert s p) :=
  Setoid.comap (fun x ↦ x.val) (QuotientGroup.rightRel (S.I.map F.f))

abbrev Orbit (p : Slice K) := Quotient (F.equiv p)
abbrev orb {p : Slice K} (x : Vert s p) : F.Orbit p := Quotient.mk _ x

def Plays {p : Slice K} (o : F.Orbit p) (g : G) : Prop :=
  ∃ x, F.orb x = o ∧ F.f g = x.val

variable {p : Slice K}

theorem equiv_iff (x y : Vert s p) :
    F.equiv p x y ↔ y.val * x.val⁻¹ ∈ S.I.map F.f := QuotientGroup.rightRel_apply

theorem orbit (x y : Vert s p) (h : y.val * x.val⁻¹ ∈ s.v.inertia ℚ) :
    F.orb x = F.orb y := by
  have h' := F.down h
  rw [map_mul,map_inv] at h'
  have e := p.good.2 _ x.property _ y.property h'
  apply Quotient.sound
  exact (F.equiv_iff ..).mpr (F.contains h (by rw [map_mul,map_inv,e,mul_inv_cancel]))

theorem lift_vert (x : Vert s p) : ∃ g, F.f g = x.val := F.lift _ (p.lift x.property)

include F in
theorem inhabited_vert (p : Slice K) : Nonempty (Vert s p) := by
  obtain ⟨g,hg⟩ := p.good.1
  obtain ⟨x,rfl⟩ := p.lift hg
  exact ⟨⟨F.f x,by rwa [F.res]⟩⟩

theorem pin (x : Vert s p) {g} (h : F.Plays (F.orb x) g) :
    ∃ j ∈ S.I, F.f (j*g) = x.val := by
  obtain ⟨y,e,hy⟩ := h
  obtain ⟨j,hj,hx⟩ := (F.equiv_iff ..).mp (Quotient.exact e)
  exact ⟨j,hj,by rw [map_mul,hx,hy,inv_mul_cancel_right]⟩

theorem pin_pair (o : F.Orbit p) {v w} (hv : F.Plays o v) (hw : F.Plays o w) :
    ∃ j ∈ S.I, F.f (j*v) = F.f w := by
  obtain ⟨x,rfl,e⟩ := hw
  rw [e]
  exact F.pin x hv

theorem transport {u : FieldAt b} {t' i' : ℕ} (U : Feed K u t' i') (p q : Slice K)
    (ρ : s.K.G →* u.K.G) (co : ∀ g, ρ (F.f g) = U.f g)
    (z : G) (hz : ∀ j ∈ S.I, z*j*z⁻¹ ∈ S.I)
    (h : ∀ g, g ∈ p.keys ↔ K.c z * g ∈ q.keys) :
    ∃ f : F.Orbit p → U.Orbit q,
      (∀ x y, y.val = U.f z * ρ x.val → f (F.orb x) = U.orb y) ∧
      (∀ o g, F.Plays o g → U.Plays (f o) (z*g)) := by
  let m : Vert s p → Vert u q := fun x ↦ ⟨U.f z * ρ x.val, by
    obtain ⟨g,eg⟩ := F.lift_vert x
    rw [← eg,co,map_mul,U.res,U.res,← h,← F.res,eg]
    exact x.property⟩
  have hm (x y) (e : F.equiv p x y) : U.equiv q (m x) (m y) := by
    obtain ⟨j,hj,hxy⟩ := (F.equiv_iff ..).mp e
    apply (U.equiv_iff ..).mpr
    refine ⟨_,hz j hj,?_⟩
    change U.f (z * j * z⁻¹) = U.f z * ρ y.val * (U.f z * ρ x.val)⁻¹
    rw [map_mul,map_inv,map_mul,← co j,hxy,map_mul,map_inv,mul_inv_rev]
    simp only [mul_assoc]
  refine ⟨Quotient.map m (fun _ _ ↦ hm _ _), ?_, ?_⟩
  · intro x y e
    rw [show y = m x from Subtype.ext e]
    rfl
  · rintro _ g ⟨x,rfl,e⟩
    exact ⟨m x,rfl,by rw [map_mul,← co g,e]⟩

end Feed
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Broadcast
