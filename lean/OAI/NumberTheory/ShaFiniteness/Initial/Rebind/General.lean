module
public import OAI.NumberTheory.ShaFiniteness.Initial.Rebind.Strict
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Impose

/-!
# Rebinding at possibly exceptional places
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle

open Stage Stage.Obj Tower Filter Function
set_option synthInstance.maxSize 4096

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]

variable {A B : W.Bundle} {f : A.obj ⟶ₒ B.obj}
variable {c : W.Coat B.face}

omit [W.Sound] in
theorem Rebind.spec (h : A.Rebind B f c) (v) :
    c.bundle.Spec B B.obj.id v (B.loc v).id :=
  ⟨h.sync v, fun _ hx => hx⟩

theorem Rebind.inv (h : A.Rebind B f c) (v) :
    B.Spec c.bundle B.obj.id v (B.loc v).id :=
  ⟨(h.sync v).inverse (fun _ => rfl) (fun _ => rfl) (fun _ => rfl), fun _ hx => hx⟩

omit [W.Sound] in
theorem Rebind.fee (h : A.Rebind B f c) {k} (hf : A.Fee B f k) :
    c.bundle.Fee B B.obj.id k :=
  h.test (fun v => ⟨_,h.spec v⟩) hf

theorem Rebind.mass (h : A.Rebind B f c) {k} (hf : A.Fee B f k) :
    c.bundle.mass ≤ B.mass + k := by
  have hi := (h.fee hf).map ⊤
  have b : Bijective B.obj.id := bijective_id
  rw [Obj.Hom.map_top,Obj.Hom.range_eq_top.mpr b.2,Obj.Hom.ker_eq_bot.mpr b.1,
      top_inf_eq,deg_bot,deg_top,deg_top,zero_add] at hi
  exact_mod_cast hi

/-- No strict lifting needed: images of base lattices collecting our given columns only
need to contain designated lattices which agree cofinitely. -/
theorem rebind (hf : Surjective f)
    (L : B.Bases) (n : ∀ᶠ v in cofinite, L v = B.base v)
    (hl : ∀ v, ∃ g, A.Spec B f v g ∧ ∀ y ∈ L v, ∃ x ∈ A.base v, g x = y)
    (hr : A.Rational B f) :
    ∃ c, Rebind A B f c := by
  choose g hs ho using hl
  have le (v) : L v ≤ B.base v := by
    intro y hy
    obtain ⟨_,hx,rfl⟩ := ho v y hy
    exact (hs v).sends hx
  let K : A.Bases := fun v => (A.base v).impose (g v) (L v)
  have le' (v) : K v ≤ A.base v := fun _ hx => (Lat.mem_impose.mp hx).1
  have n' : ∀ᶠ v in cofinite, K v = A.base v := by
    filter_upwards [n] with v he
    refine le_antisymm (le' v) fun _ hx => Lat.mem_impose.mpr ⟨hx, ?_⟩
    rw [he]; exact (hs v).sends hx
  obtain ⟨d,h⟩ := rebind_of_onto (A := A.modify K n') (B := B.modify L n) hf (fun v =>
    ⟨_, ⟨(hs v).sync, fun _ hx => (Lat.mem_impose.mp hx).2⟩, by
      intro y hy
      obtain ⟨_,hx,rfl⟩ := ho v y hy
      exact ⟨_, Lat.mem_impose.mpr ⟨hx,hy⟩, rfl⟩⟩) ((rational_modify_iff ..).mpr hr)
  let c : W.Coat B.face := (d.bundle.modify B.base (n.mono fun _ => Eq.symm)).coat
  refine ⟨c, h.sync, ?_, ?_⟩
  · refine (fee_modify_iff (B := c.bundle) K L n' n ?_).mp h.integral
    intro v
    exact .inr ⟨g v, ⟨(h.inv v).sync.comp
      (show (A.modify K n').Sync (B.modify L n) f v (g v) from (hs v).sync), (hs v).sends⟩,
      fun _ hx => (Lat.mem_impose.mp hx).2⟩
  · intro X g' k s e
    choose l sl using s
    have sm (v) : d.bundle.Spec X g' v (l v) :=
      ⟨(sl v).sync, fun _ hx => (sl v).sends (le v hx)⟩
    exact (fee_modify_iff (A := c.bundle) L X.base n (Eventually.of_forall fun _ => rfl)
      (fun v => .inr ⟨_,sl v,(sm v).sends⟩)).mp
      (h.test (fun v => ⟨_,sm v⟩) (e.comp_integral (A.integral_shrink K n' le')))

end OAI.NumberTheory.ShaFiniteness.WC.Bundle
