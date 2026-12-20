module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Profile
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Sub

/-!
# Subobjects from bar cuts

The analogue of `Tower.Profile` for actual suffix bars.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj
namespace Tower
variable {H : Stage} {M : H.Motion} {T : Tower M}

private theorem via {R : T.Lat} (hr : ∀ a, R.down a = T.tail a) (a b : ℝ) :
    ∃ e : (R.down a).window (R.down b) ≅ₒ T.bar a b,
    ∀ x, ∃ h, e ((R.down a).cls (R.down b) x) = T.see a b ⟨x.val, h⟩ := by
  rw [hr, hr]
  exact ⟨T.tailIso a b, fun x ↦ ⟨x.property, tailIso_cls ..⟩⟩

theorem rigid_of_pieces
    (C : ∀ a b, (T.bar a b).Cut)
    (right : ∀ a {b d} (h : d ≤ b), (T.trim le_rfl h).map (C a b) = C a d)
    (left : ∀ {a c} (h : c ≤ a) b, (T.trim h le_rfl).comap (C c b) = C a b) :
    ∃ U : T.Rigid, ∀ a b, U.adm.trace a b = C a b := by
  let R := T.tail 0
  have hr (a) : R.down a = T.tail a := by simp [R, Lat.tail_down]
  choose e he using via hr
  let D a b := (e a b).hom.comap (C a b)
  have comm {a b c d} (ha : c ≤ a) (hb : d ≤ b) (z) :
      e c d (Lat.trim (R.down_anti ha) (R.down_anti hb) z) =
        T.trim ha hb (e a b z) := by
    obtain ⟨x, rfl⟩ := (R.down a).cls_surj (R.down b) z
    rw [Lat.trim_cls, (he ..).choose_spec, (he a b x).choose_spec, trim_see]
  let P : Profile R := {
    C := D
    right a {b d} h := by
      ext z
      rw [Obj.Hom.mem_map]
      change _ ↔ e a d z ∈ C a d
      rw [← right a h, Obj.Hom.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨_, hw, (comm le_rfl h w).symm⟩
      · rintro ⟨w, hw, eq⟩
        obtain ⟨x, rfl⟩ := (e a b).surjective w
        exact ⟨x, hw, (e a d).injective ((comm le_rfl h x).trans eq)⟩
    left {a c} h b := by
      ext z
      change e c b (Lat.trim (R.down_anti h) le_rfl z) ∈ C c b ↔ e a b z ∈ C a b
      rw [comm h le_rfl, ← left h]
      rfl
  }
  refine ⟨P.realize, fun a b ↦ ?_⟩
  ext z
  obtain ⟨w, rfl⟩ := (e a b).surjective z
  rw [Adm.mem_trace]
  change _ ↔ w ∈ P.C a b
  rw [← Profile.realize_cut, Rigid.mem_cut]
  constructor
  · rintro ⟨x, hx, eq⟩
    refine ⟨⟨x, ?_⟩, hx, (e a b).injective ((he ..).choose_spec.trans eq)⟩
    rw [hr]
    exact x.property
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (he a b x).choose_spec.symm⟩

theorem sub_of_pieces
    (C : ∀ a b, (T.bar a b).Cut)
    (right : ∀ a {b d} (h : d ≤ b), (T.trim le_rfl h).map (C a b) = C a d)
    (left : ∀ {a c} (h : c ≤ a) b, (T.trim h le_rfl).comap (C c b) = C a b)
    (slide : ∀ s a b, ∀ x ∈ C a b, T.slide s a b x ∈ C (a+s) (b+s)) :
    ∃ U : T.Sub, ∀ a b, U.piece a b = C a b := by
  obtain ⟨V, hv⟩ := rigid_of_pieces C right left
  refine ⟨⟨V.sg, V.adm, V.closed, ?_⟩, hv⟩
  intro s x hx
  obtain ⟨a, ha⟩ := T.cover x
  refine V.closed _ (fun d ↦ ?_)
  obtain ⟨b, rfl⟩ : ∃ b, b+s = d := ⟨_, sub_add_cancel d s⟩
  have h : T.see a b ⟨x, ha⟩ ∈ C a b := by rw [← hv]; exact ⟨_, hx, rfl⟩
  have h' := slide s a b _ h
  rw [slide_see, ← hv, Adm.mem_trace] at h'
  obtain ⟨y, hy, e⟩ := h'
  exact ⟨_, hy, (T.see_eq_see ..).mp e.symm⟩

namespace Sub

theorem see_mem_piece {a b} (U : T.Sub) (x : T.suf a) (h : x.val ∈ U) :
    T.see a b x ∈ U.piece a b :=
  mem_piece.mpr ⟨x, h, rfl⟩

theorem mem_of_piece {a} (U : T.Sub) (x : T.suf a)
    (h : ∀ b, T.see a b x ∈ U.piece a b) : x.val ∈ U := by
  apply U.closed
  intro b
  obtain ⟨y, hy, e⟩ := mem_piece.mp (h b)
  exact ⟨_, hy, (T.see_eq_see ..).mp e.symm⟩

theorem piece_mono {U V : T.Sub} (h : U ≤ V) (a b) :
    U.piece a b ≤ V.piece a b := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_piece.mp hz
  exact V.see_mem_piece x (h hx)

theorem le_of_piece {U V : T.Sub} (h : ∀ a b, U.piece a b ≤ V.piece a b) :
    U ≤ V := by
  intro x hx
  obtain ⟨a, ha⟩ := T.cover x
  exact V.mem_of_piece ⟨_, ha⟩ (fun b ↦ h a b (U.see_mem_piece _ hx))

end OAI.NumberTheory.ShaFiniteness.Tower.Sub
