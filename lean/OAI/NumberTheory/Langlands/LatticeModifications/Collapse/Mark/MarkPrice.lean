module

public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Action
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
public import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# The action of a family of marks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory Limits DG


namespace Mark

variable {C : DGCat.{0}} [Stable C] {X Y : C.Obj}

theorem exact (m : Mark C) : Exact m.h := m.T.exact

private theorem arrow_S (m : Mark C) (X) :
    ∃ i : m.obj (C.S.obj X) ≅ C.S.obj (m.obj X),
      m.arrow (C.S.obj X) ≫ i.hom = C.S.map (m.arrow X) := by
  let u : m.obj (C.S.obj X) ≅ C.S.obj (m.obj X) := asIso (m.T.shiftMap 1 X)
  let v : C.S.obj (m.obj X) ≅ C.S.obj (m.obj X) := asIso (C.eta.shiftMap 1 (m.obj X))
  refine ⟨u ≪≫ v.symm, ?_⟩
  change _ ≫ u.hom ≫ v.inv = _
  rw [← Category.assoc, Iso.comp_inv_eq]
  refine (DGCat.Obj.shift_trans m.s 1 X).trans ?_
  have e := C.eta.shift_nat 1 (m.arrow X)
  rw [C.eta_h_map, C.eta_h_map] at e
  exact e.symm

omit [Stable C] in
theorem zero_iso (m : Mark C) (i : X ≅ Y) :
    m.arrow X = 0 ↔ m.arrow Y = 0 := by
  rw [← cancel_mono (m.h.map i.hom), zero_comp, ← m.naturality]
  rw [← cancel_epi i.hom]
  rw [comp_zero]

theorem zero_susp (m : Mark C) (s : C.triCat.susp X Y) :
    m.arrow X = 0 ↔ m.arrow Y = 0 := by
  obtain ⟨i⟩ := s.iso (C.susp_S X)
  obtain ⟨j,e⟩ := m.arrow_S X
  rw [m.zero_iso i, ← cancel_mono j.hom, e, zero_comp]
  exact (C.shiftF 1).h.map_eq_zero_iff.symm

/-- The section acts square-zero on its cone. -/
theorem Self.square {m : Mark C} (self : m.Self) {g : m.obj X ⟶ Y}
    (t : C.triCat.tri (m.arrow X) g) :
    m.arrow Y ≫ m.arrow (m.obj Y) = 0 := by
  obtain ⟨h,t'⟩ := DGCat.Tri.full t
  have r : C.triCat.tri g h := t'.rotate.tri
  have z : h ≫ C.S.map (m.arrow X) = 0 := by
    have u : C.triCat.tri h (-C.S.map (m.arrow X)) := t'.rotate.rotate.tri
    simpa using u.comp
  have z' : h ≫ m.arrow _ = 0 := by
    obtain ⟨i,e⟩ := m.arrow_S X
    rw [← cancel_mono i.hom, Category.assoc, e, z, zero_comp]
  have z'' : g ≫ m.arrow Y = 0 := by
    rw [m.naturality, self, ← m.h.map_comp, t.comp, Functor.map_zero]
  obtain ⟨j,e⟩ := r.desc z''
  rw [← e, Category.assoc, m.naturality, ← Category.assoc, z', zero_comp]

variable {E : Type}

@[instance_reducible] def raw (M : E → Mark C) : RawAction C.triCat E where
  T d := (M d).h
  s d := (M d).relax
  exact d := (M d).exact

variable [AddCommMonoid E] {M : E → Mark C}

@[instance_reducible] def Law.action (h : Law M) : Action C.triCat E where
  toRawAction := raw M
  iso_zero := h.zero
  add := h.add
  comm d e X := by
    obtain ⟨i,p⟩ := h.comm d e X
    refine ⟨i.symm, ?_⟩
    change (M d).arrow ((M e).obj X) ≫ i.inv = _
    rw [← p, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  susp d := (M d).zero_susp
  cone d _ Y _ t := by
    obtain ⟨i,e⟩ := h.add d d Y
    change (M (d+d)).arrow Y = 0
    rw [← cancel_mono i.hom, e, (h.self d).square t, zero_comp]

end Mark
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse

end

/-!
# Marks and horizontal translation of fares
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory DG Lab


namespace Mark

variable {C : DGCat.{0}} [Stable C] {ι : Type} {L : Lab ι} {P : L.Chart C.triCat}

def Translates (m : Mark C) (P : L.Chart C.triCat) (x : ι → ℝ) : Prop :=
  ∀ z ∈ L.ctube, P.Quotes P m.obj (z - rc x) z 1

variable {m : Mark C} {x : ι → ℝ} {d : ℕ} {z : ι → ℂ}

theorem Translates.display (f : m.Translates P x) (b : P.Bench d) (hz : z ∈ L.tube) :
    (P.price (z-rc x)).Display (P.price z) m.h :=
  (f z (L.tube_subset_ctube hz)).display b b
    (by simpa [mem_tube] using hz) hz m.exact

theorem Translates.of_display (b : P.Bench d)
    (f : ∀ z ∈ L.tube, (P.price (z-rc x)).Display (P.price z) m.h) :
    m.Translates P x := by
  have hx : Set.MapsTo (· - rc x) L.tube L.tube :=
    fun z hz => by simpa [mem_tube] using hz
  exact fun _ hz => Chart.Quotes.extend b b
    (continuous_id.sub continuous_const) continuous_id
    (hx.mono_right L.tube_subset_ctube) L.tube_subset_ctube
    (fun w hw => .of_display b b (hx hw) hw (f w hw)) hz

theorem Translates.pull {κ : Type} {M : Lab κ} {D : DGCat.{0}} [Stable D]
    {Q : M.Chart D.triCat} {F : C.Obj ⥤ D.Obj} {n : Mark D} {p : Route ι κ} {r : ℝ}
    (g : n.Translates Q (p.vec x)) (hp : p.Safe L M)
    (f : ∀ z ∈ L.ctube, P.Quotes Q F.obj z (p z) r)
    (e : m.Backs n F) : m.Translates P x := by
  intro z hz
  apply (f z hz).cancel
  have h : z - rc x ∈ L.ctube := by simpa [mem_ctube] using hz
  have a := g _ (hp.maps_closed hz)
  rw [show p z - rc (p.vec x) = p (z - rc x) by
    rw [sub_eq_add_neg z, p.move, map_neg, p.real, sub_eq_add_neg]] at a
  rw [mul_comm]
  exact ((f _ h).trans a).iso fun X => ⟨(e X).choose.symm⟩

theorem Translates.strict [Price.InitialAPI] (f : m.Translates P x)
    (b : P.Bench d) (hz : z ∈ L.tube) {s : ℝ} (s0 : 0 < s) (h : L.Fits x (s • im z)) :
    (P.price z).Strict (P.price z) m.h (4*d*s) := by
  have d := (b.ride_real hz s0 h.neg).2.disp
  rw [map_neg, ← sub_eq_add_neg] at d
  have t := f.display b hz
  exact ⟨fun _ _ u => t.high (d.high u), fun _ _ u => t.low (d.low u)⟩

end Mark
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse

end
