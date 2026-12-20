module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage
public import OAI.NumberTheory.RankCircuits.HX.Finite
public import OAI.NumberTheory.RankCircuits.NSA.ShadowPart

/-!
# Cold realization for realification

Actual elements in the real category are pins (observation at
standard-part precision). All cuts lift.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage Stage.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G}

def here : Obs G := ⟨⊥,bot_le,1,one_pos⟩

namespace Cold

structure Base (C : HX G κ) (D : Stage) where
  mark (X : C.Obj) : X.dim ≼ 1 → D.Mark (X.El here)

@[implicit_reducible]
def Base.obj {C : HX G κ} {D : Stage} (P : Base C D) (X : C.Obj) (h : X.dim ≼ 1) : D.Obj :=
  ⟨_,P.mark X h⟩

end Cold

structure Cold (C : HX G κ) (D : Stage) extends Cold.Base C D where
  hom {X Y} (h k) (f : X ⟶ₕ Y) : IsHom (toBase.obj X h) (toBase.obj Y k) (fun u => f u)
  lifts {X} (h) (w : (toBase.obj X h).Cut) :
    ∃ U : X.Sub, ∀ z : X.El here, z ∈ w ↔ z ∈ₕ U
  cuts {X} (h) (U : X.Sub) :
    ∃ w : (toBase.obj X h).Cut, HasSt U.dim (len w) ∧ ∀ z : X.El here, z ∈ w ↔ z ∈ₕ U


namespace Cold

variable {C : HX G κ} {D : Stage} (P : Cold C D)
    {X Y Z : C.Obj} {x y z : D.Obj}

structure Link (X : C.Obj) (x : D.Obj) where
  finite : X.dim ≼ 1
  iso : P.obj X finite ≅ₒ x

def root (X) (h) : P.Link X (P.obj X h) := ⟨h, .refl _⟩

namespace Link

variable {P} (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z)

def pin : X.El here ≃+ x := l.iso.toEquiv

theorem pin_root (h) (u : X.El here) : (P.root X h).pin u = u := rfl

def cut (U : X.Sub) : x.Cut :=
  l.iso.hom.map (P.cuts l.finite U).choose

theorem st_len (U : X.Sub) : HasSt U.dim (len (l.cut U)) := by
  rw [cut, Stage.Obj.Hom.len_map_of_injective l.iso.injective]
  exact (P.cuts l.finite U).choose_spec.1

@[simp] theorem mem_cut (u) (U) :
    l.pin u ∈ l.cut U ↔ u ∈ₕ U := by
  rw [cut,Stage.Obj.Hom.mem_map,← (P.cuts l.finite U).choose_spec.2]
  exact ⟨by
    rintro ⟨v,hv,e⟩
    obtain rfl := l.pin.injective e
    exact hv, fun h => ⟨u,h,rfl⟩⟩


theorem cut_surj : Function.Surjective l.cut := by
  intro w
  obtain ⟨U,h⟩ := P.lifts l.finite (l.iso.hom.comap w)
  refine ⟨U,Cut.ext <| l.pin.surjective.forall.mpr fun u => ?_⟩
  rw [mem_cut,← h]
  rfl

theorem cut_le {U V} : l.cut U ≤ l.cut V ↔ U ⊆[here] V := by
  rw [Cut.le_def,l.pin.surjective.forall]
  simp only [mem_cut]
  rfl

theorem cut_mono : Monotone l.cut := fun _ _ h => l.cut_le.mpr (fun _ t => h t)

@[simp] theorem cut_bot : l.cut ⊥ = ⊥ :=
  le_bot_iff.mp <| by
    obtain ⟨U,h⟩ := l.cut_surj ⊥
    rw [← h]; exact l.cut_mono bot_le

@[simp] theorem cut_top : l.cut ⊤ = ⊤ :=
  top_le_iff.mp <| by
    obtain ⟨U,h⟩ := l.cut_surj ⊤
    rw [← h]; exact l.cut_mono le_top

include l in
theorem st_vol : HasSt X.dim x.vol := by
  simpa using l.st_len ⊤

theorem cut_inf (U V) : l.cut (U ⊓ V) = l.cut U ⊓ l.cut V := by
  apply Cut.ext
  rw [l.pin.surjective.forall]
  simp

theorem st_gap (U V : X.Sub) : HasSt (U.leak V) (gap (l.cut U) (l.cut V)) := by
  rw [gap, ← l.cut_inf]
  exact (l.st_len U).sub (l.st_len _)


theorem cut_sup (U V) : l.cut (U ⊔ V) = l.cut U ⊔ l.cut V := by
  apply le_antisymm _ (sup_le (l.cut_mono le_sup_left) (l.cut_mono le_sup_right))
  intro u
  obtain ⟨u,rfl⟩ := l.pin.surjective u
  rw [mem_cut,HX.Obj.Sub.mem_sup,Cut.mem_sup]
  rintro ⟨u,hu,v,hv,rfl⟩
  exact ⟨_,(l.mem_cut ..).mpr hu,_,(l.mem_cut ..).mpr hv, (map_add _ _ _).symm⟩

def map (f : X ⟶ₕ Y) : x ⟶ₒ y :=
  m.iso.hom.comp (Stage.Obj.Hom.comp ⟨_,P.hom _ _ f⟩ l.iso.symm.hom)

@[simp] theorem map_pin (f : X ⟶ₕ Y) (u) :
    l.map m f (l.pin u) = m.pin (f u) :=
  show m.pin (f (l.pin.symm (l.pin u))) = _ from by rw [AddEquiv.symm_apply_apply]

@[simp] theorem map_id : l.map l (HX.Hom.id X) = x.id := by
  apply Stage.Obj.Hom.ext
  rw [l.pin.surjective.forall]
  simp

@[simp] theorem map_zero : l.map m 0 = 0 := by
  apply Stage.Obj.Hom.ext
  rw [l.pin.surjective.forall]
  simp

theorem map_add (f g) : l.map m (f + g) = l.map m f + l.map m g := by
  apply Stage.Obj.Hom.ext
  rw [l.pin.surjective.forall]
  simp

theorem map_comp (g : Y ⟶ₕ Z) (f) :
    l.map n (g.comp f) = (m.map n g).comp (l.map m f) := by
  apply Stage.Obj.Hom.ext
  rw [l.pin.surjective.forall]
  simp


theorem cut_image (f : X ⟶ₕ Y) (U) :
    m.cut (f.image U) = (l.map m f).map (l.cut U) := by
  apply Cut.ext
  rw [m.pin.surjective.forall]
  intro v
  rw [Stage.Obj.Hom.mem_map,l.pin.surjective.exists]
  simp [hx_mem]

theorem cut_preimage (f : X ⟶ₕ Y) (V) :
    l.cut (f.preimage V) = (l.map m f).comap (m.cut V) := by
  apply Cut.ext
  rw [l.pin.surjective.forall]
  simp

theorem cut_range (f : X ⟶ₕ Y) :
    m.cut f.range = (l.map m f).range := by
  simpa using l.cut_image m f ⊤

theorem cut_ker (f : X ⟶ₕ Y) :
    l.cut f.ker = (l.map m f).ker := by
  simpa using l.cut_preimage m f ⊥

theorem injective {f : X ⟶ₕ Y} (h : f.Injective) :
    Function.Injective (l.map m f) := by
  rw [← Stage.Obj.Hom.ker_eq_bot, ← cut_ker, h.ker, cut_bot]

theorem surjective {f : X ⟶ₕ Y} (h : f.Surjective) :
    Function.Surjective (l.map m f) := by
  rw [← Stage.Obj.Hom.range_eq_top, ← cut_range, h.range, cut_top]

def relink {z : D.Obj} (e : x ≅ₒ z) : P.Link X z := ⟨l.finite,l.iso.trans e⟩


theorem finite_prod (hx : X.dim ≼ 1) (hy : Y.dim ≼ 1) : (X ×ₕ Y).dim ≼ 1 := by
  rw [HX.Obj.dim_prod]
  trop

def prod : P.Link (X ×ₕ Y) (x ×ₒ y) := by
  let o := P.root _ (finite_prod l.finite m.finite)
  refine o.relink ⟨(o.map l (HX.Hom.fst ..)).prod (o.map m (HX.Hom.snd ..)), ?_, ?_⟩
  · rw [Function.Injective,o.pin.surjective.forall]
    intro u
    rw [o.pin.surjective.forall]
    simp
    intro v e; ext
    · exact l.pin.injective (congrArg Prod.fst e)
    · exact m.pin.injective (congrArg Prod.snd e)
  · rintro ⟨u,v⟩
    obtain ⟨u,rfl⟩ := l.pin.surjective u
    obtain ⟨v,rfl⟩ := m.pin.surjective v
    exact ⟨o.pin (u.pair v), by simp⟩

theorem pin_prod (p) :
    (l.prod m).pin p = (l.pin p.fst, m.pin p.snd) := by
  let o := P.root _ (finite_prod l.finite m.finite)
  change (o.map l (HX.Hom.fst ..) (o.pin p), o.map m (HX.Hom.snd ..) (o.pin p)) = _
  simp

theorem cut_prod (U : X.Sub) (V : Y.Sub) :
    (l.prod m).cut (U.prod V) = (l.cut U).prod (m.cut V) := by
  apply Cut.ext
  rw [(l.prod m).pin.surjective.forall]
  intro p
  rw [mem_cut, Cut.mem_prod, pin_prod]
  simp


theorem cut_graph (f : X ⟶ₕ Y) :
    (l.prod m).cut f.graph = (l.map m f).graph := by
  apply Cut.ext
  rw [(l.prod m).pin.surjective.forall]
  intro p
  rw [mem_cut, Stage.Obj.Hom.mem_graph, pin_prod]
  simp

@[simp] theorem map_fst : (l.prod m).map l (HX.Hom.fst X Y) = x.fst y := by
  apply Stage.Obj.Hom.ext
  rw [(l.prod m).pin.surjective.forall]
  intro p
  rw [map_pin,pin_prod]
  simp

@[simp] theorem map_snd : (l.prod m).map m (HX.Hom.snd X Y) = x.snd y := by
  apply Stage.Obj.Hom.ext
  rw [(l.prod m).pin.surjective.forall]
  intro p
  rw [map_pin,pin_prod]
  simp

@[simp] theorem map_inl : l.map (l.prod m) (HX.Hom.inl X Y) = x.inl y := by
  apply Stage.Obj.Hom.ext
  rw [l.pin.surjective.forall]
  simp [pin_prod]

@[simp] theorem map_inr : m.map (l.prod m) (HX.Hom.inr X Y) = x.inr y := by
  apply Stage.Obj.Hom.ext
  rw [m.pin.surjective.forall]
  simp [pin_prod]

end OAI.NumberTheory.ShaFiniteness.RC.Cold.Link
