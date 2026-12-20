/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Modify.Portal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {A B D : κC.Wire} {X Y Z : C.Obj}

namespace Yard

/-- Object on a prescribed wire -/
structure Gate {κC : HX.Sig G} (C : HX G κC) (A : κC.Wire) where
  num : C.Zone A
  den : C.Zone A
  le : den ≤ num

namespace Gate

abbrev obj (s : Gate C A) : C.Obj := ⟨A,s.num,s.den,s.le⟩
abbrev ofObj (X : C.Obj) : Gate C X.wire := ⟨X.num,X.den,X.le⟩

instance : Law (Gate C A) (lawSpace C.Obj) := Law.pull obj
instance : AllLegal (Gate C A) := ⟨fun s => legal_all s.obj⟩

@[legal] theorem legal_obj : Legal (@obj G _ C) := by
  legal_intro I A hA s hs
  exact hs

@[legal] theorem legal_ofObj : Legal (@ofObj G _ C) := by
  legal_intro I A hA
  exact hA

end Gate

/-- Presentation from an external wire. -/
structure Stage (A : κC.Wire) (X : C.Obj) where
  gate : Gate C A
  proj : gate.obj ⟶ₕ X

namespace Stage

variable (s : Stage A X)

abbrev space {κC : HX.Sig G} (C : HX G κC) := (lawSpace C.Obj).prod C.zoneSpace
instance : Law (Stage A X) (space C) :=
  Law.pull (β := Σ g : Gate C A, g.obj ⟶ₕ X) (fun s => ⟨s.gate,s.proj⟩)
instance : AllLegal (Stage A X) :=
  ⟨fun s I => ⟨legal_all s.gate I,legal_all s.proj I⟩⟩

@[legal] theorem legal_mk : Legal (@mk G _ C) := by
  legal_intro I A hA X hX g hg p hp
  exact ⟨hg,hp⟩
@[legal] theorem legal_gate : Legal (@gate G _ C) := by
  legal_intro I A hA X hX t ht
  exact ht.1
@[legal] theorem legal_proj : Legal (@proj G _ C) := by
  legal_intro I A hA X hX t ht
  exact ht.2

abbrev src : C.Obj := s.gate.obj
abbrev Good : Prop := s.proj.Surjective
abbrev ofProj (X : C.Obj) {Y : C.Obj} (f : X ⟶ₕ Y) : Stage X.wire Y :=
  ⟨.ofObj X,f⟩

def pull (U : X.Sub) : C.Zone A := (s.proj.preimage U).zone
def send (R : C.Zone A) : X.Sub := s.proj.image (s.src.hull R)

@[legal] theorem legal_src : Legal (@src G _ C) := by unfold src; legal
@[legal] theorem legal_ofProj : Legal (@ofProj G _ C) := by unfold ofProj; legal
@[legal] theorem legal_pull : Legal (@pull G _ C) := by unfold pull; legal
@[legal] theorem legal_send : Legal (@send G _ C) := by unfold send; legal

theorem pull_top : s.pull ⊤ = s.src.num := by simp [pull]
theorem pull_bot : s.pull ⊥ = s.proj.ker.zone := rfl

theorem pull_mono : Monotone s.pull := fun _ _ h => Sub.zone_le.mpr (s.proj.preimage_mono h)

theorem pull_send {R : C.Zone A} (hl : s.pull ⊥ ≤ R) (hu : R ≤ s.pull ⊤) :
    s.pull (s.send R) = R := by
  rw [s.pull_top] at hu
  rw [s.pull_bot] at hl
  rw [pull,send,Hom.preimage_image,Sub.zone_sup]
  change _ ⊔ (R ⊓ s.src.num ⊔ s.src.den) = _
  rw [inf_of_le_left hu, sup_of_le_left (s.proj.ker.lo.trans hl),sup_of_le_right hl]

variable {s}
namespace Good

theorem le (h : s.Good) {U V} (hu : s.pull U ≤ s.pull V) : U ≤ V := by
  rw [← h.image_preimage U, ← h.image_preimage V]
  exact s.proj.image_mono (Sub.zone_le.mp hu)

theorem inj (h : s.Good) : Function.Injective s.pull :=
  fun _ _ e => le_antisymm (h.le e.le) (h.le e.ge)

theorem dim (h : s.Good) (U : X.Sub) :
    (s.pull U).dim - (s.pull ⊥).dim = U.dim := by
  have e : (s.pull U).leak (s.pull ⊥) = U.leak ⊥ := by
    unfold pull; rw [Sub.leak_zone, h.leak_preimage]
  rwa [Zone.leak,inf_of_le_right (s.pull_mono bot_le),Sub.leak_bot] at e

end Good

/-- Compatible external lift. -/
structure Maps (s : Stage A X) (t : Stage B Y) (F : κC.Arr A B) (f : X ⟶ₕ Y) : Prop where
  desc : Descends s.src t.src F
  square : t.proj.comp desc.hom = f.comp s.proj

variable {t : Stage B Y} {v : Stage D Z} {F : κC.Arr A B} {f : X ⟶ₕ Y}

theorem maps_id (s : Stage A X) : s.Maps s (Knobs.id A) (Hom.id X) :=
  ⟨.id _,by rw [← Hom.id]; ext; simp⟩

theorem maps_zero (s : Stage A X) (t : Stage B Y) : s.Maps t 0 0 :=
  ⟨.zero .., by change t.proj.comp 0 = _; ext; simp⟩

namespace Maps

theorem eval (h : s.Maps t F f) {o} (x : s.src.El o) :
    t.proj (h.desc.hom x) = f (s.proj x) := by simpa using Hom.congr h.square x

theorem add (h : s.Maps t F f) {P g} (k : s.Maps t P g) :
    s.Maps t (F+P) (f+g) := by
  refine ⟨h.desc.add k.desc, ?_⟩
  ext x
  simp [← h.eval x, ← k.eval x, ← Hom.apply_add]
  congr 1
  induction x using El.ind
  rw [Descends.hom_view,Descends.hom_view,Descends.hom_view,add_view,view_eq,act_add_map]
  simp

theorem neg (h : s.Maps t F f) : s.Maps t (-F) (-f) := by
  refine ⟨h.desc.neg, ?_⟩
  ext x
  rw [Hom.comp_apply, Hom.comp_apply, Hom.neg_apply, ← h.eval x, ← Hom.apply_neg]
  congr 1
  induction x using El.ind
  rw [Descends.hom_view,Descends.hom_view,neg_view,view_eq]
  simp

theorem comp {P g} (k : t.Maps v P g) (h : s.Maps t F f) :
    s.Maps v (P.comp F) (g.comp f) := by
  refine ⟨k.desc.comp h.desc, ?_⟩
  ext x
  rw [Hom.comp_apply, Descends.hom_apply, k.desc.comp_act h.desc,
    ← Descends.hom_apply, ← Descends.hom_apply, k.eval,h.eval]
  simp

theorem stop (h : s.Maps t F f) (U : X.Sub) (V : Y.Sub) :
    s.pull (f.stop U V) = (s.pull U).whereIn F (t.pull V) := by
  have e : s.proj.preimage (f.stop U V) =
      s.proj.preimage U ⊓ h.desc.hom.preimage (t.proj.preimage V) := by
    ext; simp [h.eval]
  unfold pull
  rw [e,Sub.zone_inf, h.desc.zone_preimage]
  ext x
  simp only [Zone.mem_inf,Zone.mem_whereIn]
  exact ⟨fun ⟨u,_,v⟩ => ⟨u,v⟩, fun ⟨u,v⟩ => ⟨u,(s.proj.preimage U).hi u,v⟩⟩

theorem leak (h : s.Maps t F f) (hs : s.Good) (U : X.Sub) (V : Y.Sub) :
    (f.image U).leak V = ((s.pull U).image F).leak (t.pull V) := by
  rw [f.leak_image]
  change U.dim - (f.stop U V).dim = _
  rw [← hs.dim, ← hs.dim (f.stop U V), h.stop, Zone.dim_whereIn]
  ring

theorem carries (h : s.Maps t F f) (hs : s.Good) (U : X.Sub) (V : Y.Sub) :
    (s.pull U).image F ≤ t.pull V ↔ f.image U ≤ V := by
  rw [← Zone.leak_eq_zero, ← Sub.leak_eq_zero, h.leak hs]

theorem pass (h : s.Maps t F f) (hs : s.Good) (ht : t.Good) (U : X.Sub) (V : Y.Sub) :
    t.pull (f.pass U V) = (s.pull U).image F ⊔ t.pull V := by
  symm
  apply Zone.eq_of_le_of_dim_ge
  · exact sup_le ((h.carries hs ..).mpr le_sup_left) (t.pull_mono le_sup_right)
  · have e := h.leak hs U V
    rw [Sub.leak_eq, Zone.leak_eq] at e
    change (f.pass U V).dim - _ = _ at e
    cash [ht.dim V, ht.dim (f.pass U V)]

end Maps
end Stage
end Yard
end OAI.NumberTheory.RankCircuits.Square
