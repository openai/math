module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Prod

/-! Lattices and subobjects. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}

/-- Roll-closed lattice. -/
structure Lat (T : Tower M) where
  sg : AddSubgroup T
  adm : T.Adm (· ∈ sg)
  lower : ∃ a, T.suf a ≤ sg
  upper : ∃ a, sg ≤ T.suf a
  rolls {s} : 0 ≤ s → ∀ ⦃x⦄, x ∈ sg → T.roll s x ∈ sg

/-- Admissible, closed, roll-stable full subobject. Not necessarily bounded. -/
structure Sub (T : Tower M) where
  sg : AddSubgroup T
  adm : T.Adm (· ∈ sg)
  closed (x) : (∀ a, ∃ y ∈ sg, x-y ∈ T.suf a) → x ∈ sg
  rolls (s) : ∀ ⦃x⦄, x ∈ sg → T.roll s x ∈ sg


namespace Lat

theorem sg_injective : Function.Injective (sg : T.Lat → _) := by
  rintro ⟨_,_,_ ,_,_⟩ ⟨_,_,_ ,_,_⟩ rfl; rfl

-- Explicit membership rather than a subtype definition.
instance : Membership T T.Lat := ⟨fun U x => x ∈ U.sg⟩

@[ext] theorem ext {U V : T.Lat} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V :=
  sg_injective (SetLike.ext h)

@[simp] theorem mem_sg {U : T.Lat} {x : T} : x ∈ U.sg ↔ x ∈ U := Iff.rfl


@[simp] theorem zero_mem (U : T.Lat) : (0:T) ∈ U := U.sg.zero_mem
theorem add_mem (U : T.Lat) {x y : T} (hx : x ∈ U) (hy : y ∈ U) : x + y ∈ U :=
  U.sg.add_mem hx hy
theorem neg_mem (U : T.Lat) {x : T} (hx : x ∈ U) : -x ∈ U := U.sg.neg_mem hx
theorem sub_mem (U : T.Lat) {x y : T} (hx : x ∈ U) (hy : y ∈ U) : x - y ∈ U :=
  U.sg.sub_mem hx hy

instance : PartialOrder T.Lat where
  __ := PartialOrder.lift sg sg_injective
  le U V := ∀ ⦃x : T⦄, x ∈ U → x ∈ V

theorem le_def {U V : T.Lat} : U ≤ V ↔ ∀ ⦃x : T⦄, x ∈ U → x ∈ V := Iff.rfl
@[simp] theorem sg_le_sg {U V : T.Lat} : U.sg ≤ V.sg ↔ U ≤ V := Iff.rfl

theorem mem_of_le {U V : T.Lat} (h : U ≤ V) {x : T} (hx : x ∈ U) : x ∈ V := h hx
end Lat

namespace Sub

theorem sg_injective : Function.Injective (sg : T.Sub → _) := by
  rintro ⟨_, _ ,_,_⟩ ⟨_, _ ,_,_⟩ rfl; rfl

-- Explicit membership rather than a subtype definition.
instance : Membership T T.Sub := ⟨fun U x => x ∈ U.sg⟩

@[ext] theorem ext {U V : T.Sub} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V :=
  sg_injective (SetLike.ext h)

@[simp] theorem mem_sg {U : T.Sub} {x : T} : x ∈ U.sg ↔ x ∈ U := Iff.rfl


@[simp] theorem zero_mem (U : T.Sub) : (0:T) ∈ U := U.sg.zero_mem
theorem add_mem (U : T.Sub) {x y : T} (hx : x ∈ U) (hy : y ∈ U) : x + y ∈ U :=
  U.sg.add_mem hx hy
theorem neg_mem (U : T.Sub) {x : T} (hx : x ∈ U) : -x ∈ U := U.sg.neg_mem hx
theorem sub_mem (U : T.Sub) {x y : T} (hx : x ∈ U) (hy : y ∈ U) : x - y ∈ U :=
  U.sg.sub_mem hx hy

instance : PartialOrder T.Sub where
  __ := PartialOrder.lift sg sg_injective
  le U V := ∀ ⦃x : T⦄, x ∈ U → x ∈ V

theorem le_def {U V : T.Sub} : U ≤ V ↔ ∀ ⦃x : T⦄, x ∈ U → x ∈ V := Iff.rfl
@[simp] theorem sg_le_sg {U V : T.Sub} : U.sg ≤ V.sg ↔ U ≤ V := Iff.rfl

theorem mem_of_le {U V : T.Sub} (h : U ≤ V) {x : T} (hx : x ∈ U) : x ∈ V := h hx
end Sub

namespace Sub
instance : BoundedOrder T.Sub where
  top := ⟨⊤, Adm.top, fun _ _ => trivial, fun _ _ _ => trivial⟩
  le_top _ _ _ := trivial
  bot := ⟨⊥, Adm.bot, fun x h => T.sep x fun a => by
    obtain ⟨_,rfl,hx⟩ := h a; simpa using hx,
    fun s => by intro x e; rw [show x = 0 from e, map_zero]; exact rfl⟩
  bot_le U := bot_le (a := U.sg)

@[simp] theorem mem_bot {x : T} : x ∈ (⊥ : T.Sub) ↔ x = 0 := .rfl
@[simp] theorem mem_top (x : T) : x ∈ (⊤ : T.Sub) := trivial

@[simp] theorem roll_mem (U : T.Sub) (s) (x) :
    T.roll s x ∈ U ↔ x ∈ U :=
  ⟨fun h => by simpa [roll_roll] using U.rolls (-s) h, fun h => U.rolls s h⟩

def prod (U : T.Sub) (V : S.Sub) : (T ×ₜ S).Sub where
  sg := U.sg.prod V.sg
  adm := U.adm.prod V.adm
  rolls s := fun _ h => ⟨U.rolls s h.1, V.rolls s h.2⟩
  closed _ h := ⟨U.closed _ fun a =>
    let ⟨x,hx,k⟩ := h a; ⟨x.1,hx.1,k.1⟩,
    V.closed _ fun a => let ⟨x,hx,k⟩ := h a; ⟨x.2,hx.2,k.2⟩⟩

@[simp] theorem mem_prod {U : T.Sub} {V : S.Sub} {p : T ×ₜ S} :
    p ∈ U.prod V ↔ p.1 ∈ U ∧ p.2 ∈ V := .rfl

end Sub

def tail (T : Tower M) (d : ℝ) : T.Lat where
  sg := T.suf d
  adm := Adm.suf d
  lower := ⟨_,le_rfl⟩
  upper := ⟨_,le_rfl⟩
  rolls h _ hx := T.anti (le_add_of_nonneg_right h) (T.roll_mem _ hx)

@[simp] theorem mem_tail {d} {x : T} : x ∈ T.tail d ↔ x ∈ T.suf d := .rfl

namespace Lat

instance : Zero T.Lat := ⟨T.tail 0⟩

theorem lower_ev (L : T.Lat) : ∀ᶠ a in atTop, T.suf a ≤ L.sg :=
  let ⟨a,h⟩ := L.lower
  (eventually_ge_atTop a).mono fun _ he => (T.anti he).trans h

theorem upper_ev (L : T.Lat) : ∀ᶠ a in atBot, L.sg ≤ T.suf a :=
  let ⟨a,h⟩ := L.upper
  (eventually_le_atBot a).mono fun _ he => h.trans (T.anti he)

def prod (U : T.Lat) (V : S.Lat) : (T ×ₜ S).Lat where
  sg := U.sg.prod V.sg
  adm := U.adm.prod V.adm
  rolls h _ k := ⟨U.rolls h k.1, V.rolls h k.2⟩
  lower :=
    let ⟨a,h,k⟩ := (U.lower_ev.and V.lower_ev).exists
    ⟨a, fun _ p => ⟨h p.1,k p.2⟩⟩
  upper :=
    let ⟨a,h,k⟩ := (U.upper_ev.and V.upper_ev).exists
    ⟨a, fun _ p => ⟨h p.1,k p.2⟩⟩


@[simp] theorem mem_prod {U : T.Lat} {V : S.Lat} {p : T ×ₜ S} :
    p ∈ U.prod V ↔ p.1 ∈ U ∧ p.2 ∈ V := .rfl

theorem adm_sup (L K : T.Lat) : T.Adm (· ∈ L.sg ⊔ K.sg) := by
  obtain ⟨a,h⟩ := (L.prod K).upper
  refine ((L.prod K).adm.image a (fun _ hp => h hp)
    (T.fst T + T.snd T).safe).congr fun x => ?_
  rw [AddSubgroup.mem_sup]
  exact ⟨fun ⟨_,hp,e⟩ => ⟨_,hp.1,_,hp.2,e⟩,
    fun ⟨y,h,_,k,e⟩ => ⟨(y,_),⟨h,k⟩,e⟩⟩

instance : Lattice T.Lat where
  inf L K := {
    sg := L.sg ⊓ K.sg
    adm := L.adm.inter K.adm K.lower.choose_spec
    rolls := fun h _ k => ⟨L.rolls h k.1, K.rolls h k.2⟩
    lower := let ⟨a,h,k⟩ := (L.lower_ev.and K.lower_ev).exists; ⟨a,le_inf h k⟩
    upper := let ⟨a,h⟩ := L.upper; ⟨a,inf_le_left.trans h⟩
  }
  sup L K := {
    sg := L.sg ⊔ K.sg
    adm := L.adm_sup K
    rolls := by
      intro s h x k
      obtain ⟨_,hy,_,hz,rfl⟩ := AddSubgroup.mem_sup.mp k
      rw [map_add]
      exact AddSubgroup.mem_sup.mpr ⟨_, L.rolls h hy, _, K.rolls h hz, rfl⟩
    lower := let ⟨a,h⟩ := L.lower; ⟨a,h.trans le_sup_left⟩
    upper := let ⟨a,h,k⟩ := (L.upper_ev.and K.upper_ev).exists; ⟨a,sup_le h k⟩
  }
  inf_le_left U V := inf_le_left (a := U.sg) (b := V.sg)
  inf_le_right U V := inf_le_right (a := U.sg) (b := V.sg)
  le_inf _ _ _ h k := show _ ≤ (_ : AddSubgroup T) ⊓ _ from le_inf h k
  le_sup_left U V := le_sup_left (a := U.sg) (b := V.sg)
  le_sup_right U V := le_sup_right (a := U.sg) (b := V.sg)
  sup_le _ _ _ h k := show (_ : AddSubgroup T) ⊔ _ ≤ _ from sup_le h k
@[simp] theorem mem_inf {U V : T.Lat} {x : T} :
    x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl
theorem mem_sup {U V : T.Lat} {x : T} :
    x ∈ U ⊔ V ↔ ∃ y ∈ U, ∃ z ∈ V, y + z = x := AddSubgroup.mem_sup

def down (L : T.Lat) (s : ℝ) : T.Lat where
  sg := L.sg.map (T.roll s).toAddMonoidHom
  adm := L.adm.roll s
  rolls := by
    intro t h _ hx
    obtain ⟨x,k,rfl⟩ := AddSubgroup.mem_map.mp hx
    refine AddSubgroup.mem_map.mpr ⟨_, L.rolls h k, ?_⟩
    change T.roll s _ = T.roll t (T.roll s x)
    rw [roll_roll, roll_roll, add_comm]
  lower := by
    obtain ⟨a,h⟩ := L.lower
    refine ⟨a+s,?_⟩
    intro x hx
    obtain ⟨x,rfl⟩ := (T.roll s).surjective x
    exact AddSubgroup.mem_map.mpr ⟨x,h ((T.roll_mem_iff s).mp hx),rfl⟩
  upper := by
    obtain ⟨a,h⟩ := L.upper
    refine ⟨a+s,?_⟩
    intro x hx
    obtain ⟨_,hy,rfl⟩ := AddSubgroup.mem_map.mp hx
    exact T.roll_mem s (h hy)

theorem mem_down {L : T.Lat} {s} {x : T} :
    x ∈ L.down s ↔ ∃ y ∈ L, T.roll s y = x := .rfl

@[simp] theorem roll_mem_down {L : T.Lat} {s} {x : T} :
    T.roll s x ∈ L.down s ↔ x ∈ L := by simp [mem_down]

instance : Shift T.Lat where
  shift L s := L.down (-s)
  rate := T.rank

end Lat

/-- A map respects lattices. -/
def Hom.Sends (f : T ⟶ₜ S) (L : T.Lat) (K : S.Lat) : Prop :=
  ∀ ⦃x⦄, x ∈ L → f x ∈ K


theorem Hom.Sends.down {f : T ⟶ₜ S} {L K} (h : f.Sends L K) (s) :
    f.Sends (L.down s) (K.down s) := by
  intro x hx
  obtain ⟨_,hy,rfl⟩ := Lat.mem_down.mp hx
  rw [map_roll,Lat.roll_mem_down]
  exact h hy

def Hom.Carries (f : T ⟶ₜ S) (U : T.Sub) (V : S.Sub) : Prop :=
  ∀ ⦃x⦄, x ∈ U → f x ∈ V

end OAI.NumberTheory.ShaFiniteness.Tower
