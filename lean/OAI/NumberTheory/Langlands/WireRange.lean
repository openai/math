module

public import OAI.NumberTheory.Langlands.WireLens
public import OAI.NumberTheory.Langlands.Arrows.Scene.Indicators
public import OAI.NumberTheory.Langlands.Arrows.Scene.Windows
import OAI.NumberTheory.Langlands.EN.EmitterPull

/-!
# Local and generic wires

Explicit order isomorphisms `wireIcc` and `wireLamp`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open EN ALab

variable {K : LabelKit} {G : Geo K} [Control G] [Split G]

theorem IsLamp.act [EmErrorTheorem] {N : Nulls K} (hr : RatesOK G N) {A B}
    (e : ApproxGate N A B) {x : Em G A} (h : IsLamp x) : IsLamp (x.act hr e) where
  nonneg := by rw [Em.le_act, Em.act_zero]; exact h.nonneg
  le_one := by rw [Em.act_le, Em.act_shift, Em.act_zero]; exact h.le_one
  tight := by
    simpa only [Em.act_shift, Em.act_zero, Em.rk_zero, Em.rk_act] using
      (Em.gap_act hr e x (shift 0 (1/2))).trans h.tight

namespace Arrows.Scene

variable [EmSceneTheorem] {P : Plan K} {hr : RatesOK G P.N} {A : ALab K}

namespace Windows

variable (W : (emScene G P hr).Windows) (w : P.Wire A)

theorem range_readWire (a b : ℝ) :
    Set.range ((W.lens a b).readWire w) =
      Set.Icc (Em.c G A a) (Em.c G A (max a b)) := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(W.lens a b).c_le_readWire w u, (W.lens a b).readWire_le_c w u⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨u, hu⟩ : x.act hr w.approxGate.symm ∈ Set.range (W.lens a b).read := by
      rw [W.range_read, emScene.anchor, emScene.anchor, Set.mem_Icc,
        Em.le_act, Em.act_c, Em.act_le, Em.act_c]
      exact ⟨hx, hx'⟩
    exact ⟨u, by rw [Lens.readWire, hu, Em.act_act_inv]⟩

def wireIcc (a b : ℝ) :
    Sb (W.win w.row a b) ≃o Set.Icc (Em.c G A a) (Em.c G A (max a b)) where
  toEquiv := Equiv.ofBijective
    (fun u => ⟨(W.lens a b).readWire w u, W.range_readWire w a b ▸ Set.mem_range_self u⟩)
    ⟨fun _ _ h => (W.lens a b).readWire_injective w (congrArg Subtype.val h), fun x => by
      obtain ⟨u, hu⟩ := (W.range_readWire w a b).ge x.prop
      exact ⟨u, Subtype.ext hu⟩⟩
  map_rel_iff' := (W.lens a b).readWire_le_readWire w

variable {a b c d : ℝ}

@[simp] theorem wireIcc_val (u : Sb (W.win w.row a b)) :
    (W.wireIcc w a b u).val = (W.lens a b).readWire w u := rfl

@[simp] theorem readWire_wireIcc_symm
    (x : Set.Icc (Em.c G A a) (Em.c G A (max a b))) :
    (W.lens a b).readWire w ((W.wireIcc w a b).symm x) = x.val := by
  rw [← wireIcc_val, OrderIso.apply_symm_apply]

theorem readWire_ch_push (h : a ≤ c) (k : b ≤ d) (u : Sb (W.win w.row a b)) :
    (W.lens c d).readWire w (((W.win w.row).ch a b c d).push u) =
      (W.lens a b).readWire w u ⊔ Em.c G A c := by
  rw [Lens.readWire, W.read_push h k, Em.act_sup, emScene.anchor, Em.act_c]
  rfl

theorem readWire_ch_pull (h : a ≤ c) (k : b ≤ d) (u : Sb (W.win w.row c d)) :
    (W.lens a b).readWire w (((W.win w.row).ch a b c d).pull u) =
      (W.lens c d).readWire w u ⊓ Em.c G A (max a b) := by
  rw [Lens.readWire, W.read_pull h k, Em.act_inf, emScene.anchor, Em.act_c]
  rfl

theorem readWire_move (s : ℝ) (u : Sb (W.win w.row a b)) :
    (W.lens (a+s) (b+s)).readWire w ((W.clock w.row).move s u) =
      BT.shift ((W.lens a b).readWire w u) s := by
  rw [Lens.readWire, W.read_move, Em.act_shift]
  rfl

end Windows

namespace Indicators

variable (I : (emScene G P hr).Indicators) (w : P.Wire A)

theorem lamp_readWire (u : Sb (I.gen w.row)) : IsLamp (I.lens.readWire w u) :=
  (I.isLamp u).act hr w.approxGate

theorem rk_readWire (u : Sb (I.gen w.row)) :
    rk (I.lens.readWire w u) = (len I.D).sb u := by
  rw [Lens.rk_readWire, zero_mul, add_zero]

theorem len_wire : len I.D (I.gen w.row) = rate G A.lab := by
  rw [I.lens.len_wire w, sub_zero, one_mul]

theorem range_readWire_lamp :
    Set.range (I.lens.readWire w) = {x | IsLamp x} := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact I.lamp_readWire w u
  · intro hx
    obtain ⟨u, hu⟩ : x.act hr w.approxGate.symm ∈ Set.range I.lens.read := by
      rw [I.range_read_lamp]
      exact IsLamp.act hr w.approxGate.symm hx
    exact ⟨u, by rw [Lens.readWire, hu, Em.act_act_inv]⟩

theorem range_readWire :
    Set.range (I.lens.readWire w) =
      {x | 0 ≤ x ∧ x ≤ Em.c G A 1 ∧ dist x 0 ^ 2 = rk x} := by
  ext x
  have h : x ∈ Set.range (I.lens.readWire w) ↔
      x.act hr w.approxGate.symm ∈ Set.range I.lens.read := by
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, by rw [Lens.readWire, Em.act_inv_act]⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, by rw [Lens.readWire, hu, Em.act_act_inv]⟩
  erw [h, I.range_read, Set.mem_ofPred_eq, Set.mem_ofPred_eq, emScene.anchor,
    Em.dist_act_zero, Em.rk_act, Em.le_act, Em.act_zero, Em.act_le, Em.act_c]

theorem norm_readWire (u : Sb (I.gen w.row)) :
    dist (I.lens.readWire w u) 0 ^ 2 = rk (I.lens.readWire w u) :=
  ((I.range_readWire w).le (Set.mem_range_self u)).2.2

def wireLamp : Sb (I.gen w.row) ≃o Lamp (Em G A) where
  toEquiv := Equiv.ofBijective
    (fun u => ⟨I.lens.readWire w u, I.lamp_readWire w u⟩)
    ⟨fun _ _ h => I.lens.readWire_injective w (congrArg Lamp.val h), fun x => by
      obtain ⟨u, hu⟩ := (I.range_readWire_lamp w).ge x.isLamp
      exact ⟨u, Lamp.ext hu⟩⟩
  map_rel_iff' := I.lens.readWire_le_readWire w

@[simp] theorem wireLamp_val (u : Sb (I.gen w.row)) :
    (I.wireLamp w u).val = I.lens.readWire w u := rfl

@[simp] theorem readWire_wireLamp_symm (x : Lamp (Em G A)) :
    I.lens.readWire w ((I.wireLamp w).symm x) = x.val := by
  rw [← wireLamp_val, OrderIso.apply_symm_apply]

theorem rk_wireLamp [LampOK (Em G A)] (u : Sb (I.gen w.row)) :
    rk (I.wireLamp w u) = (len I.D).sb u := by
  rw [Lamp.rk_eq, Em.rk_zero, sub_zero, wireLamp_val, rk_readWire]

end Indicators
end Arrows.Scene
end OAI.NumberTheory.Langlands
