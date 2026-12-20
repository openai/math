module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Join
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.More

/-! Bounded map families. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}
namespace StagePortal.Swing.TLink

variable {X Y Z : TowerFam M} {x y z : Tower N}
variable {l : S.TLink X x} {m : S.TLink Y y} {n : S.TLink Z z}
variable {L K : X.Lats} {L' K' : x.Lat} {A B : Y.Lats} {A' B' : y.Lat}
variable {f g : X.Arrow Y} {f' g' : x ⟶ₜ y}

/-- Boundedness is independent of the lattices used to measure lag. -/
theorem bounded_of_sends (h : l.Bound L) (k : m.Bound A)
    (p : ∀ᶠ i in s.filter, (f i).Sends (L i) (A i)) :
    l.Bounded m f := by
  obtain ⟨b, hb⟩ := h.root_near.symm.1
  obtain ⟨a, ha⟩ := k.1
  refine ⟨a+b, ?_⟩
  filter_upwards [p, hb, ha] with i si bi ai
  rw [← Lat.down_down]
  exact (si.down b).mono bi (Lat.down_mono b ai)

theorem Bounded.sends (p : l.Bounded m f) (h : l.Bound L) (k : m.Bound A) :
    ∀ᶠ a in atBot, ∀ᶠ i in s.filter, (f i).Sends (L i) ((A i).down a) := by
  obtain ⟨t, ht⟩ := p
  obtain ⟨b, hb⟩ := h.1
  have v := ((m.bound_root.down (t+b)).near k).upper
  filter_upwards [v] with a ha
  filter_upwards [hb, ht, ha] with i bi ti ai
  exact (ti.down b).mono bi (by rwa [Lat.down_down])

theorem bounded_id (l : S.TLink X x) : l.Bounded l (fun i => (X i).id) := ⟨0, by simp⟩

theorem bounded_zero (l : S.TLink X x) (m : S.TLink Y y) :
    l.Bounded m (fun _ => 0) := ⟨0, by simp⟩

theorem Bounded.congr (p : l.Bounded m f) (e : ∀ᶠ i in s.filter, f i = g i) :
    l.Bounded m g := by
  obtain ⟨t, h⟩ := p
  refine ⟨t, ?_⟩
  filter_upwards [h, e] with i hi ei using ei ▸ hi

theorem Bounded.neg (p : l.Bounded m f) : l.Bounded m (fun i => - f i) :=
  let ⟨t, h⟩ := p
  ⟨t, h.mono fun _ hi => hi.neg⟩

theorem Bounded.add (p : l.Bounded m f) (q : l.Bounded m g) :
    l.Bounded m (fun i => f i + g i) := by
  obtain ⟨t, h, k⟩ := ((p.sends l.bound_root m.bound_root).and (q.sends l.bound_root m.bound_root)).exists
  exact ⟨t, (h.and k).mono fun _ hi => hi.1.add hi.2⟩

theorem Bounded.sub (p : l.Bounded m f) (q : l.Bounded m g) :
    l.Bounded m (fun i => f i - g i) := by simpa only [sub_eq_add_neg] using p.add q.neg

theorem Bounded.comp {g : Y.Arrow Z} (q : m.Bounded n g) (p : l.Bounded m f) :
    l.Bounded n (fun i => (g i).comp (f i)) := by
  obtain ⟨t, h⟩ := p
  obtain ⟨u, k⟩ := (q.sends (m.bound_root.down t) n.bound_root).exists
  exact ⟨u, (h.and k).mono fun _ hi => hi.2.comp hi.1⟩

end StagePortal.Swing.TLink
end OAI.NumberTheory.ShaFiniteness
