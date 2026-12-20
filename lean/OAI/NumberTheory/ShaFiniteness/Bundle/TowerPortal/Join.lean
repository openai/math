module

public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Defs

/-! Lattice API for TLink. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}

namespace TowerFam.Lats
variable {X : TowerFam M} {L K A : X.Lats}

theorem Near.lower (h : L.Near s K) :
    ∀ᶠ b in atTop, ∀ᶠ i in s.filter, (K i).down b ≤ L i :=
  let ⟨b, hb⟩ := h.2
  (eventually_ge_atTop b).mono fun _ hc => hb.mono fun i he => ((K i).down_anti hc).trans he

theorem Near.upper (h : L.Near s K) :
    ∀ᶠ a in atBot, ∀ᶠ i in s.filter, L i ≤ (K i).down a :=
  let ⟨a, ha⟩ := h.1
  (eventually_le_atBot a).mono fun _ hc => ha.mono fun i he => he.trans ((K i).down_anti hc)

@[refl] theorem Near.refl (L : X.Lats) : L.Near s L :=
  ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

theorem Near.symm (h : L.Near s K) : K.Near s L := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  exact ⟨⟨-b, hb.mono fun i e => by simpa [Lat.down_down] using Lat.down_mono (-b) e⟩,
    ⟨-a, ha.mono fun i e => by simpa [Lat.down_down] using Lat.down_mono (-a) e⟩⟩

theorem Near.trans (h : L.Near s K) (k : K.Near s A) : L.Near s A := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  obtain ⟨⟨c, hc⟩, d, hd⟩ := k
  refine ⟨⟨c+a, ?_⟩, ⟨d+b, ?_⟩⟩
  · filter_upwards [ha, hc] with i u v
    rw [← Lat.down_down]
    exact u.trans (Lat.down_mono a v)
  · filter_upwards [hb, hd] with i u v
    rw [← Lat.down_down]
    exact (Lat.down_mono b v).trans u

theorem down_near (L : X.Lats) (t : ℝ) : (L.down t).Near s L :=
  ⟨⟨t, Eventually.of_forall fun _ => le_rfl⟩, ⟨t, Eventually.of_forall fun _ => le_rfl⟩⟩

end TowerFam.Lats

namespace StagePortal.Swing.TLink

variable {X Y Z : TowerFam M} {x y z : Tower N}
variable {l : S.TLink X x} {m : S.TLink Y y} {n : S.TLink Z z}
variable {L K : X.Lats} {L' K' : x.Lat} {A B : Y.Lats} {A' B' : y.Lat}
variable {f g : X.Arrow Y} {f' g' : x ⟶ₜ y}

theorem bound_root (l : S.TLink X x) : l.Bound l.root := .refl _

theorem Bound.join (h : l.Bound L) : l.Join L (l.lat L) := by
  rw [lat, dite_eq_left h]
  exact ((l.domain L).mpr h).choose_spec

theorem Join.bound (h : l.Join L L') : l.Bound L := (l.domain L).mp ⟨_, h⟩

theorem join_root (l : S.TLink X x) : l.Join l.root (l.lat l.root) := l.bound_root.join

theorem Join.down (h : l.Join L L') (t : ℝ) :
    l.Join (fun i => (L i).down t) (L'.down t) := l.slide h t

theorem Bound.down (h : l.Bound L) (t : ℝ) : l.Bound (fun i => (L i).down t) :=
  (h.join.down t).bound

theorem Bound.root_near (h : l.Bound L) : L.Near s l.root := h

theorem Bound.near (h : l.Bound L) (k : l.Bound K) : L.Near s K :=
  h.root_near.trans k.root_near.symm

theorem Join.near (h : l.Join L L') (k : l.Join K K') : L.Near s K :=
  h.bound.near k.bound

theorem Bound.of_near (h : l.Bound L) (k : K.Near s L) : l.Bound K := k.trans h

theorem Bound.between {R : X.Lats} (h : l.Bound L) (k : l.Bound K)
    (u : ∀ᶠ i in s.filter, L i ≤ R i) (v : ∀ᶠ i in s.filter, R i ≤ K i) : l.Bound R :=
  let ⟨a, ha⟩ := k.1
  let ⟨b, hb⟩ := h.2
  ⟨⟨a, (v.and ha).mono fun _ e => e.1.trans e.2⟩,
    ⟨b, (hb.and u).mono fun _ e => e.1.trans e.2⟩⟩

theorem Bound.congr (h : l.Bound L) (e : ∀ᶠ i in s.filter, L i = K i) : l.Bound K :=
  h.between h (e.mono fun _ he => he.le) (e.mono fun _ he => he.ge)

theorem Join.le (h : l.Join L L') (k : l.Join K K')
    (u : ∀ᶠ i in s.filter, L i ≤ K i) : L' ≤ K' := l.mono h k u

theorem Join.eq (h : l.Join L L') (k : l.Join K K')
    (e : ∀ᶠ i in s.filter, L i = K i) : L' = K' :=
  (h.le k (e.mono fun _ he => he.le)).antisymm (k.le h (e.mono fun _ he => he.ge))

theorem Join.unique (h : l.Join L L') (k : l.Join L K') : L' = K' :=
  h.eq k (Eventually.of_forall fun _ => rfl)

theorem Join.congr (h : l.Join L L') (e : ∀ᶠ i in s.filter, L i = K i) : l.Join K L' :=
  let k := (h.bound.congr e).join
  h.eq k e ▸ k

theorem Join.lat (h : l.Join L L') : l.lat L = L' := h.bound.join.unique h

theorem join_iff : l.Join L L' ↔ l.Bound L ∧ l.lat L = L' :=
  ⟨fun h => ⟨h.bound, h.lat⟩, by rintro ⟨h, rfl⟩; exact h.join⟩

theorem Bound.inf (h : l.Bound L) (k : l.Bound K) :
    l.Bound (fun i => L i ⊓ K i) := by
  obtain ⟨u, hu⟩ := ((h.near k).lower.and (eventually_ge_atTop (0:ℝ))).exists
  exact (k.down u).between k (hu.1.mono fun i hi => le_inf hi ((K i).down_le hu.2))
    (Eventually.of_forall fun _ => inf_le_right)

theorem Bound.sup (h : l.Bound L) (k : l.Bound K) :
    l.Bound (fun i => L i ⊔ K i) := by
  obtain ⟨u, hu⟩ := ((h.near k).upper.and (eventually_le_atBot (0:ℝ))).exists
  exact k.between (k.down u) (Eventually.of_forall fun _ => le_sup_right)
    (hu.1.mono fun i hi => sup_le hi (by simpa using (K i).down_anti hu.2))

end StagePortal.Swing.TLink
end OAI.NumberTheory.ShaFiniteness
