module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Design

/-!
# Shading: the scalar wind lemma

If a linked input through t is cheap, a linked output through D is
cheap as well, at a slightly larger aperture, near one of the chosen
targets in a robust sense. This applies to any joint potential with
the test property; one pole radius suffices, which can be arbitrarily
small.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

namespace Anchor
open Filter
variable {a : S.QuakeShape}

open Tags.String FieldSetup Scope

variable {n : Bower l a} {m : Mode n}

variable {b : Banner l a} {v : n.nest.Spinner} {j j' C A t : ℝ}

open Quake Wall MGL

structure Shade (b : Banner l a) (m : Mode n) (v : n.nest.Spinner)
    (j j' t C A : ℝ) where
  sketch : Sketch m
  D : ℝ
  deep : t ≤ D
  E : ℕ → ℕ
  le (k) : k ≤ E k
  cast {z} (hz : m.OK sketch.H z) (k : ℕ)
      {u : v.rig.Moon (tone v z)} {R}
      (hu : u.Good (E k) R C (D*A))
      {d} (hd : d ∈ Rig.levels S k) (x y)
      (hx : (v.e z x).Bounded k)
      (close : Seal b.w t x y)
      (cheap : u d 1 (v.e z x) (v.e z y) < j*t) :
    ∃ c ∈ sketch.list, ∃ e ∈ Rig.levels S (E k),
      ∀ y₀, Synch sketch.H (c z) y₀ →
        ∃ x' y', (v.e z x').Bounded (E k : ℕ) ∧
          (v.e z y').Bounded (E k : ℕ) ∧
          Seal b.w D y₀ x' ∧ Seal b.w D y₀ y' ∧
          ∃ i, u e i (v.e z x') (v.e z y') < j'*D

private structure Dial (b : Banner l a) (v : n.nest.Spinner) where
  low : ℝ
  pos : 0 < low
  L : ℝ
  high : 0 < L
  speeds (z : S.Timbre p) :
    ∃ w, Profile.Fast p (v.rig.arr.boxSpeed p w) ∧
      (∀ i, low ≤ v.rig.arr.boxSpeed p w i) ∧
      ∀ D x y, Seal w D (v.e z x) (v.e z y) ↔ Seal b.w D x y
  through {D} (hD : 0 < D) {z} {x y} :
    Synch (L*D) (v.e z x) (v.e z y) → Seal b.w D x y

private lemma dial (hb : b.Native) (v : n.nest.Spinner) : Nonempty (Dial b v) := by
  obtain ⟨q,hq,h⟩ := positive_floor hb.pos
  obtain ⟨K,hK⟩ := (Set.finite_range ((a.arr false).boxSpeed p b.w)).bddAbove
  let H := max K 1
  have pos : 0 < H := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨min 1 (q/lens v), lt_min zero_lt_one (div_pos hq (lens_pos _)),
    lens v * H, mul_pos (lens_pos _) pos, ?_, ?_⟩
  · intro z
    obtain ⟨w,f,low,eq⟩ := (v.spin z).speed hb
    refine ⟨w, v.rig.arr.boxSpeed_fast p.property.pos f,
      speed_lower (w := w) (v.rig.cue (tone v z)) v.rig.side (min_le_left ..) (lt_min zero_lt_one (div_pos hq (lens_pos _))) ?_,
      ?_⟩
    · intro i
      refine min_le_of_right_le ((div_le_iff₀' (lens_pos v)).mpr ?_)
      exact (h i).trans (low i)
    · exact eq
  · intro D hD z x y close
    rw [mul_assoc] at close
    have h := (v.spin z).symm.synch (mul_pos pos hD) close
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    exact h.box.mono Tags.depth_antitone fun i =>
      mul_le_mul_of_nonneg_right ((hK (Set.mem_range_self i)).trans (le_max_left ..)) hD.le

lemma shade (inner : Rig.COn p) (box : Scene.BoxChordAPI)
    [SatAPI] [EscapeAPI l] (hs : S.Strong p)
    (hb : b.Native) (pv : m.Preferred v)
    (lt : j < j') (ht : 0 < t) (hC : 0 ≤ C) (ha : 0 ≤ A) :
    Nonempty (Shade b m v j j' t C A) := by
  obtain ⟨c,bounds⟩ := SatAPI.bounds (v.rig.shape.one v.rig.side v.rig.neutral)
  obtain ⟨E,le,esc⟩ := EscapeAPI.escape hs v.rig
  obtain ⟨r⟩ := dial hb v
  obtain ⟨d⟩ := exists_design pv esc
    (add_nonneg hC (mul_nonneg (div_nonneg bounds.pos.le r.pos.le) ha))
    (div_pos (sub_pos.mpr lt) r.high)
  let D := max t (d.t/r.L)
  have hD : 0 < D := ht.trans_le (le_max_left ..)
  refine ⟨d.sketch,D,le_max_left ..,E,le,?_⟩
  intro z hz k u R g d₀ hd x y hx close cheap
  obtain ⟨w,fast,lower,eq⟩ := r.speeds z
  obtain ⟨c,hc,bx,e,rel,pay⟩ := d.low hz k _
    (g.tested fast inner box bounds r.pos lower hD ha le_rfl)
    d₀ hd _ hx
  refine ⟨c,hc,e,rel,?_⟩
  intro y₀ near
  have n₀ := (v.spin z).synch d.pos (near.mono d.accurate)
  obtain ⟨x',nc,bid⟩ := pay (r.L*D) ((div_le_iff₀' r.high).mp (le_max_right ..)) _ n₀
  have hd' := (Rig.levels S).subset (le k) hd
  have hx' := hx.weaken (Int.ofNat_le.mpr (le k))
  have bid0 : u.low w D d₀ (v.e z x) < j * D := by
    apply lt_of_mul_lt_mul_left _ ht.le
    refine (g.radial fast hd' hx' box ht (le_max_left ..)).trans_lt ?_
    rw [show t*(j*D) = D*(j*t) by ring]
    exact mul_lt_mul_of_pos_left ((g.low_le fast hd' hx' ht
      ((eq ..).mpr close) 1).trans_lt cheap) hD
  obtain ⟨y',seal',cheap'⟩ := Rig.Moon.exists_lt_low (bid.trans_lt
    (show _ < j' * D from (add_lt_add_left bid0 _).trans_eq (by
      rw [← mul_assoc ((j'-j)/r.L), div_mul_cancel₀ _ r.high.ne']
      ring)))
  have bound : x'.Bounded (E k) :=
    ((nc.bounded_iff (mul_pos r.high hD)).mp ((n₀.bounded_iff d.pos).mp bx)).weaken
      (Int.natCast_nonneg _)
  obtain ⟨x',rfl⟩ := (v.e z).surjective x'
  obtain ⟨y',rfl⟩ := (v.e z).surjective y'
  have s := r.through hD nc
  exact ⟨x',y',bound,Rig.Moon.Good.bounded fast bound hD seal',s,
    Tags.String.Contact.trans s ((eq ..).mp seal'),cheap'⟩

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
