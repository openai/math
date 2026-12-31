module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.SignalBasic

/-!
# Canonical canvas for a signal

The canvas `glow` carries just residue (hot) and digit, with no cold letters.
It is strictly periodic, and does not refer to a particular catalyst.
This gives simple rules e.g. for refining grids.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Canvas Lab

variable {ι B : Type} [AddCommGroup B] {D : ALab finiteKit}
  {I : Type*} {H : Geo finiteKit}

section

variable (K : ML ι B) (J : Mark ι B D)

/-- Encoding residue and digit on K. -/
structure Display where
  R : Lab finiteKit
  res : G ι B → R
  dig : G ι B → D
  surj : Function.Surjective (fun x : K => res x)
  eq {x y} : x ∈ K → y ∈ K → (res x = res y ↔ Cong J.J x y)
  sub {x y} : x ∈ K → y ∈ K → ∀ h : x - y ∈ J.J, dig x - dig y = J.digit ⟨_, h⟩

open Classical in
def glow (T : ℝ) (x : State H D.lab) (f : I → G ι B) : Canvas H I :=
  if h : Nonempty (Display K J) then
    tile (h.some.res ∘ f) (anchor H h.some.R T) * tile (h.some.dig ∘ f) x
  else 1

lemma pre_glow (T : ℝ) (x : State H D.lab) (f : I → G ι B)
    {I' : Type*} (p : I' → I) :
    pre p (glow K J T x f) = glow K J T x (f ∘ p) := by
  unfold glow
  split
  · rw [map_mul]; rfl
  · rw [map_one]

end

variable {K L : ML ι B} {J : Mark ι B D} {a : Catalyst ι B}
  {T : ℝ} {x : State H D.lab} {f f' : I → G ι B}

lemma glow_periodic (hm : ∀ i, f i ∈ K) (hm' : ∀ i, f' i ∈ K)
    (he : ∀ i, Cong J.J0 (f i) (f' i)) :
    glow K J T x f = glow K J T x f' := by
  unfold glow
  split
  · rename_i h
    have hj (i) := (he i).mono J.J0_le
    have hr : h.some.res ∘ f = h.some.res ∘ f' :=
      funext fun i => (h.some.eq (hm i) (hm' i)).mpr (hj i)
    have hd : h.some.dig ∘ f = h.some.dig ∘ f' :=
      funext fun i => sub_eq_zero.mp
        ((h.some.sub (hm i) (hm' i) (hj i).mem).trans
          ((Mark.mk_mem_J0 (hj i).mem).mp (he i).mem))
    rw [hr, hd]
  · rfl

lemma glow_of {R : Lab finiteKit} (disp : Nonempty (Display K J)) (cap : Caps D x 0 T)
    (hm : ∀ i, f i ∈ K)
    (cover : ∀ x ∈ K, ∃ i, Cong J.J (f i) x)
    (r : I → R) (d : I → D)
    (surj : Function.Surjective r)
    (eq : ∀ i j, r i = r j ↔ Cong J.J (f i) (f j))
    (sub : ∀ i j (h : f i - f j ∈ J.J), d i - d j = J.digit ⟨_, h⟩) :
    glow K J T x f =
      tile r (anchor H R T) * tile d x := by
  rw [glow, dite_eq_left disp]
  refine cap.high.tile_fibers ?_ surj (fun i j => (disp.some.eq (hm i) (hm j)).trans
    (eq i j).symm) ?_
  · intro s
    obtain ⟨u, rfl⟩ := disp.some.surj s
    obtain ⟨i, hi⟩ := cover _ u.property
    exact ⟨i, (disp.some.eq (hm i) u.property).mpr hi⟩
  · intro i j he
    have h := ((disp.some.eq (hm i) (hm j)).mp he).mem
    exact (disp.some.sub (hm i) (hm j) h).trans (sub i j h).symm

lemma Display.glow_eq (dis : Display K J) (cap : Caps D x 0 T) (hm : ∀ i, f i ∈ K) :
    glow K J T x f = tile (dis.res ∘ f) (anchor H dis.R T) * tile (dis.dig ∘ f) x := by
  have hh := glow_of ⟨dis⟩ cap (fun i : K => i.property)
    (fun y hy => ⟨⟨y, hy⟩, rfl⟩) _ (fun i => dis.dig i) dis.surj
    (fun i j => dis.eq i.property j.property) (fun i j => dis.sub i.property j.property)
  replace hh := congrArg (pre (fun i => (⟨_, hm i⟩ : K))) hh
  rw [map_mul, pre_glow] at hh
  exact hh

namespace Catalyst

variable {R P : Lab finiteKit} {e : Gate a.C.lab (R.prod (D.lab.prod P))}

def IsChart.display (he : a.IsChart J e) (hc : a.Covers K J) : Display K J where
  R := R
  res x := (e (a.q x)).1
  dig x := (e (a.q x)).2.1
  surj :=
    Prod.fst_surjective.comp (e.surjective.comp (by
      intro y
      obtain ⟨x, hx, rfl⟩ := hc.surj y
      exact ⟨⟨x, hx⟩, rfl⟩))
  eq := he.residue_q hc
  sub hx hy h := he.digit_sub ⟨_, h⟩ (hc.sub hx hy).symm

lemma Covers.display (hc : a.Covers K J) (hv : J.Valid) : Nonempty (Display K J) := by
  obtain ⟨_, _, _, he⟩ := hc.exists_chart hv
  exact ⟨he.display hc⟩

lemma Covers.minimal (hc : a.Covers K J) :
    ∃ b : Catalyst ι B, b.Models J.J0 K := by
  obtain ⟨_, h⟩ := hc.exists_models
  have hle := J.J0_le.trans hc.le
  exact exists_models hle (h.sub_index (h.le_period hc) hle le_rfl)

lemma IsChart.tile_glow [Control H] (he : a.IsChart J e) (hc : a.Covers K J)
    (cap : Caps D x 0 T) (hm : ∀ i, f i ∈ K) :
    tile (a.q ∘ f) (a.signal J T x) = glow K J T x f *
      tile (fun i => (e (a.q (f i))).2.2) (0 : State H P) := by
  rw [he.tile_signal cap, (he.display hc).glow_eq cap hm, ← mul_assoc]; rfl

lemma Covers.fills_glow [Control H] (hc : a.Covers K J) (hv : J.Valid)
    (cap : Caps D x 0 T) (hm : ∀ i, f i ∈ K) :
    Fills (tile (a.q ∘ f) (a.signal J T x)) (glow K J T x f) := by
  obtain ⟨_, _, _, he⟩ := hc.exists_chart hv
  rw [he.tile_glow hc cap hm]
  exact (fills_refl _).plus_right (fills_zero ..)

lemma Models.glow [Control H] (h : a.Models J.J0 K) (hle : J.J ≤ K)
    (hv : J.Valid) (cap : Caps D x 0 T) (hm : ∀ i, f i ∈ K) :
    glow K J T x f = tile (a.q ∘ f) (a.signal J T x) := by
  have hp : Transversal J.J0 J.J0 (fun _ : finiteKit.unit => 0) :=
    ⟨le_rfl, fun _ => J.J0.zero_mem, fun _ => rfl,
      fun _ hx => ⟨(), (Cong.zero_iff.mpr hx).symm⟩⟩
  obtain ⟨R, r, hr⟩ := h.sub_trans J.J0_le hle le_rfl
  obtain ⟨_, he, _⟩ := h.chart hv hr hp
  rw [he.tile_glow (h.covers le_rfl hle) cap hm, tile_unit, mul_one]

end Catalyst

lemma glow_refine (hle : J.J ≤ K) (disK : Nonempty (Display K J))
    (disL : Nonempty (Display L J)) (cap : Caps D x 0 T)
    {R : Lab finiteKit} {r : R → G ι B}
    (hr : Transversal K L r) (s : I → R) (hm : ∀ i, f i ∈ K) :
    glow L J T x (fun i => f i + r (s i)) =
      tile s (anchor H R T) * glow K J T x f := by
  obtain ⟨d⟩ := disK
  let p (i : K × R) := i.1.val + r i.2
  let res (i : K × R) : R.prod d.R := (i.2, d.res i.1)
  have key {i j} (h : Cong J.J (p i) (p j)) : i.2 = j.2 :=
    hr.inj (by simpa [p] using (h.mono hle).sub
                    (Cong.of_mem (K.sub_mem i.1.property j.1.property)))
  have cover (y) (hy : y ∈ L) : ∃ i, Cong J.J (p i) y := by
    obtain ⟨a, ha⟩ := hr.cover y hy
    refine ⟨(⟨_, ha.symm.mem⟩, a), ?_⟩
    simp [p]
  have surj : Function.Surjective res := by
    rintro ⟨a, b⟩
    obtain ⟨k, rfl⟩ := d.surj b
    exact ⟨(k, a), rfl⟩

  have eq (i j) : res i = res j ↔ Cong J.J (p i) (p j) := by
    unfold res
    rw [Prod.mk.injEq, d.eq i.1.property j.1.property]
    by_cases h : i.2 = j.2
    · rw [and_iff_right h]
      simp [p, h, Cong]
    · exact iff_of_false (h ∘ And.left) (h ∘ key)
  have sub (i j) (h : p i - p j ∈ J.J) :
      d.dig i.1 - d.dig j.1 = J.digit ⟨_, h⟩ := by
    have e : p i - p j = i.1.val - j.1.val := by
      unfold p
      rw [key (.of_mem h), add_sub_add_right_eq_sub]
    rw [d.sub i.1.property j.1.property (e ▸ h)]
    exact congrArg _ (Subtype.ext e.symm)
  have hp := glow_of disL cap
    (fun _ => L.add_mem (hr.le (Subtype.property _)) (hr.mem _))
    cover res (fun i => d.dig i.1) surj eq sub
  replace hp := congrArg (pre (fun i => ((⟨_, hm i⟩, s i) : K × R))) hp
  rw [pre_glow, map_mul, pre_tile, tile_anchor_pair, mul_assoc] at hp
  rw [d.glow_eq cap hm]
  exact hp

variable {κ C : Type} [AddCommGroup C]
  (g : V ι ≃ₗ[ℝ] V κ) (b : B ≃+ C)

def Display.moveAlong (d : Display K J) : Display (K.push g b) (J.push g b) where
  R := d.R
  res y := d.res ((move g b).symm y)
  dig y := d.dig ((move g b).symm y)
  surj := by
    intro y
    obtain ⟨u, rfl⟩ := d.surj y
    exact ⟨⟨_, (ML.move_mem_push ..).mpr u.property⟩,
      congrArg d.res ((move g b).symm_apply_apply _)⟩
  eq hx hy := by
    rw [move_symm, d.eq ((ML.mem_push ..).mp hx) ((ML.mem_push ..).mp hy),
      Cong.iff, Cong.iff, Mark.push_J, ML.mem_push, map_sub]
  sub hx hy h := by
    have hh := (ML.mem_push ..).mp h
    rw [map_sub] at hh
    rw [move_symm, d.sub ((ML.mem_push ..).mp hx) ((ML.mem_push ..).mp hy) hh, ← J.push_digit g b]
    apply congrArg (J.push g b).digit
    apply Subtype.ext
    change move g b ((move g b).symm _ - (move g b).symm _) = _
    rw [map_sub, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

lemma glow_move (disK : Nonempty (Display K J)) (cap : Caps D x 0 T) (hm : ∀ i, f i ∈ K) :
    glow (K.push g b) (J.push g b) T x (fun i => move g b (f i)) = glow K J T x f := by
  obtain ⟨d⟩ := disK
  rw [d.glow_eq cap hm,
    (d.moveAlong g b).glow_eq cap (fun i => (ML.move_mem_push ..).mpr (hm i))]
  simp [Display.moveAlong, Function.comp_def]

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
