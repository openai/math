module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.MoveTo

/-! # Agreement in framed coordinates -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Gauge Profile

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {D : Tags P A R} {I : ℝ → Ideal R} {p s : ℝ}

namespace Profile.VertexData

/-- Agreement of vertex matrices. -/
structure Box (J : ℝ → Ideal A) (d : P.BoxIdx → ℝ) (v w : P.VertexData A) : Prop where
  before (i : P.Panel) : Congr (J (d (P.outIdx i))) (v.before i) (w.before i)
  last : Congr (J (d (.inl (Fin.last _)))) v.last w.last

variable {J : ℝ → Ideal A} {d : P.BoxIdx → ℝ} {v w : P.VertexData A}

lemma box_shift {z : P.SliceIdx → A} (hz : InBox J d z) :
    Box J d v (v.shift z) where
  before i := by
    have e : (fun j => Ideal.Quotient.mk (J (d (P.outIdx i))) (z ⟨i, j⟩)) = 0 :=
      funext fun j => Ideal.Quotient.eq_zero_iff_mem.mpr (hz ⟨i, j⟩)
    rw [Congr, before_shift, map_mul, Step.map_upper, e, Step.upper_zero, mul_one]
  last := .refl ..

omit [Algebra A R] in
lemma Box.map (g : A →+* R) (le : ∀ s, J s ≤ (I s).comap g) (c : Box J d v w) :
    Box I d (map g v) (map g w) where
  before i := (c.before i).map g (le _)
  last := c.last.map g (le _)

variable {x y : P.VertexData R} (c : Box I d x y) (z : P.Panel → Rˣ)

include c

lemma Box.move (i : P.Panel) :
    Congr (I (d (P.outIdx i))) (x.move z i) (y.move z i) :=
  (c.before i).mul (.refl ..)

lemma Box.travel (anti : Antitone I) (hd : Native p d) (j : P.Vertex) :
    Congr (I (d (.inl j))) (x.travel z j) (y.travel z j) := by
  induction j using Fin.induction with
  | zero => exact .refl ..
  | succ i ih =>
    rw [travel_succ, travel_succ]
    exact (ih.mono (anti (hd.leg i))).mul (c.move z (.inl i))

lemma Box.trip (anti : Antitone I) (hd : Native p d) :
    Congr (I (d (.inl (Fin.last _)))) (x.trip z) (y.trip z) :=
  (c.travel z anti hd _).mul c.last

end Profile.VertexData

namespace Tags.Framed

local notation "ι" => algebraMap A R

/-- Agreement in vertex matrices with agreement of the closing solution. -/
structure Box (I : ℝ → Ideal R) (d : P.BoxIdx → ℝ) (x y : D.Framed) : Prop where
  data : VertexData.Box (fun s => (I s).comap ι) d x.data y.data
  close : Congr (I (d (.inl (Fin.last _)))) x.close y.close

variable {d : P.BoxIdx → ℝ} (h : D.DepthOK I p) (hd : Native p d)
  {x y : D.Framed}

lemma Box.near (hd : Native p d) (c : Box I d x y) : Near I x y :=
  ⟨_, hd.pos _, c.close⟩

lemma Box.auxFrame (c : Box I d x y) (i : P.Aux) :
    Congr (I (d (.inr i))) (x.auxFrame i) (y.auxFrame i) :=
  (c.data.map (I := I) ι (fun _ => le_rfl)).move D.z (.inr i)

include h hd

lemma Box.latFrame (c : Box I d x y) (j : P.Vertex) :
    Congr (I (d (.inl j))) (x.latFrame j) (y.latFrame j) :=
  ((h.F_congr (hd.pos _) c.close).mono
    (h.anti ((hd.le_zero j).trans hd.cut))).mul
      ((c.data.map ι (fun _ => le_rfl)).travel D.z h.anti hd j)

lemma Box.string (c : Box I d x y) :
    String.Box I d x.string y.string where
  lat j := Coset.close_mk_of_congr (c.latFrame h hd j)
  aux i := Coset.close_mk_of_congr (c.auxFrame i)

lemma moveTo_box {v : P.VertexData A}
    (c : VertexData.Box (fun s => (I s).comap ι) d x.data v) :
    (x.moveTo I v).data = v ∧ Box I d x (x.moveTo I v) := by
  have ct : Congr (I (d (.inl (Fin.last _)))) (D.trip x.data) (D.trip v) :=
    (c.map ι (fun _ => le_rfl)).trip D.z h.anti hd
  obtain ⟨e, hc⟩ := moveTo_spec h (hd.pos _) ct
  exact ⟨e, ⟨by rw [e]; exact c, hc⟩⟩

variable {z w : P.SliceIdx → A}
local notation "J" => fun s => Ideal.comap ι (I s)

lemma perturb_data (x : D.Framed) (hz : InBox J d z) :
    (x.perturb I z).data = x.data.shift z :=
  (moveTo_box h hd (VertexData.box_shift hz)).1

lemma perturb_box (x : D.Framed) (hz : InBox J d z) :
    Box I d x (x.perturb I z) :=
  (moveTo_box h hd (VertexData.box_shift hz)).2

lemma perturb_perturb (x : D.Framed) (hz : InBox J d z) (hw : InBox J d w) :
    (x.perturb I z).perturb I w = x.perturb I (z+w) := by
  let n₁ := (perturb_box h hd x hz).near hd
  let n₂ := (perturb_box h hd (x.perturb I z) hw).near hd
  let n₃ := (perturb_box h hd x (hz.add hw)).near hd
  apply Near.eq h ((n₁.trans h.anti n₂).symm.trans h.anti n₃)
  rw [perturb_data h hd _ hw, perturb_data h hd _ hz, perturb_data h hd _ (hz.add hw),
    VertexData.shift_shift]

omit hd in
lemma perturb_zero (x : D.Framed) : x.perturb I 0 = x := by
  rw [perturb, VertexData.shift_zero, moveTo_self h]

omit hd in
lemma Near.perturb_eq (near : Near I x y) (e : y.data = x.data.shift z) :
    x.perturb I z = y := by rw [perturb, ← e, near.moveTo_eq h]

end Tags.Framed
end OAI.NumberTheory.Langlands.LatticeModifications
