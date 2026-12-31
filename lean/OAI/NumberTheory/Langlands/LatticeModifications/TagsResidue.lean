module

public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsStandard
public import OAI.NumberTheory.Langlands.LatticeModifications.Box
public import OAI.NumberTheory.Langlands.Witt.FrameResidue

/-!
# Bounded reduction

The filtration on strings by denominator bound on the **end** lattice in
the residue field. Auxiliary panels are not measured. The bound always
controls all vertices, with an offset depending on the profile.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime] {a b : ℤ}

namespace Coset

variable {R : Type} [CommRing R] [PerfectRing R p] [ZeroCast R p]

/-- Lattice fits between the standard lattices shifted by ±m. -/
def Between (x : Coset n E (WittVector p R) (Laurent p R)) (m : ℤ) : Prop :=
  lift (fun g => g.Bounded m) (by
    intro g h
    have h0 := Gauge.bounded_laurent h
    change (g * Gauge.laurent h).Bounded m = _
    exact propext ⟨fun h' => by simpa only [add_zero, mul_inv_cancel_right] using h'.mul h0.inv,
      fun h' => by simpa only [add_zero] using h'.mul h0⟩) x

@[simp] lemma between_mk (g : Gauge n E (Laurent p R)) :
    (mk (WittVector p R) g).Between a ↔ g.Bounded a := .rfl

variable {x : Coset n E (WittVector p R) (Laurent p R)}

lemma Between.weaken : x.Between a → a ≤ b → x.Between b := by
  cases x; exact Gauge.Bounded.weaken

lemma exists_between [Finite E] (x : Coset n E (WittVector p R) (Laurent p R)) :
    ∃ m, x.Between m := by
  cases x; exact Gauge.exists_bounded _

end Coset

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]
local notation "A" => WittVector p (unitBall K)
local notation "L" => Laurent p (resField K)

lemma red_algebraMap_witt (a : A) :
    Frame.red p K (algebraMap A (Frame p K) a) =
    algebraMap _ L (WittVector.map (unitBall.residue K) a) := by
  rw [Frame.algebraMap_eq, Frame.red_of, Laurent.map_of]

def Coset.red :
    Coset n E A (Frame p K) → Coset n E (WittVector p (resField K)) L :=
  map _ _ red_algebraMap_witt

lemma Coset.red_mk (g : Gauge n E (Frame p K)) :
    (mk A g).red = mk _ (Gauge.map (Frame.red p K) g) := rfl

/-- Denominator bound on the reduction of a lattice. -/
def Coset.Bounded (x : Coset n E A (Frame p K)) (m : ℤ) : Prop :=
  x.red.Between m

@[simp] lemma Coset.bounded_mk (g : Gauge n E (Frame p K)) :
    (mk A g).Bounded a ↔ (Gauge.map (Frame.red p K) g).Bounded a := .rfl

lemma Coset.Bounded.weaken {x : Coset n E A (Frame p K)} :
    x.Bounded a → a ≤ b → x.Bounded b := Between.weaken

lemma Coset.exists_bounded [Finite E] (x : Coset n E A (Frame p K)) :
    ∃ m, x.Bounded m := x.red.exists_between

namespace Tags.String
variable {P : Profile n E} {D : Tags P (WittVector p (unitBall K)) (Frame p K)}

/-- Denominator bound on the reduction of the string endpoint. -/
def Bounded (x : D.String) (m : ℤ) : Prop := (x.lat (Fin.last _)).Bounded m

lemma Bounded.weaken {x : D.String} :
    x.Bounded a → a ≤ b → x.Bounded b := Coset.Bounded.weaken

lemma exists_bounded [Finite E] (x : D.String) :
    ∃ m, x.Bounded m := Coset.exists_bounded _

end Tags.String

lemma red_eq_zero_depth {s : ℝ} (hs : 0 < s) {x : Frame p K}
    (h : x ∈ Tags.depth p K s) : Frame.red p K x = 0 :=
  Frame.red_eq_zero
    (div_pos hs (Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out)))) h

lemma Tag.red_z (t : Tag p K) :
    Units.map (Frame.red p K).toMonoidHom t.z = Laurent.pu p (resField K) := by
  obtain ⟨s, hs, h⟩ := t.deep
  rw [← Tags.comap_depth, Ideal.mem_comap, map_sub, map_natCast] at h
  apply Units.ext
  have e := red_eq_zero_depth hs h
  rw [map_sub, map_natCast, sub_eq_zero] at e
  exact e

lemma Step.bounded_diag_p {R : Type} [CommRing R] [PerfectRing R p] [ZeroCast R p]
    (s : Step n E) :
    (s.diag (Laurent.pu p R)).Bounded 1 := by
  classical
  have h (s : Step n E) : (Gauge.matrix (s.diag (Laurent.pu p R))).Fil (-1) := by
    intro e i j
    rw [matrix_diag, Matrix.diagonal_apply]
    split
    · split
      · split
        · have h := Laurent.pz_fil (p := p) (R := R) 1
          rw [Laurent.pz, zpow_one] at h
          exact h.weaken (by decide)
        · have h := Laurent.pz_fil (p := p) (R := R) (-1)
          rw [Laurent.pz, zpow_neg, zpow_one] at h
          exact h
      · exact Laurent.one_fil.weaken (by decide)
    · exact Laurent.zero_fil _
  rw [Gauge.Bounded, ← diag_rev]
  exact ⟨h _, h _⟩

lemma Step.Modifies.bounded {s : Step n E} {t : Tag p K}
    {x y : Coset n E A (Frame p K)}
    (h : s.Modifies t.z x y) (hx : x.Bounded a) :
    y.Bounded (a+1) := by
  obtain ⟨g, rfl, rfl⟩ := h
  rw [Coset.bounded_mk] at hx ⊢
  rw [map_mul, map_diag, t.red_z]
  exact hx.mul s.bounded_diag_p

namespace Tags
variable {P : Profile n E} {π : E ≃ E} {t : P.Panel → Tag p K}

lemma ofTag_twist_bounded_iff (x : Coset n E A (Frame p K)) :
    ((ofTag P π t).twist x).Bounded a ↔ x.Bounded a := by
  cases x with
  | mk g =>
  have e : Gauge.map (Frame.red p K) ((ofTag P π t).F g) =
      Gauge.F π (Gauge.map (Frame.red p K) g) := by
    funext e
    exact Units.ext (Matrix.ext fun i j => Frame.red_frob ((g _).val i j))
  rw [twist_mk, Coset.bounded_mk, Coset.bounded_mk, e, Gauge.bounded_F]

namespace String
variable {x : (ofTag P π t).String}

lemma bounded_iff_zero : x.Bounded a ↔ (x.lat 0).Bounded a := by
  rw [x.start, ofTag_twist_bounded_iff]; rfl

lemma Bounded.lat_val (hx : x.Bounded a) (i : P.Vertex) :
    (x.lat i).Bounded (a + i.val) := by
  induction i using Fin.induction with
  | zero => rw [Fin.val_zero, Nat.cast_zero, add_zero]; exact bounded_iff_zero.mp hx
  | succ i ih =>
    rw [Fin.val_succ, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact Step.Modifies.bounded (t := t (.inl i)) (x.leg i) ih

lemma Bounded.lat (hx : x.Bounded a) (i : P.Vertex) :
    (x.lat i).Bounded (a + P.word.length) :=
  (hx.lat_val i).weaken (by have := i.isLt; omega)

end String
end Tags

lemma Gauge.Congr.red {s : ℝ} {x y : Gauge n E (Frame p K)}
    (h : Congr (Tags.depth p K s) x y) (hs : 0 < s) :
    Gauge.map (Frame.red p K) x = Gauge.map (Frame.red p K) y := by
  rw [← congr_bot, congr_map]
  exact h.mono fun _ hz => red_eq_zero_depth hs hz

lemma Coset.Close.red {s : ℝ} {x y : Coset n E A (Frame p K)}
    (h : Close (Tags.depth p K s) x y) (hs : 0 < s) :
    x.red = y.red := by
  cases x
  obtain ⟨g, rfl, e⟩ := h.frame
  rw [red_mk, red_mk, e.red hs]

lemma Coset.Close.bounded_iff {s : ℝ} {x y : Coset n E A (Frame p K)}
    (h : Close (Tags.depth p K s) x y) (hs : 0 < s) :
    x.Bounded a ↔ y.Bounded a := by
  rw [Bounded, Bounded, h.red hs]

lemma Tags.String.Box.bounded_iff {P : Profile n E} {D : Tags P A (Frame p K)}
    {d : P.BoxIdx → ℝ} {x y : D.String}
    (h : Box (depth p K) d x y) (hd : Profile.Native p d) :
    x.Bounded a ↔ y.Bounded a :=
  (h.lat _).bounded_iff (hd.pos _)

end OAI.NumberTheory.Langlands.LatticeModifications
