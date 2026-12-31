module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Coordinates
public import OAI.NumberTheory.Langlands.TeichmullerDigits
public import OAI.NumberTheory.Langlands.LatticeModifications.Ring
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift

/-! Centered coordinate system. Finite Teichmüller increments. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Increment

open Langlands

open Langlands.AG

variable {R : Roster} {S : Shape R} {l : ℕ}
  {A : Type} [CommRing A] [PerfectRing A R.p]
  {B : Type} [CommRing B] [PerfectRing B R.p]

/-- Increment in `x⁻¹ x′ - 1`. -/
def raw (v : S.Full l → A) (i : S.Entry) : WittVector R.p A :=
  (WittVector.exists_digit fun j => if h : j < l then v (i,⟨j,h⟩) else 0).choose

lemma digit_raw (v : S.Full l → A) (i : S.Entry) (j : ℕ) :
    (raw v i).digit j = if h : j < l then v (i,⟨j,h⟩) else 0 :=
  (WittVector.exists_digit _).choose_spec _

def delta (v : S.Full l → A) (b : S.Block) :
    MatFamily b.count b.Factors (WittVector R.p A) :=
  fun e => Matrix.of fun i j => raw v ⟨b,e,i,j⟩


def Good (v : S.Full l → A) : Prop :=
  ∀ (b : S.Block) e, IsUnit (1 + delta v b e)

def roll {v : S.Full l → A} (h : Good v) : S.Matrices (WittVector R.p A) :=
  Matrices.pack fun b e => (h b e).unit

lemma matrix_block_roll {v : S.Full l → A} (h : Good v) (b : S.Block) :
    Gauge.matrix ((roll h).block b) = 1 + delta v b := by
  rw [roll,Matrices.block_pack]
  rfl

@[simp] lemma raw_zero (i : S.Entry) : raw (0 : S.Full l → A) i = 0 := by
  apply WittVector.ext_digit
  intro j
  simp [digit_raw]

@[simp] lemma delta_zero (b : S.Block) : delta (0 : S.Full l → A) b = 0 := by
  ext; simp [delta]

lemma good_zero : Good (0 : S.Full l → A) := fun b e => by simp

@[simp] lemma roll_zero : roll (good_zero (S := S) (A := A) (l := l)) = 1 := by
  refine Matrices.equiv.injective ?_
  rw [map_one]; funext b
  change Matrices.block (roll _) b = 1
  exact Gauge.matrix_injective (by rw [matrix_block_roll,delta_zero]; simp)

lemma map_raw (f : A →+* B) (v : S.Full l → A) (i : S.Entry) :
    WittVector.map f (raw v i) = raw (f ∘ v) i := by
  apply WittVector.ext_digit
  intro j
  rw [WittVector.map_digit, digit_raw, digit_raw]
  split <;> simp

lemma map_delta (f : A →+* B) (v : S.Full l → A) (b : S.Block) :
    MatFamily.map (WittVector.map f) (delta v b) = delta (f ∘ v) b := by
  funext e
  exact Matrix.ext fun i j => map_raw ..


lemma Good.map {v : S.Full l → A} (h : Good v) (f : A →+* B) :
    Good (f ∘ v) := by
  intro b e
  rw [← map_delta]
  change IsUnit (1 + (WittVector.map f).mapMatrix (delta v b e))
  simpa only [map_add,map_one] using (h b e).map (WittVector.map f).mapMatrix

lemma map_roll {v : S.Full l → A} (f : A →+* B) (h : Good v) :
    Matrices.map (WittVector.map f) (roll h) = roll (h.map f) := by
  refine Matrices.ext_block fun b => Gauge.matrix_injective ?_
  rw [Matrices.block_map,matrix_block_roll]
  change MatFamily.map _ (Gauge.matrix ((roll h).block b)) = _
  rw [matrix_block_roll,map_add,map_one,map_delta]

/-- Residual matrix increment. -/
def low [NeZero l] (v : S.Full l → A) (b : S.Block) :
    MatFamily b.count b.Factors A :=
  fun e => Matrix.of fun i j => v (⟨b,e,i,j⟩,0)

variable [NeZero l]

lemma good_iff [ZeroCast A R.p] (v : S.Full l → A) :
    Good v ↔ ∀ b e, IsUnit (1 + low v b e) := by
  unfold Good
  apply forall₂_congr
  intro b e
  have hx : WittVector.constantCoeff.mapMatrix (1 + delta v b e) = 1 + low v b e := by
    rw [map_add,map_one]
    refine congrArg (1 + ·) (Matrix.ext fun i j => ?_)
    change (raw v _).coeff 0 = v _
    rw [← WittVector.digit_zero_eq, digit_raw, dite_eq_left (NeZero.pos l)]
    rfl
  rw [← hx, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
  exact WittVector.isUnit_iff_coeff_zero _


def turn (v : {v : S.Full l → A // Good v}) : S.Matrices (JetRing R.p l A) :=
  Matrices.map JetRing.of (roll v.2)

omit [NeZero l] in
lemma matrix_block_turn (v : {v : S.Full l → A // Good v}) (b) :
    Gauge.matrix ((turn v).block b) =
      1 + MatFamily.map JetRing.of (delta v.1 b) := by
  rw [turn,Matrices.block_map]
  change MatFamily.map _ (Gauge.matrix ((roll _).block b)) = _
  rw [matrix_block_roll,map_add,map_one]

omit [NeZero l] in
lemma raw_ext {v w : S.Full l → A}
    (h : ∀ i, JetRing.of (l := l) (raw v i) = JetRing.of (raw w i)) : v = w := by
  funext ⟨i,j⟩
  have hh := JetRing.of_eq_iff .. |>.mp (h i) j.val (by simp)
  rw [← WittVector.digit_pow, ← WittVector.digit_pow, digit_raw, digit_raw,
    dite_eq_left j.isLt, dite_eq_left j.isLt] at hh
  exact (powMulEquiv A (R.p ^ j.val)).injective hh

omit [NeZero l] in
lemma turn_injective :
    Function.Injective (turn (S := S) (l := l) (A := A)) := by
  intro v w h
  refine Subtype.ext (raw_ext ?_)
  rintro ⟨b,e,i,j⟩
  have := congrArg (fun z => Gauge.matrix (Matrices.block z b)) h
  simp only [matrix_block_turn, add_right_inj] at this
  exact congrArg (fun x => x e i j) this


omit [NeZero l] in
lemma raw_surj (x : S.Entry → JetRing R.p l A) :
    ∃ v : S.Full l → A, ∀ i, JetRing.of (raw v i) = x i := by
  choose w hw using (fun i => JetRing.of_surjective (x i))
  refine ⟨fun d => (w d.1).digit d.2, fun i => ?_⟩
  rw [← hw, JetRing.of_eq_iff]
  intro j hj
  rw [← WittVector.digit_pow, ← WittVector.digit_pow,
    digit_raw,dite_eq_left (show j < l by simpa using hj)]

lemma turn_surjective [ZeroCast A R.p] :
    Function.Surjective (turn (S := S) (l := l) (A := A)) := by
  intro y
  obtain ⟨v,hv⟩ := raw_surj (S := S)
    (fun ⟨b,e,i,j⟩ => (Gauge.matrix (Matrices.block y b) - 1) e i j)
  have hy (b) : 1 + MatFamily.map JetRing.of (delta v b) =
      Gauge.matrix (Matrices.block y b) := by
    rw [add_comm,← eq_sub_iff_add_eq]
    exact funext fun e => Matrix.ext fun i j => hv ⟨b,e,i,j⟩
  have hl : (0:ℕ∞) < l := by simpa using NeZero.pos l
  have hg : Good v := by
    intro b e
    rw [Matrix.isUnit_iff_isUnit_det, ← JetRing.isUnit_of_iff hl, RingHom.map_det,
      ← Matrix.isUnit_iff_isUnit_det,map_add,map_one]
    change IsUnit ((1 + MatFamily.map JetRing.of (delta v b)) e)
    rw [hy]; exact ((Matrices.block y b) e).isUnit
  refine ⟨⟨v,hg⟩,Matrices.ext_block fun b => Gauge.matrix_injective ?_⟩
  rw [matrix_block_turn]; exact hy _


omit [NeZero l] in
lemma map_turn (f : A →+* B) (v : {v : S.Full l → A // Good v}) :
    Matrices.map (JetRing.map f) (turn v) =
      turn ⟨_,v.2.map f⟩ := by
  unfold turn
  rw [← map_roll,← Matrices.map_comp,← Matrices.map_comp]
  exact congrArg (fun k => Matrices.map k _) (RingHom.ext fun _ => JetRing.map_of ..)

variable [ZeroCast A R.p] [ZeroCast B R.p]

def decode (x : S.Matrices (JetRing R.p l A)) : S.Full l → A :=
  (turn_surjective x).choose.1

lemma good_decode (x : S.Matrices (JetRing R.p l A)) : Good (decode x) :=
  (turn_surjective x).choose.2

@[simp] lemma turn_decode (x : S.Matrices (JetRing R.p l A)) :
    turn ⟨_,good_decode x⟩ = x :=
  (turn_surjective x).choose_spec

@[simp] lemma decode_turn (v : {v : S.Full l → A // Good v}) :
    decode (turn v) = v.1 :=
  congrArg Subtype.val (turn_injective (turn_decode _))

lemma decode_map (f : A →+* B) (x : S.Matrices (JetRing R.p l A)) :
    decode (Matrices.map (JetRing.map f) x) = f ∘ decode x := by
  obtain ⟨v,rfl⟩ := turn_surjective x
  simp [map_turn]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Increment
