module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keep.Buffer
public import OAI.NumberTheory.Langlands.LatticeModifications.Keep.Cert
import OAI.NumberTheory.Langlands.LatticeModifications.ShelfTrace
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Twist

/-!
# Outside the active band: use a backup lap for a high-accuracy common start

At any wall-free desk the two frames can be made to share a
left factor while the right factors are drawn from a buffered pool.
In the main summand factor out the previous lap's start now taken
through Frobenius; what's left comes from at most two laps worth
of steps with tag p. Frobenius promotes twinning to the required
depth. In auxiliary summands the entire bank is buffered.

Hence, at high precision the pair is equivalent to frames sharing
the same left factor. They still agree at low precision in the mate
sense. Now the comparison nests by the buffer bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keep

open Matrix Fr
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "inc" => algebraMap A R

open Profile FieldSetup.Coil

variable {n : ℕ} {E : Type} {P : Profile n E}
    {T : Tags P (AinfC p) (FrameC p)}
    {b : Option P.Aux}
    (r : (P.spec b).shelf ι)
    (l : P.Desk b)
    (x y : T.Framed)

private abbrev data := VertexData.map inc x.data
private abbrev trunk := P.fromZero b (T.F (x.latFrame 0))
private abbrev branch := P.fromZero b (T.F (T.trip x.data))
private abbrev leaves := P.travelBank (data x) T.z l
private abbrev foot := r.fill (trunk x)
private abbrev top := r.fill (branch x * leaves l x)

private lemma factor : r.fill (x.bank l) = foot r x * top r l x := by
  rw [x.bank_eq, x.lang, map_mul T.F, map_mul (P.fromZero b), mul_assoc, map_mul,
      foot, trunk, x.latFrame_zero]

section
variable (z : ∀ i, T.z i = piUnit p)
include z

private lemma move (i : P.Panel) (f) : Buffer 1 ((data x).move T.z i f) := by
  rw [VertexData.move, z, data, VertexData.before_map]
  exact (buffer_show (x.data.before i f)).mul (buffer_diag _ f)

private lemma travel (i : P.Vertex) (f) : Buffer i.val ((data x).travel T.z i f) := by
  induction i using Fin.induction with
  | zero => exact buffer_one
  | succ i ih =>
    rw [VertexData.travel_succ]
    exact ih.mul (move x z (.inl i) f)

private lemma leaves_bound (a f) : Buffer (P.word.length+1) (leaves l x a f) := by
  cases b with
  | none =>
    cases a
    · exact (travel x z l.1 f).weaken l.1.isLt.le
    · exact (travel x z l.2 f).contra.weaken l.2.isLt.le
  | some i =>
    cases l
    · exact buffer_one.weaken (Nat.zero_le _)
    · exact (move x z (.inr i) f).contra.weaken (by omega)

private lemma top_bound (g : T.frob = Witt.Frame.frob.toRingHom) :
    Buffer (P.word.length + (P.word.length+1)) (top r l x) := by
  have trip (f) : Buffer P.word.length (T.trip x.data f) :=
    (travel x z (Fin.last _) f).mul (buffer_show (x.data.last f))
  have one (f) : Buffer P.word.length (T.F (T.trip x.data) f) := by
    change Buffer _ (GeneralLinearGroup.map T.frob _)
    rw [g]; exact (trip _).frob
  refine buffer_fill _ (fun a f => Buffer.mul ?_ (leaves_bound l x z a f))
  cases b with
  | none =>
    cases a
    · exact one f
    · exact (one f).contra
  | some i => exact buffer_one.weaken (Nat.zero_le _)

end

variable {d e : ℝ}

private lemma contra {X Y : Fr p (Fin n)} (h : Twin d X Y) :
    Twin d (MGL.contragredient X) (MGL.contragredient Y) :=
  twin_iff.mpr fun i j => twin_iff.mp h.inv j i

private lemma foot_twin (g : T.frob = Witt.Frame.frob.toRingHom)
    (h : b = none → ∀ f, Twin (d / p.val) (x.latFrame 0 f) (y.latFrame 0 f)) :
    Twin d (foot r x) (foot r y) := by
  apply (r.twin_fill ..).mpr
  cases b with
  | some _ => exact fun _ _ => .refl _
  | none =>
    have one (f) : Twin d (T.F (x.latFrame 0) f) (T.F (y.latFrame 0) f) := by
      apply twin_iff.mpr
      intro i j
      change T.frob _ - T.frob _ ∈ _
      rw [← map_sub, g, ← turn_one]
      have t := (turn_ideal 1).mpr (twin_iff.mp (h rfl (T.perm.symm f)) i j)
      rwa [zpow_one, mul_div_cancel₀ _ (by exact_mod_cast p.property.ne_zero)] at t
    intro a f
    cases a
    · exact one f
    · exact contra (one f)

lemma quiet (N : ℕ) (le : 4 * P.word.length + 2 ≤ N)
    (z : ∀ i, T.z i = piUnit p) (g : T.frob = Witt.Frame.frob.toRingHom) (ed : e ≤ d)
    (h : b = none → ∀ f, Twin (d / p.val) (x.latFrame 0 f) (y.latFrame 0 f))
    (mx : ∀ a f, Mate e (x.bank l a f) (y.bank l a f)) :
    Cert d e ((p.val : ℚ)^N) (r.fill (x.bank l)) (r.fill (y.bank l))
      (r.fill (x.bank l)) (r.fill (x.bank l)) 0 0 := by
  have c : Clear N ((top r l y)⁻¹ * top r l x) :=
    ((top_bound r l y z g).2.mul (top_bound r l x z g).1).weaken (by omega)
  obtain ⟨m, hm⟩ := c.grid
  have mh : Mate d (r.fill (y.bank l)) (foot r x * top r l y) := by
    rw [factor]
    exact ((foot_twin r x y g h).symm.mul (.refl _)).mate
  refine ⟨_, _, _, _, m, .refl _, mh, .refl _, ((r.mate_fill ..).mpr mx).trans (mh.mono ed), ?_,
    .inl ⟨rfl, rfl, rfl, rfl⟩⟩
  rw [factor, ← hm, mul_smul_comm, ← Units.val_mul, mul_assoc, mul_inv_cancel_left]

end OAI.NumberTheory.Langlands.LatticeModifications.Keep
