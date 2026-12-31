module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keep.Route
public import OAI.NumberTheory.Langlands.LatticeModifications.Keep.Strike
import OAI.NumberTheory.Langlands.LatticeModifications.ShelfTrace

/-!
# The active link of a residual struck pair

Apply Strike to filled banks at the struck panel. Pred frames
are twin at high precision so replace both by the first one;
also absorb its before-matrix. Second frame differs by a routed
upper Teichmüller motion, exactly as needed. The extrusion of the
struck bank gives exactly a further expansion with the residue
closeness demanded for the plane frame.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keep

open Matrix Fr
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "O" => unitBall (Tilt p (Cp p))
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "red" => (WittVector.constantCoeff : A →+* O)
local notation "inc" => algebraMap A R

variable {n : ℕ} {E : Type} {P : Profile n E} (j : P.Panel)
local notation "s" => P.step j
variable (r : (P.shot j).shelf ι)

local notation "W" => AinfQ p (Cp p)
local notation "lift" => (Witt.Frame.of : W →+* R)
local notation "Te" => WittVector.teichmuller p

variable (rank : (P.step j).rank = 1)
include rank

private lemma wing_zero {Λ : Type} [CommRing Λ] (v : (s).UpperIdx → Λ) :
    ((s).wing *ᵥ v) (s).headFin = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp [Step.wing, (Step.hole_ne rank i).symm]

private lemma wing_hole {Λ : Type} [CommRing Λ] (v : (s).UpperIdx → Λ) (i) :
    ((s).wing *ᵥ v) ((s).hole i) = v i := by
  simp [mulVec, dotProduct, Step.wing_hole rank]

private lemma fill_extrude (B : Gauge (P.size j) (P.Factors j) A) :
    r.fill ((P.shot j).map lift (P.extrude j B)) =
      showMat (port j r B) * D p (mark j r) := by
  rw [Profile.extrude, P.map_nock]
  change port j r _ = _
  have pe : Units.map (lift).toMonoidHom (Witt.Laurent.pu ..) = piUnit p := by
    apply Units.ext
    change (lift) _ = _
    rw [pi_val]; simp
  have eq : Gauge.map (lift) (Gauge.map Witt.Laurent.of B) = Gauge.map inc B := by
    apply Gauge.matrix_injective; ext e i k
    exact (Witt.Frame.algebraMap_eq _).symm
  rw [map_mul, eq, Step.map_diag, pe, map_mul, ← map_port, port_diag_p j r rank]

variable {d e : ℝ}

private lemma blast (v v' : (s).UpperIdx → O) (α : O) (m : (P.shot j).Bank W)
    (prim : ∃ i, IsUnit (v i)) (ne : α ≠ 0)
    (approx : ∀ i, ‖v i - v' i‖ ≤ Real.exp (-e))
    (out : P.Extrudes j v' m) (X : Fr p ι) :
    let U := port j r ((s).aimer ((s).upper (fun i => Te (α * v i))))
    let z := D p (mark j r)
    Cert d e 1 (X * z) (X * showMat U * z) X
      (X * z * r.fill ((P.shot j).map lift m)) 1 (-Real.log ‖α‖) := by
  obtain ⟨B, rfl, u, hcol⟩ := out
  obtain ⟨i, hi⟩ := prim
  let w := fun a => Te (v a)
  let k := row j r ((s).hole i)
  let a := if (s).down then -Te α else Te α
  have hk : mark j r ≠ k := (row j r).injective.ne (Step.hole_ne rank i).symm
  have an : ‖red a‖ = ‖α‖ := by
    dsimp only [a]; split
    · rw [map_neg, norm_neg]; simp
    simp
  dsimp only
  rw [show (fun i => Te (α * v i)) = Te α • w from funext fun _ => map_mul ..,
    fill_extrude _ _ rank, ← mul_assoc _ (showMat (port j r B)), ← an]
  refine strike X _ _ (sail j r w) a hk ?_ ?_ (arrow _ _ rank w _) ?_ u ?_
  · dsimp only [k]
    rw [sail_row, wing_hole j rank]; exact hi.map (Te)
  · rw [mark, sail_row, wing_zero j rank]
  · exact norm_ne_zero_iff.mp (an.symm ▸ norm_ne_zero_iff.mpr ne)
  intro l
  by_cases hl : l ∈ Set.range (row j r)
  · obtain ⟨l, rfl⟩ := hl
    rw [mark, port_diag, sail_row]
    have ee : red ((B (s).factor).val l (s).headFin) = u.val * ((s).wing *ᵥ v') l :=
      hcol l
    rw [ee, ← mul_sub]; apply mul_small
    rcases eq_or_ne l (s).headFin with rfl|ne
    · rw [wing_zero j rank, wing_zero j rank, map_zero, sub_zero, norm_zero]
      exact (Real.exp_pos _).le
    obtain ⟨l, rfl⟩ := Step.exists_hole rank ne
    rw [wing_hole j rank, wing_hole j rank, norm_sub_rev]
    simpa [w] using approx l
  rw [mark, port_out _ _ _ hl, sail_out _ _ _ hl, map_zero, mul_zero, sub_zero, norm_zero]
  exact (Real.exp_pos _).le

private lemma fill_struck {T : Tags P A R}
    (z : T.z j = piUnit p) (x : T.Framed) :
    r.fill (x.bank (P.struck j)) =
      r.fill (x.bank (P.pred j)) *
        showMat (port j r ((s).aimer (x.data.before j))) * D p (mark j r) := by
  rw [x.bank_struck, z, map_mul, map_mul, ← port_diag_p _ _ rank]
  unfold showMat
  rw [map_port]; rfl

lemma active {T : Tags P A R} (z : T.z j = piUnit p) (x y : T.Framed)
    (twin : ∀ l f, Twin d (x.bank (P.pred j) l f) (y.bank (P.pred j) l f))
    (v v' : (s).UpperIdx → O) (α : O) (m : (P.shot j).Bank W)
    (prim : ∃ i, IsUnit (v i)) (ne : α ≠ 0)
    (approx : ∀ i, ‖v i - v' i‖ ≤ Real.exp (-e))
    (out : P.Extrudes j v' m)
    (diff : y.data.before j = x.data.before j * (s).upper (fun i => Te (α * v i))) :
    Cert d e 1
      (r.fill (x.bank (P.struck j))) (r.fill (y.bank (P.struck j)))
      (r.fill (x.bank (P.pred j)))
      (r.fill (x.bank (P.struck j) * (P.shot j).map lift m))
      1 (-Real.log ‖α‖) := by
  rw [map_mul, fill_struck _ _ rank z x, fill_struck _ _ rank z y,
      diff, map_mul, map_mul, map_mul, ← mul_assoc]
  exact (blast j r rank v v' α m prim ne approx out _).adjust (.refl _)
    (Twin.mate (.mul (.mul (.mul ((r.twin_fill ..).mpr twin).symm (.refl _))
      (.refl _)) (.refl _)))
    (showMat_mate ..).symm (.refl _)

end OAI.NumberTheory.Langlands.LatticeModifications.Keep
