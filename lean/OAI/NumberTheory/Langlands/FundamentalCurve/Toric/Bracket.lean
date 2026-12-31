module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Box

/-!
# Bracket matrices

Dual multiplication by linear and Frobenius-bracket powers,
including the self-bracket for prime-field testing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC Filter AddMonoidAlgebra

abbrev Two := PairN × PairN

variable {R S : Type} [CommRing R] [CommRing S]

def leftV : R[Two] × R[Two] := pairMap injL vars
def rightV : R[Two] × R[Two] := pairMap injR vars

/-- `[X,Y^q]`. -/
def br (q : ℕ) : R[Two] := detB leftV (rightV ^ q)

/-- `[X,X^q]`. -/
def phi (q : ℕ) : R[PairN] := detB vars (vars ^ q)

variable (q : ℕ)

lemma br_eq :
    br (R := R) q =
      single ((0, 1), (q, 0)) 1 - single ((1, 0), (0, q)) 1 := by
  have l : (leftV (R := R)) =
      (single ((1, 0), 0) 1, single ((0, 1), 0) 1) :=
    Prod.ext (injL_single ..) (injL_single ..)
  have r : (rightV (R := R)) =
      (single (0, (1, 0)) 1, single (0, (0, 1)) 1) :=
    Prod.ext (injR_single ..) (injR_single ..)
  simp [br, detB, l, r, single_pow]

lemma phi_eq :
    phi (R := R) q = single (q, 1) 1 - single (1, q) 1 := by
  simp [phi, detB, vars, single_pow]

lemma br_ne [Nontrivial R] : br (R := R) q ≠ 0 := by
  intro h
  simpa [br_eq] using congr(($h).coeff ((0, 1), (q, 0)))

lemma br_map (σ : R →+* S) : mapRingHom _ σ (br q) = br q := by
  simp [br_eq]

lemma phi_map (σ : R →+* S) : mapRingHom _ σ (phi q) = phi q := by
  simp [phi_eq]

def wt2 : Two →+ ℕ × ℕ := wt.prodMap wt

lemma br_deg (k : ℕ) : Homog wt2 (k, q * k) (br (R := R) q ^ k) := by
  have h : Homog wt2 (1, q) (br (R := R) q) := by
    rw [br_eq]
    exact .sub (.single (by simp [wt2, wt_apply]) _) (.single (by simp [wt2, wt_apply]) _)
  simpa [mul_comm] using h.pow k

lemma phi_deg (k : ℕ) : Homog wt ((q + 1) * k) (phi (R := R) q ^ k) := by
  have h : Homog wt (q + 1) (phi (R := R) q) := by
    rw [phi_eq]
    exact .sub (.single rfl _) (.single (Nat.add_comm ..) _)
  simpa [mul_comm] using h.pow k

lemma Homog.fits₂ {f : R[Two]} {a b c d k l : ℕ}
    (h : Homog wt2 (k, l) f) (hk : a - k = c) (hl : b - l = d) :
    Fits ((win a).prodMap (win b)) ((win c).prodMap (win d)) f := by
  rintro ⟨u, v⟩ he ⟨x, y⟩
  have h' : wt u = k ∧ wt v = l := Prod.ext_iff.mp (h he)
  change (x + u, y + v) ∈ _ ↔ _
  simp only [range_prod, range_win, map_add, h'.1, h'.2]
  omega

variable {q}
section
variable (s : Scale)

abbrev plane (a b : ℝ) := (line s a).tensor (line s b)

def slideM (a b : ℝ) (f : s.ι → R[PairN]) : Mat (line s a) (line s b) R :=
  fun i => short _ _ (f i)

def slideM₂ (a b c d : ℝ) (f : s.ι → R[Two]) : Mat (plane s a b) (plane s c d) R :=
  fun i => cutM ((win _).prodMap (win _)) ((win _).prodMap (win _)) (f i)

def linM (a b : ℝ) (p : R × R) (t : ℝ) : Mat (line s a) (line s b) R :=
  slideM s a b (bar s vars (pairMap cst p) t)

def phiM (a b : ℝ) (q : ℕ) (t : ℝ) : Mat (line s a) (line s b) R :=
  slideM s a b (bar s vars (vars ^ q) t)

def brM (a b c d : ℝ) (q : ℕ) (t : ℝ) : Mat (plane s a b) (plane s c d) R :=
  slideM₂ s a b c d (bar s leftV (rightV ^ q) t)

end

variable {s : Scale} {a b c d t : ℝ}

lemma slide_code {f : s.ι → R[PairN]} (ht : 0 ≤ t) (he : a - t = b)
    (h : ∀ᶠ i in s.U, Homog wt (wid s i t) (f i)) :
    Codes (seg s a) (seg s b) (slideM s a b f) f := by
  subst b
  filter_upwards [h, wid_sub s a ht] with i hi e
  exact ⟨hi.fits e, rfl⟩

lemma lin_code (p : R × R) (ht : 0 ≤ t) (he : a - t = b) :
    Codes (seg s a) (seg s b) (linM s a b p t) (bar s vars (pairMap cst p) t) :=
  slide_code ht he (.of_forall fun _ => Homog.linPow ..)

lemma phi_code (ht : 0 ≤ t) (he : a - ((q + 1 : ℕ) : ℝ) * t = b) :
    Codes (seg s a) (seg s b) (phiM s a b q t) (bar s (vars (R := R)) (vars ^ q) t) := by
  refine slide_code (mul_nonneg (Nat.cast_nonneg _) ht) he ?_
  filter_upwards [wid_mul_nat s ht (q + 1)] with i h
  rw [h]
  exact phi_deg ..

lemma br_code (ht : 0 ≤ t) (hc : a - t = c) (hd : b - q * t = d) :
    Codes (rect (seg s a) (seg s b)) (rect (seg s c) (seg s d)) (brM s a b c d q t)
      (bar s (leftV (R := R)) (rightV ^ q) t) := by
  subst c d
  filter_upwards [wid_mul_nat s ht q, wid_sub s a ht,
    wid_sub s b (mul_nonneg (Nat.cast_nonneg q) ht)] with i h ha hb
  rw [h] at hb
  exact ⟨(br_deg ..).fits₂ ha hb, rfl⟩

lemma diag_code (ht : 0 ≤ t) (hc : a - t = c) (hd : b - t = d) :
    Codes (rect (seg s a) (seg s b)) (rect (seg s c) (seg s d)) (brM s a b c d 1 t)
      (bar s (leftV (R := R)) rightV t) := by
  rw [← pow_one (rightV (R := R))]
  exact br_code ht hc (by simpa)

lemma injL_cst {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (p : R × R) :
    pairMap (injL (M := M) (N := N)) (pairMap cst p) = pairMap cst p :=
  Prod.ext (injL_single ..) (injL_single ..)

lemma injR_cst {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (p : R × R) :
    pairMap (injR (M := M) (N := N)) (pairMap cst p) = pairMap cst p :=
  Prod.ext (injR_single ..) (injR_single ..)

lemma irr_cst {M : Type} [AddCommMonoid M] {p : R × R} (h : irr p = ⊤) :
    irr (pairMap (cst (M := M)) p) = ⊤ := by
  rw [← map_irr, h, Ideal.map_top]

lemma lin_code_left (p : R × R) (ht : 0 ≤ t) (hc : a - t = c) :
    Codes (rect (seg s a) (seg s b)) (rect (seg s c) (seg s b))
      (Mat.tensor (linM s a c p t) (Mat.id _))
      (bar s leftV (pairMap cst p) t) := by
  rw [← injL_cst]
  exact (lin_code p ht hc).bar_left _

lemma lin_code_right (p : R × R) (ht : 0 ≤ t) (hd : b - t = d) :
    Codes (rect (seg s a) (seg s b)) (rect (seg s a) (seg s d))
      (Mat.tensor (Mat.id _) (linM s b d p t))
      (bar s rightV (pairMap cst p) t) := by
  rw [← injR_cst]
  exact (lin_code p ht hd).bar_right _

section
variable (σ : R →+* S)

lemma linM_map (p : R × R) :
    Mat.map (linM s a b p t) σ = linM s a b (pairMap σ p) t := by
  funext i
  change (cutM _ _ (lin p ^ _)).map σ = cutM _ _ (lin (pairMap σ p) ^ _)
  rw [← cutM_map, map_pow, lin_map]

lemma phiM_map :
    Mat.map (phiM s a b q t) σ = phiM s a b q t := by
  funext i
  change (cutM _ _ (phi q ^ _)).map σ = cutM _ _ (phi q ^ _)
  rw [← cutM_map, map_pow, phi_map]

lemma brM_map :
    Mat.map (brM s a b c d q t) σ = brM s a b c d q t := by
  funext i
  change (cutM _ _ (br q ^ _)).map σ = cutM _ _ (br q ^ _)
  rw [← cutM_map, map_pow, br_map]

end

section
variable {K M : Type} [Field K] [AddCommMonoid M] [NoZeroDivisors K[M]]
    {X Y : Space s} {x : Box X M} {y : Box Y M}

lemma Codes.rank {A : Mat X Y K} {f : s.ι → K[M]} (h : Codes x y A f)
    (hf : ∀ᶠ i in s.U, f i ≠ 0) :
    ∀ᶠ i in s.U, (A i).rank = Fintype.card (Y.basis i) := by
  filter_upwards [h, hf] with i ⟨hi, he⟩ hi0
  rw [← he]
  exact LinearIndependent.rank_matrix (hi.rows_linearIndependent hi0)

lemma linM_rank {p : K × K} (hp : p ≠ 0) (ht : 0 ≤ t) (he : a - t = b) :
    ∀ᶠ i in s.U, (linM s a b p t i).rank = Fintype.card ((line s b).basis i) :=
  (lin_code p ht he).rank (.of_forall fun _ => pow_ne_zero _ (lin_ne hp))

lemma brM_rank (ht : 0 ≤ t) (hc : a - t = c) (hd : b - q * t = d) :
    ∀ᶠ i in s.U, (brM (R := K) s a b c d q t i).rank = Fintype.card ((plane s c d).basis i) :=
  (br_code ht hc hd).rank (.of_forall fun _ => pow_ne_zero _ (br_ne q))

end

lemma Lab.Sees.transverse {L : Type} [Preorder L] [Bot L] {U : L}
    {P : Lab (line s a) R L} {x y : R × R} {t' : ℝ}
    (hx : P.Sees U (seg s a) (bar s vars (pairMap cst x) t))
    (hy : P.Sees U (seg s a) (bar s vars (pairMap cst y) t'))
    (hd : IsUnit (detB x y)) (ht : 0 ≤ t) (ht' : 0 ≤ t') (he : t + t' ≤ a) :
    U ≤ ⊥ := by
  apply (P.bottom U).mpr
  filter_upwards [hx, hy, (P.fst U).eventually (wid_add s ht ht'),
      (P.fst U).eventually (wid_le s he)] with p hp hq hplus hw
  rcases Nat.eq_zero_or_pos (wid s p.i a) with h | h
  · let : IsEmpty ((line s a).basis p.i) := ⟨fun i => by have := Fin.isLt i; omega⟩
    exact top_unique fun v _ => Subsingleton.elim v 0 ▸ p.T.zero_mem
  rw [hplus] at hw
  exact Toric.transverse h hd hp hq hw

lemma Codes.commute {M : Type} [AddCommMonoid M] {X Y Z W : Space s}
    {x : Box X M} {y : Box Y M} {z : Box Z M} {w : Box W M} {f g}
    {A : Mat X Y R} {B : Mat X Z R} {A' : Mat Z W R} {B' : Mat Y W R}
    (hA : Codes x y A f) (hB : Codes x z B g) (hA' : Codes z w A' f) (hB' : Codes y w B' g) :
    ∀ᶠ i in s.U, Mat.seq A B' i = Mat.seq B A' i :=
  (hA.seq hB').unique (hB.seq hA') (.of_forall fun _ => mul_comm _ _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
