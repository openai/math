module

public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Moment
import OAI.NumberTheory.Transcendence.Schanuel.Flags.Diagrams
import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Analytic
import OAI.NumberTheory.Transcendence.Schanuel.Osculation.Moments

/-!
# Generation of moment flags

Choose the main slopes from a cyclic family or use a single prescribed deformation.
The auxiliary pairs have slopes `1` and `b`. The connection has pure degree one,
which implies transversality.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Flags

open Matrix Specialization Holonomy PowerSeries
open scoped Matrix.Norms.Operator

section

variable {I D : Type} [DecidableEq D]

lemma taylorMatrix_block (f : D → ℂ → Matrix I I ℂ) :
    taylorMatrix (fun z => blockDiagonal (fun i => f i z)) =
      blockDiagonal (fun i => taylorMatrix (f i)) := by
  ext ⟨j,i⟩ ⟨k,l⟩
  by_cases h : i = l
  · simp [taylorMatrix_apply, blockDiagonal_apply, h]
  · simp [taylorMatrix_apply, blockDiagonal_apply, h, taylorSeries_const]

variable [Fintype D] [Fintype I]

lemma analytic_block {f : D → ℂ → Matrix I I ℂ}
    (h : ∀ i, AnalyticAt ℂ (f i) 0) :
    AnalyticAt ℂ (fun z => blockDiagonal (fun i => f i z)) 0 := by
  rw [analyticAt_op_iff]
  intro i j
  simp only [blockDiagonal_apply]
  by_cases e : i.2 = j.2
  · simp only [ite_eq_left e]
    exact (h _).op_apply _ _
  simp only [ite_eq_right e]
  exact analyticAt_const

variable [DecidableEq I]

lemma connection_of {F : Frame I ℂ⟦X⟧} (P : Matrix I I ℂ⟦X⟧)
    (h : F.coor.map (derivative (R := ℂ)) = P * F.coor) :
    connection F = -P := by
  apply eq_neg_of_add_eq_zero_left
  have one : F.coor * F.mat = (1 : Matrix I I ℂ).map C := by
    simp
  have := deriv_mul_mat F.coor F.mat
  rw [one, deriv_map_C, h, Matrix.mul_assoc, F.coor_mul_mat, Matrix.mul_one] at this
  exact this.symm

end

section

variable {p : Pole} {ι D : Type} {K : IntermediateField ℚ ℂ}

local notation "φ" => algebraMap K ℂ

variable [Fintype ι] [DecidableEq ι]

section

variable [Fintype D] [DecidableEq D]
variable (n : ℕ) (s : Holonomy.Site p ι) (c : D → Coord ι → K)

lemma seed_coor (z : ℂ) :
    (seed n s c).coor z = blockDiagonal (fun i =>
      (cmp n (s.ray (φ ∘ c i) z)).val) := rfl

lemma seed_hol : (seed n s c).Hol := by
  have h : AnalyticAt ℂ (seed n s c).coor 0 := by
    rw [funext (seed_coor n s c)]
    exact analytic_block (fun i => analytic_cmp_ray n s (φ ∘ c i))
  change AnalyticAt ℂ (fun z => ((((seed n s c).basis z)⁻¹)⁻¹).val) 0
  conv => arg 2; ext; rw [GeneralLinearGroup.coe_inv]
  exact h.op_inv (((seed n s c).basis 0)⁻¹).isUnit

lemma seed_forward (h : (seed n s c).Hol) :
    (taylorFrame h).coor =
      blockDiagonal (fun i => (drive p n s.z (φ ∘ c i)).val) *
      ((base n s D).map C).coor := by
  rw [taylorFrame_coor, funext (seed_coor n s c),
    taylorMatrix_block (fun i z => (cmp n (s.ray (φ ∘ c i) z)).val),
    Frame.coor_map, base_coor, blockDiagonal_map _ _ (map_zero _),
    ← blockDiagonal_mul]
  exact congrArg blockDiagonal (funext fun i => taylorMatrix_cmp n s (φ ∘ c i))

lemma seed_backward (h : (seed n s c).Hol) :
    (deRham h (base n s D)).mat =
      blockDiagonal (fun i => (drive p n s.z (φ ∘ c i))⁻¹.val) := by
  rw [deRham, coords_mat]
  conv => rhs; rw [← Matrix.mul_one (blockDiagonal _), ← (taylorFrame h).coor_mul_mat]
  rw [seed_forward, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← blockDiagonal_mul]
  simp only [Units.inv_mul, ← Pi.one_def, blockDiagonal_one, Matrix.one_mul]

lemma seed_trans : (seed n s c).Transverse := by
  let h := seed_hol n s c
  apply (trans_iff h).mp
  let R := blockDiagonal (fun i =>
    omega p n (lines s.z (φ ∘ c i)) (C ∘ (φ ∘ c i)))
  have eq : (taylorFrame h).coor.map (derivative (R := ℂ)) = R * (taylorFrame h).coor := by
    rw [seed_forward, deriv_mul_mat, Frame.coor_map, deriv_map_C, Matrix.mul_zero,
      zero_add, blockDiagonal_map _ _ (map_zero _)]
    simp_rw [derivative_drive]
    rw [← Matrix.mul_assoc, ← blockDiagonal_mul]
  rw [trans, connection_of R eq]
  intro i j hij
  dsimp only [R]
  rw [Matrix.neg_apply, neg_eq_zero, blockDiagonal_apply]
  split
  · apply homog_omega
    change -(deg i.1 : ℤ) - - (deg j.1 : ℤ) < -1 at hij
    dsimp only
    omega
  · rfl

end

section

variable {n m : ℕ} (t : ι → Dot p) (y : ι → K)
variable (hy : ∀ i, (t i).z = y i)
include hy

omit [Fintype ι] [DecidableEq ι] in
lemma site_z : (site t).z = φ ∘ stem y := by
  apply funext; rintro ⟨i,_|_⟩
  · simp [Holonomy.Site.z, site]
  · exact hy i

omit [Fintype ι] [DecidableEq ι] in
lemma safe (i : Coord ι) : Safe p (stem y i) := by
  have h := (site t).safe i
  rw [site_z t y hy, Function.comp_apply] at h
  exact ⟨fun e => h.1 (by rw [e,map_zero]), fun e => h.2 (by rw [e,map_ratCast])⟩

lemma backward_drive (c : Coord ι → K) :
    backward (drive p n (stem y) c) = (drive p n (site t).z (φ ∘ c))⁻¹.val := by
  rw [site_z t y hy, ← map_drive p n _ c φ (safe t y hy)]
  rfl

lemma cyclic [ScalarRigidity] (n : ℕ) :
    ∃ S : Finset (Coord ι → K), S.Nonempty ∧
      Cyclic (drive p n (stem y)) (fun i : S => i.val) := by
  obtain ⟨S, h, v⟩ := ScalarRigidity.cyclic φ p n (site t).z (site t).safe
  refine ⟨S, h, fun x hx => v x ?_⟩
  intro c hc
  have h₁ := hx ⟨c,hc⟩
  rw [backward_drive t y hy] at h₁
  exact h₁

end

variable {m : ℕ}

/-- Auxiliary target slope. -/
def slope (b : Pair m → K) (r : Aux m) : K :=
  if r.2 then b r.1 else 1

/-- Extend slopes to all endpoints of the seed. -/
def extend (c : Coord ι → K) (b : Pair m → K) :
    Coord (Slots ι m) → K :=
  fun i => Sum.elim (fun j => c (j,i.2)) (fun r => if i.2 then slope b r else 0) i.1

def invAux (p : Pole) (n : ℕ) (b : Pair m → K) (r : Aux m) :
    GL (W n) ℂ⟦X⟧ :=
  (drive1 p n 1 1 0 (φ (slope b r)))⁻¹

variable {n : ℕ}

lemma impulse (p : Pole) (hn : 1 ≤ n) (b : Pair m → K) :
    Impulse hn b (invAux p n b) := by
  have take (r) := gradedScaling_drive1 p n 1 1 0 (φ (slope b r))
  constructor
  · intro r
    exact ((take r).inv (one_mul 1)).diag _ |>.trans (one_pow _)
  intro r
  rw [invAux, show letter hn = short hn from rfl, (take r).inv_short hn (one_mul 1),
    one_mul, drive1_short_empty]
  have e : φ (slope b r) = if r.2 then (b r.1 : ℂ) else 1 := by
    rw [slope]
    split
    · rfl
    · exact map_one _
  rw [e, Osculation.logLine, line, map_one]

lemma extend_drives (t : ι → Dot p)
    (c : Coord ι → K) (b : Pair m → K) (i j : Big n ι m) :
    (drive p n (bigSite m t).z (φ ∘ extend c b))⁻¹.val i j =
      (drive p n (site t).z (φ ∘ c))⁻¹.val (primary i) (primary j) *
      (tensorFamily (invAux p n b)).val (aux i) (aux j) := by
  rw [drive, drive, ← map_inv, ← map_inv, tensorFamily_split]
  apply congrArg (fun M => _ * (tensorFamily M).val (aux i) (aux j))
  funext r
  change (drive1 p n (1 : Dot p).z (1 : Dot p).z (φ 0) (φ (slope b r)))⁻¹ = _
  rw [Dot.z_one, map_zero]
  rfl

lemma seeds {Test Cyc : Type}
    [Fintype Test] [DecidableEq Test] [Fintype Cyc] [DecidableEq Cyc]
    (hn : 1 ≤ n) (y : ι → K) (t : ι → Dot p)
    (hy : ∀ i, (t i).z = y i)
    (a : Cyc → Coord ι → K)
    (s : Test → Osculation.PathTest K (Ix n ι) (Coord ι → K) m) :
    ∃ (c : Test × Cyc → Coord (Slots ι m) → K)
      (h : (seed n (bigSite m t) c).Transverse),
      ∃ P, Fits hn (drive p n (stem y)) a s
        (deRham h.1 (base n (bigSite m t) (Test × Cyc))) P := by
  let c (tc : Test × Cyc) :=
    extend (chooseRay a (s tc.1) tc.2) (s tc.1).b
  have h := seed_trans n (bigSite m t) c
  refine ⟨c, h, (fun tc => invAux p n (s tc.1).b), rfl,
    (fun tc => impulse p hn (s tc.1).b), _,
    seed_backward _ _ _ h.1, ?_⟩
  intro tc x y'
  rw [backward_drive t y hy]
  exact extend_drives t _ _ x y'

end

public theorem Generation.of_estimates [ScalarRigidity] : Generation := by
  constructor
  intro ι _ _ K tr y z p t hy hz n m d lt le
  have hn : 1 ≤ n := by omega
  obtain ⟨e,hit⟩ := deRhamMoment_surj ι K le (PolyAction.evalVec d z)
  have force : Osculation.FiniteTests m (fun c => (drive p n (stem y) c).val)
      deg (C ∘ e) (target m le y z) :=
    Osculation.finiteTests_momentJet lt le y z tr (safe t y hy) e hit
  obtain ⟨D⟩ := force.exists_diagram
  obtain ⟨S, sn, hc⟩ := cyclic t y hy n
  have : Nonempty (↥S) := sn.to_subtype
  classical
  obtain ⟨c,h,fits⟩ := seeds hn y t hy (fun i : S => i.val) D.screen
  exact assemble t hn le y z hz e hit hc D h ⟨c,rfl⟩ fits

end OAI.NumberTheory.Transcendence.Schanuel.Flags
