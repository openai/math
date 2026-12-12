module

public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Moment
public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Arcs
public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Weights

/-!
# Diagrams of filtered spaces

The arithmetic maps determine subspaces and quotients of the initial flags.
Given cyclicity, transversality and the integral diagram, `assemble` applies
`levels` to identify the required steps of the final filtration.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Flags

open Holonomy Specialization Matrix PolyAction PowerSeries

section

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
variable {A : Arc σ} {B : Arc τ}

/-- Active Taylor flag, reported in coordinates of `G` (dormant). -/
@[expose] public def deRham (a : A.Hol) (G : Frame σ ℂ) : Frame σ ℂ⟦X⟧ :=
  inCoords (taylorFrame a) (G.map C)

variable {M N : Matrix τ σ ℂ} {G : Frame σ ℂ} {H : Frame τ ℂ}

lemma dr_strict {a : A.Hol} {b : B.Hol} {mono : Bool}
    (s : Strict mono (taylorFrame a) (taylorFrame b) (M.map C))
    (eq : G.Twist H M = N) :
    Strict mono (deRham a G) (deRham b H) (N.map C) := by
  rw [← eq, Frame.map_twist]
  exact s.coords _ _

lemma dr_center (a : A.Hol) :
    (deRham a G).map constantCoeff = inCoords (A.atPt 0) G := by
  rw [deRham, map_coords, taylorFrame_center]
  apply congrArg (inCoords _)
  exact Frame.ext rfl (Units.ext (Matrix.ext fun _ _ => constantCoeff_C _))

lemma of_square (h : N * G.coor = H.coor * M) : G.Twist H M = N := by
  rw [Frame.Twist, ← h, Matrix.mul_assoc, G.coor_mul_mat, Matrix.mul_one]

lemma epi_twist (eq : G.Twist H M = N)
    (epi : ∃ T : Matrix σ τ ℂ, N * T = 1) :
    ∃ S : Matrix σ τ ℂ, M * S = 1 := by
  obtain ⟨T, hT⟩ := epi
  refine ⟨G.mat * T * H.coor, ?_⟩
  rw [← Frame.untwist H H (M * _), H.twist_mul G, H.twist_untwist, eq,
    hT, Matrix.mul_one, H.mat_mul_coor]

lemma mem_coords {F : Frame σ ℂ} {x : σ → ℂ} {m : ℕ} :
    (inCoords F G).Mem m (G.coor *ᵥ x) ↔ F.Mem m x := by
  rw [coords_mem, mulVec_mulVec, G.mat_mul_coor, one_mulVec]

lemma mem_scale {F : Frame σ ℂ} {x : σ → ℂ} {m : ℕ}
    (h : F.Mem m x) (c : ℂ) : F.Mem m (c • x) := by
  intro i hi
  rw [mulVec_smul, Pi.smul_apply, h i hi, smul_zero]

lemma weighs_of_coor (h : PreservesWeights G.degree G.degree G.coor) : G.SplitsWeights :=
  h.inv

end

variable {p : Pole} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {K : IntermediateField ℚ ℂ}

local notation "τ" => tatePeriod
def tau : ℂˣ := Units.mk0 τ tatePeriod_ne_zero

section
variable (n : ℕ) (s : Holonomy.Site p ι) (D : Type) [Fintype D] [DecidableEq D]

/-- Seed dormant frame. -/
@[expose] public def base : Frame (Ix n ι × D) ℂ where
  degree i := deg i.1
  basis := (glBlockDiagonal fun _ => cmp n s)⁻¹

public lemma base_coor :
    (base n s D).coor = blockDiagonal (fun _ => (cmp n s).val) := rfl

lemma base_weighs : (base n s D).SplitsWeights := by
  apply weighs_of_coor
  intro i j hij
  rw [base_coor, blockDiagonal_apply]
  split
  · exact (gradedScaling_cmp n s).ge hij
  · rfl

public lemma seed_zero (c : D → Coord ι → K) :
    (seed n s c).atPt 0 = base n s D := by
  simp [seed, Arc.atPt, base]

end

section

variable (n m : ℕ) (t : ι → Dot p)

/-- Dormant at both nodes 1 and 2 (repeated twisted paths). -/
def repeated (D : Type) [Fintype D] [DecidableEq D] :
    Frame (Ix n ι × D) ℂ where
  degree i := (m+1) + deg i.1
  basis := (glBlockDiagonal fun _ => tau ^ (m+1) • cmp n (site t))⁻¹

lemma repeated_coor (D : Type) [Fintype D] [DecidableEq D] :
    (repeated n m t D).coor =
      blockDiagonal (fun _ => τ ^ (m+1) • (cmp n (site t)).val) := rfl

lemma repeated_weighs (D : Type) [Fintype D] [DecidableEq D] :
    (repeated n m t D).SplitsWeights := by
  apply weighs_of_coor
  rw [repeated_coor]
  intro i j hij
  dsimp only [repeated] at hij
  rw [blockDiagonal_apply]
  split
  · exact ((gradedScaling_cmp n (site t)).ge.smul _)
      (i := i.1) (j := j.1) (by dsimp only; omega)
  · rfl

end

section

variable (m d : ℕ) (t : ι → Dot p)

/-- Dormant at the final node. -/
def moment : Frame (Mon ι d) ℂ where
  degree i := (m+1) + i.val.degree
  basis := (tau ^ (m+1) • AGL.sym d ⟨tau • 1, (site t).log⟩)⁻¹

lemma moment_coor :
    (moment m d t).coor =
      τ ^ (m+1) • affMat d (τ • 1) (site t).log := rfl

lemma moment_weighs : (moment m d t).SplitsWeights := by
  apply weighs_of_coor
  rw [moment_coor]
  apply ShiftGE.smul
  intro i j hij
  dsimp only [moment] at hij
  by_contra h
  have := degree_le_of_affMat h
  omega

end

variable {n m d : ℕ} (t : ι → Dot p)
variable {Test Cyc J : Type}
variable [Fintype Test] [Fintype Cyc] [Fintype J]
variable [DecidableEq Test] [DecidableEq Cyc] [DecidableEq J]

section
local notation "cast" => Int.castRingHom ℂ
local notation "src" => Src n ι m Test Cyc
local notation "mid" => Mid n ι m Test
local notation "ctr" => Ix n ι × J
local notation "G₀" => base n (bigSite m t) (Test × Cyc)
local notation "G₁" => repeated n m t (Test × Vert m)
local notation "G₂" => repeated n m t J
local notation "G₃" => moment m d t

lemma sent_square (hn : 1 ≤ n) :
    (G₀).Twist G₁ (sender hn) = sender hn := by
  apply of_square
  rw [base_coor, repeated_coor]
  have blank : (cmp1 n (1 : Dot p) 1).val (letter hn) emptyW = 0 :=
    (cmp1_short_empty 1 1 hn).trans (sub_self _)
  unfold Holonomy.cmp
  exact sender_tensorFamily hn (fun _ => gradedScaling_cmp1 _ _ _) (fun _ => blank)

lemma sent [Nonempty Cyc] (hn : 1 ≤ n)
    {A : Arc src} (a : A.Transverse) :
    ∃ (B : Arc mid) (b : B.Transverse),
      A.Surj B ((sender hn).map cast) ∧
      (G₀).Central G₁ ((sender hn).map cast) ∧
      Strict false (deRham a.1 G₀) (deRham b.1 G₁) (sender hn) := by
  obtain ⟨B,b,s,r⟩ := quotient_arc (m := mid) a (sender_epi hn)
  refine ⟨B,b,?_⟩
  rw [map_sender]
  refine ⟨s, ?_, ?_⟩
  · rw [Frame.Central, sent_square]
    exact sender_pure hn
  have h := dr_strict r (sent_square t hn)
  rwa [map_sender] at h

lemma relayed (U : Matrix (Test × Vert m) J ℤ)
    (mono : ∃ T : Matrix J (Test × Vert m) ℤ, T * U = 1)
    {B : Arc mid} (b : B.Transverse) :
    ∃ (L : Arc (ctr)) (l : L.Transverse),
      L.Inj B ((relay ℤ (Ix n ι) U).map cast) ∧
      (G₂).Central G₁ ((relay ℤ (Ix n ι) U).map cast) ∧
      Strict true (deRham l.1 G₂) (deRham b.1 G₁) (relay _ (Ix n ι) U) := by
  have eq : (G₂).Twist G₁ (relay ℂ (Ix n ι) U) = relay ℂ (Ix n ι) U := by
    apply of_square
    rw [repeated_coor, repeated_coor, relay_block]
  obtain ⟨L,l,s,r⟩ := restrict_arc b (relay_mono ℂ (Ix n ι) U mono)
  refine ⟨L,l,?_⟩
  rw [map_relay]
  refine ⟨s, ?_, ?_⟩
  · rw [Frame.Central, eq]
    exact relay_pure _ _ U (fun i => (m+1) + deg i)
  have h := dr_strict r eq
  rwa [map_relay] at h

lemma read_square (j : J) (hd : d ≤ n) :
    (G₂).Twist G₃ ((readout j (bettiMoment ι hd)).map cast) =
      readout j (deRhamMoment ι ℂ hd) := by
  apply of_square
  rw [repeated_coor, moment_coor, map_readout]
  apply readout_block
  rw [Matrix.mul_smul, deRhamMoment_cmp, Matrix.smul_mul]

lemma read_final (j : J) (hd : d ≤ n)
    {L : Arc (ctr)} (l : L.Hol) :
    ∃ Z : Frame (Mon ι d) ℂ,
      (L.atPt 0).Surj Z ((readout j (bettiMoment ι hd)).map cast) ∧
      (G₂).Central G₃ ((readout j (bettiMoment ι hd)).map cast) ∧
      ((deRham l G₂).map constantCoeff).Surj (inCoords Z G₃)
        (readout j (deRhamMoment ι ℂ hd)) := by
  have eq := read_square (m := m) t j hd
  obtain ⟨T,hT,_⟩ := deRhamMoment_section ι ℂ hd
  obtain ⟨Z,s⟩ := exists_surj (epi_twist eq (readout_epi j ⟨T,hT⟩)) (L.atPt 0)
  refine ⟨Z, s, ?_, ?_⟩
  · rw [Frame.Central, eq]
    apply readout_pure (d := fun i => (m+1) + deg i)
    intro i w ne
    apply homog_deRhamMoment
    dsimp only [moment] at ne
    simpa only [Nat.cast_add, add_sub_add_left_eq_sub] using ne
  rw [dr_center, ← eq]
  exact surj_coords _ _ s

end

section

variable [Nonempty Test] [Nonempty Cyc] [Nonempty J]

def diagram (hn : 1 ≤ n) (hd : d ≤ n)
    (U : Matrix (Test × Vert m) J ℤ) (j : J)
    (A : Arc (Src n ι m Test Cyc)) (B : Arc (Mid n ι m Test))
    (L : Arc (Ix n ι × J)) (Z : Frame (Mon ι d) ℂ) :
    Diagram ι n m d where
  D := Test × Cyc
  I := Mid n ι m Test
  J := Ix n ι × J
  F₀ := A
  F₁ := B
  F₂ := L
  F₃ := Z
  G₀ := base n (bigSite m t) (Test × Cyc)
  G₁ := repeated n m t (Test × Vert m)
  G₂ := repeated n m t J
  G₃ := moment m d t
  X := sender hn
  Y := relay ℤ (Ix n ι) U
  Z := readout j (bettiMoment ι hd)

lemma arithmetic (hn : 1 ≤ n) (hd : d ≤ n)
    (U : Matrix (Test × Vert m) J ℤ) (j : J)
    (A : Arc (Src n ι m Test Cyc)) (B : Arc (Mid n ι m Test))
    (L : Arc (Ix n ι × J)) (Z : Frame (Mon ι d) ℂ) :
    (diagram t hn hd U j A B L Z).Arithmetic := by
  intro _ _ R _ x f M take blank eq
  dsimp only [Diagram.Links, diagram]
  let g := tensorFamily (fun i => f (.inl i))
  let T := x ^ (m+1) • g
  have val : T.val = (x : R) ^ (m+1) • g.val := rfl
  refine ⟨glBlockDiagonal (fun _ => T), glBlockDiagonal (fun _ => T), ?_, ?_, ?_⟩
  · rw [glBlockDiagonal_val, val, map_sender]
    exact (sender_tensorFamily hn (fun _ => take _) blank).symm
  · rw [glBlockDiagonal_val, glBlockDiagonal_val, map_relay, relay_block]
  rw [glBlockDiagonal_val, map_readout]
  symm
  apply readout_block
  rw [val, Matrix.mul_smul, Matrix.smul_mul, eq]

end

section

variable (m) (hd : d ≤ n) (y z : ι → K)

/-- Desired condition after projecting a vector in path space. -/
@[expose] public def target (v : Ix n ι → ℂ) : Prop :=
  deRhamMoment ι ℂ hd *ᵥ v ∈ Groups.vecSpan (algebraMap K ℂ) (JetBound.jet d y z m)

omit [Fintype ι] [DecidableEq ι] in
lemma log_site (hz : ∀ i, (t i).log = z i) :
    (site t).log = algebraMap K ℂ ∘ z := by
  ext i
  simp only [Holonomy.Site.log, site, stem_tgt, stem_src, hz, Dot.log_one, sub_zero]
  rfl

variable {m t hd y z} {Z : Frame (Mon ι d) ℂ}

lemma eval_hit (e : Ix n ι → K)
    (hit : deRhamMoment ι K hd *ᵥ e = evalVec d z) :
    deRhamMoment ι ℂ hd *ᵥ Osculation.constant (Osculation.lift ∘ (C ∘ e)) =
      evalVec d (algebraMap K ℂ ∘ z) := by
  have h : Osculation.constant (Osculation.lift ∘ (C ∘ e)) = algebraMap K ℂ ∘ e := by
    funext i
    simp [Osculation.constant, Osculation.lift]
  rw [h, ← map_deRhamMoment (algebraMap K ℂ)]
  funext i
  rw [← RingHom.map_mulVec, hit, map_evalVec]
  rfl

lemma top_final (hz : ∀ i, (t i).log = z i)
    (h : (inCoords Z (moment m d t)).Mem 0 (evalVec d (algebraMap K ℂ ∘ z))) :
    Z.Mem 0 (evalVec d 0) := by
  rw [← mem_coords (G := moment m d t), moment_coor, smul_mulVec,
    affMat_mulVec_evalVec, mulVec_zero, zero_add, log_site t z hz]
  exact mem_scale h _

lemma contain_final (hz : ∀ i, (t i).log = z i)
    (h : ∀ w, (inCoords Z (moment m d t)).Mem m w →
      ∃ x, target m hd y z x ∧ deRhamMoment ι ℂ hd *ᵥ x = w)
    (v : Mon ι d → ℂ) (hv : Z.Mem m v) :
    affMat d (τ • 1) (algebraMap K ℂ ∘ z) *ᵥ v ∈
      Groups.vecSpan (algebraMap K ℂ) (JetBound.jet d y z m) := by
  rw [← mem_coords (G := moment m d t), moment_coor, smul_mulVec,
    log_site t z hz] at hv
  obtain ⟨x,hx,eq⟩ := h _ (mem_unscale (pow_ne_zero _ tatePeriod_ne_zero) hv)
  rw [← eq]
  exact hx

end

/-- Assemble an arithmetic generation diagram.

`H` is main-word transport for index set `α`; `cyclic` is spanning;
`D` encodes operator forcing; `fits` is the hypothesis on the chosen
transverse seed arc family. -/
public theorem assemble [Nonempty Cyc]
    (hn : 1 ≤ n) (hd : d ≤ n) (y z : ι → K)
    (hz : ∀ i, (t i).log = z i)
    (e : Ix n ι → K) (hit : deRhamMoment ι K hd *ᵥ e = evalVec d z)
    {α : Type} {H : α → GL (Ix n ι) K⟦X⟧}
    {r : Cyc → α} (cyclic : Cyclic H r)
    (D : Osculation.IntegralDiagram m (fun i => (H i).val) deg (C ∘ e) (target m hd y z))
    {A : Arc (Src n ι m D.Slot Cyc)} (a : A.Transverse)
    (seeded : ∃ c : D.Slot × Cyc → Coord (Slots ι m) → K,
      A = seed n (bigSite m t) c)
    (fits : ∃ P, Fits hn H r D.screen
      (deRham a.1 (base n (bigSite m t) (D.Slot × Cyc))) P) :
    ∃ S : Diagram ι n m d, Generated y z t S := by
  obtain ⟨B,b,act1,cent1,h₁⟩ := sent t hn a
  obtain ⟨L,l,act2,cent2,h₂⟩ := relayed t D.M D.split_matrix b
  obtain ⟨Z,act3,cent3,h₃⟩ := read_final (m := m) t D.mark hd l.1
  obtain ⟨P,f⟩ := fits
  obtain ⟨top, low⟩ := levels cyclic D f h₁ h₂ h₃
  rw [eval_hit e hit] at top
  have center : base n (bigSite m t) (D.Slot × Cyc) = A.atPt 0 := by
    obtain ⟨c,eq⟩ := seeded
    rw [eq, seed_zero]
  exact ⟨diagram t hn hd D.M D.mark A B L Z,
    ⟨a, b, l, act1, act2, act3, base_weighs ..,
     repeated_weighs .., repeated_weighs .., moment_weighs ..,
     cent1, cent2, cent3⟩,
    arithmetic t hn hd D.M D.mark A B L Z, seeded, center, rfl,
    top_final hz top, contain_final hz low⟩

end OAI.NumberTheory.Transcendence.Schanuel.Flags
