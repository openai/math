module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Optics
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Net

/-!
# One palette for an entire macroband

Balance actual tuples instead of the underlying orbit tuples.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal

open Real Matrix
open scoped Matrix.Norms.Elementwise

section Columns

variable {r : ℕ}

private abbrev Rows (r : ℕ) := Fin r → Fin r → ℝ

private def bas (v : Rows r) : Tile.Axis r → Fin r → ℝ :=
  fun j => Option.elim j 0 v

private def Dual (v w : Rows r) : Prop :=
  ∀ i j, w i ⬝ᵥ v j = if i = j then 1 else 0

private lemma det_columns {v w : Rows r} (h : Dual v w) :
    (columns (bas v)).det ≠ 0 := by
  unfold Dual at h
  let side : Fin r → ℝ := -(∑ i, w i)
  let X : Square r := .of fun i j =>
    Option.elim i (Option.elim j 1 side) (fun l => Option.elim j 0 (w l))
  have hside (j : Fin r) : side ⬝ᵥ v j = -1 := by
    unfold side; simp [sum_dotProduct,h]
  have hprod (i j : Tile.Axis r) :
      (X * columns (bas v)) i j = X i none + (fun k => X i (some k)) ⬝ᵥ bas v j := by
    rw [Matrix.mul_apply, Fintype.sum_option]
    change X i none * 1 + _ = _
    rw [mul_one]
    rfl
  have he : X * columns (bas v) = 1 := by
    ext i j; rw [hprod, Matrix.one_apply]
    cases i <;> cases j <;> simp [bas,X,hside,h]
  intro hz
  have := congrArg Matrix.det he
  simp [Matrix.det_mul,hz] at this

private lemma compact_frame (D : ℝ) :
    ∃ K : Set (Square r), IsCompact K ∧ (∀ x ∈ K, x.det ≠ 0) ∧
      ∀ v w : Rows r, Dual v w → (∀ i j, |v i j| ≤ D) → (∀ i j, |w i j| ≤ D) →
      columns (bas v) ∈ K := by
  let Box : Set (Rows r) := Set.Icc (fun _ _ => -D) (fun _ _ => D)
  have hb {v : Rows r} (h : ∀ i j, |v i j| ≤ D) : v ∈ Box :=
    ⟨fun i j => (abs_le.mp (h i j)).1, fun i j => (abs_le.mp (h i j)).2⟩
  let T := (Box ×ˢ Box) ∩ {p | Dual p.1 p.2}
  have hc : IsCompact T := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    simp only [Dual,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (by unfold dotProduct; fun_prop) continuous_const

  have cont : Continuous (fun p : Rows r × Rows r => columns (bas p.1)) := by
    refine continuous_matrix fun i j => ?_
    cases i <;> cases j <;>
      simp [columns,Tile.aug,bas]
    all_goals fun_prop
  refine ⟨_, hc.image cont, ?_, fun v w h hv hw => ⟨(v,w), ⟨⟨hb hv,hb hw⟩,h⟩, rfl⟩⟩
  rintro _ ⟨p,hp,rfl⟩
  exact det_columns hp.2

private lemma scale_dual {v w : Rows r} (h : Dual v w) (t : ℝ) :
    Dual (fun i k => exp t * v i k) (fun i k => exp (-t) * w i k) := by
  intro i j
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

end Columns

section Rotation

variable {M : Mission}

private def rotations (L : Stage M) : Axis M → L.K.G :=
  fun j => Option.elim j 1 L.root

private lemma rot_mem {L : Stage M} {P : ℝ} (valid : L.Valid P)
    (j : Axis M) : rotations L j ∈ L.D.H := by
  cases j
  · exact L.D.H.one_mem
  · exact valid.root_mem _

private lemma visible {d : ℕ} {K : Set (Square M.r)}
    (covers : ∀ v w : Rows M.r, Dual v w →
      (∀ i j, |v i j| ≤ exp d * M.C) →
      (∀ i j, |w i j| ≤ exp d * M.C) → columns (bas v) ∈ K)
    {δ P : ℝ} (close : exp (M.offset d + d - P) ≤ δ)
    {L : Stage M} (valid : L.Valid P)
    {b c : Band} (gb : b.Good) (gc : c.Good) (within : c.Within b)
    {s : Side} {z : L.K.Z} {i : Axis M → L.pane s c} (hz : z.2 ∈ L.D.H)
    (thick : ∀ j, ((L.pix s c).shape (i j)).thick (z * (1,rotations L j)) ≠ 0) :
    balanced (Stage.tune s d * b.t) (fun j => way L d s c j.isSome (i j))
      ∈ Metric.cthickening δ K := by
  have th := thick none
  rw [show rotations L none = 1 from rfl, show ((1,1) : L.K.Z) = 1 from rfl, mul_one] at th
  obtain ⟨lo,up⟩ := (valid.mem_support gc th).1
  let t := Stage.tune s d * b.t
  let g (x : ℝ) := Stage.tune s d * x - t

  have span {x : ℝ} (h : c.t ≤ x) (h' : x ≤ z.1.toAdd) : |g x| ≤ d := by
    unfold g t
    rw [← mul_sub, abs_mul, Stage.abs_tune]
    exact mul_le_of_le_one_right (by positivity)
      (abs_le.mpr (by constructor <;> linarith [gb.ws,within.left,within.right]))
  let v (i : Fin M.r) := L.v (z.2 * L.root i)
  obtain ⟨w, hw, pair⟩ := valid.spans _ hz
  let v' : Rows M.r := fun i j => exp (g z.1.toAdd) * v i j
  have bounded {a x : ℝ} (ha : a ≤ d) (hx : |x| ≤ M.C) :
      |exp a * x| ≤ exp d * M.C := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr ha) hx (abs_nonneg _) (Real.exp_pos _).le
  have target : columns (bas v') ∈ K := by
    have dual : Dual v w := pair
    have gap := abs_le.mp (span lo.le le_rfl)
    refine covers _ _ (scale_dual dual _) (fun i j => bounded gap.2 ?_)
      (fun i j => bounded (neg_le.mp gap.1) (hw i j))
    exact valid.bounds _ (L.D.H.mul_mem hz (valid.root_mem i)) j
  refine Metric.mem_cthickening_of_dist_le _ _ _ _ target ?_
  rw [dist_eq_norm,Matrix.norm_le_iff ((Real.exp_pos _).le.trans close)]

  have nn : 0 ≤ δ := (Real.exp_pos _).le.trans close
  rintro (_|k) j
  · change ‖(1:ℝ)-1‖ ≤ _
    simpa using nn
  rcases j with (_|j)
  · change ‖exp (-t) * 0 - 0‖ ≤ _
    simpa using nn
  change ‖exp (-t) * L.dir s c d (i j) k - v' j k‖ ≤ _
  have he : v' j k = exp (-t) * L.ray s d (z * (1,rotations L j)) k := by
    simp only [v', v, g, Stage.ray, Prod.snd_mul, Prod.fst_mul, mul_one]
    rw [← mul_assoc, ← Real.exp_add, add_comm, sub_eq_add_neg]; rfl
  rw [he, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine ((mul_le_mul_of_nonneg_left (valid.dir_err d gc (thick j) k) (Real.exp_pos _).le).trans
    ?_).trans close
  rw [← Real.exp_add,Real.exp_le_exp]
  have le := (abs_le.mp (span le_rfl lo.le)).2
  unfold g at le
  linarith

end Rotation

public section

variable {M : Mission}

section

variable {S : Sheet M} {V A : Alphabet}

structure Specs {s : Side} (a : Setup S V A) {L : Stage M}
    (Tex : Texture L.toMill a.D s (Axis M)) (pal : Palette a.D s (Axis M))
    (P₀ C J : ℝ) (l n r : ℕ) (b : Band) : Prop where
  works {P} : P₀ ≤ P → L.Valid P → b.Good →
    ∀ {c : Band}, c.Good → c.Within b → pal.Calibrates Tex c
  cost : pal.error = C * (J + log r + n / √(r:ℝ))
  rear : log (Nat.card pal.panel.rear) = n * ((M.r+1) * log r)
  colors : Nat.card pal.colors = ((l*r)^(M.r+1))^(M.r+1)

end

structure Plate (M : Mission) (d : ℕ) (P₀ C D : ℝ) (l : ℕ) : Prop where
  pos : 0 < C
  large : 1 ≤ D
  choose {S : Sheet M} {V A : Alphabet}
    (a : Setup S V A) (L : Stage M) (b : Band) (r : ℕ) [NeZero r] :
    let J := D + d * |b.t|
    (∃ pal, Specs a (a.lowTex L d) pal P₀ C J l S.c r b) ∧
    (∃ pal, Specs a (a.highTex L d) pal P₀ C J l S.f r b)

theorem exists_plate [Tile.FrameAPI] (M : Mission) (d : ℕ) :
    ∃ P₀ C D l, Plate M d P₀ C D l := by
  obtain ⟨C,hC,straight⟩ := Tile.FrameAPI.straightening M.r
  obtain ⟨K,hK,hn,covers⟩ := compact_frame (r := M.r) (exp d * M.C)
  obtain ⟨δ,D,l,hδ,hD,hl,net⟩ := palette_of_compact K hK hn
  let P₀ := M.offset d + d - log δ
  refine ⟨P₀,C,D,l,hC,hD,?_⟩
  intro S V A a L b r _ J
  have hr : 0 < r := NeZero.pos _
  let : NeZero (l*r) := ⟨(mul_pos hl hr).ne'⟩
  have hJ : 1 ≤ J := hD.trans (le_add_of_nonneg_right (by positivity))
  have cost (n : ℕ) : 0 ≤ C * (J + log r + n / √(r:ℝ)) := by
    have : 0 ≤ log r := log_nonneg (by exact_mod_cast hr)
    positivity
  let Colors := Axis M → Axis M → Fin (l*r)
  have card : Nat.card Colors = ((l*r)^(M.r+1))^(M.r+1) := by
    simp [Colors, Nat.card_eq_fintype_card, Axis, Tile.Axis]
  have ej (s : Side) : D + |Stage.tune s d * b.t| = J := by
    rw [abs_mul,Stage.abs_tune]
  have close {P : ℝ} (h : P₀ ≤ P) : exp (M.offset d + d - P) ≤ δ := by
    unfold P₀ at h
    rw [← Real.exp_log hδ,Real.exp_le_exp]; linarith

  constructor
  · have hn := net (Stage.tune .low d * b.t) r hr
    rw [ej] at hn
    obtain ⟨G,H,g,find⟩ := hn
    choose E hE using fun c => straight S.c r J hJ (G c) (H c)
      (g c).1 (g c).2.1 (g c).2.2.1 (g c).2.2.2
    refine ⟨{ panel := panel M.r S.c r, colors := Colors, recode := E,
              error := C * (J + log r + S.c / √(r:ℝ)) }, ?_, rfl, rear_size ..,card⟩
    intro P hP valid gb b' gc within
    refine ⟨cost _, rotations L, rot_mem valid, fun z i hz thick => ?_⟩
    obtain ⟨bound,c,near⟩ := find _ (visible covers (close hP) valid gb gc within hz thick)
    exact ⟨c, fun j => low_code a ((hE c j _ (bound j)).1 (near j))⟩
  · have hn := net (Stage.tune .high d * b.t) r hr
    rw [ej] at hn
    obtain ⟨G,H,g,find⟩ := hn
    choose E hE using fun c => straight S.f r J hJ (H c)ᵀ (G c)ᵀ
      (by rw [← transpose_mul,(g c).1,transpose_one])
      (by rw [← transpose_mul,(g c).2.1,transpose_one])
      (fun i j => (g c).2.2.2 j i) (fun i j => (g c).2.2.1 j i)

    refine ⟨{ panel := panel M.r S.f r, colors := Colors, recode := E,
              error := C * (J + log r + S.f / √(r:ℝ)) }, ?_, rfl, rear_size ..,card⟩
    intro P hP valid gb b' gc within
    refine ⟨cost _, rotations L, rot_mem valid, fun z i hz thick => ?_⟩
    obtain ⟨bound,c,near⟩ := find _ (visible covers (close hP) valid gb gc within hz thick)
    refine ⟨c, fun j => high_code a ((hE c j _ (bound j)).2 ?_)⟩
    rw [vecMul_transpose]
    exact near j

end
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
