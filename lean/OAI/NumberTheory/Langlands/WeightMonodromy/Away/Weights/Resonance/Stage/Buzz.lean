module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Resonance.Stage
import OAI.NumberTheory.Langlands.SplitFinite
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Resonance.Stage.Chords
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Resonance.Stage.Transition
import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.PanelAction

/-!
# Mobile echoes give impossible readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Resonance.Stage

set_option autoImplicit false

open Real Meter RankMotion Registers

variable {k : ℕ} {Y : Type}
    {A D : Ac.{0}} [Abel A] [Measured A] [Abel D] [Measured D] [LengthComplete D]

variable {n d : ℕ} {P : Panel (Ω k Y) A D} {obj : A}

variable {V : BandID n d → Type} [∀ b, Fintype (V b)] {c : Chart obj V}
    {B : ℝ}

omit [Measured A] in
private lemma cover (b : BandID n d) {S : Finset (Sigma V)} (hs : ∀ v, ⟨b,v⟩ ∈ S) :
    S.sup (blocks c) = ⊤ :=
  top_unique ((c b).sup_block.ge.trans (Finset.sup_le fun v _ =>
    Finset.le_sup (f := blocks c) (hs v)))

variable [AddCommGroup Y] (t : Sigma V → Y → ZMod k)

private abbrev Light (P : Panel (Ω k Y) A D) (c : Chart obj V)
    (B : ℝ) (m : ℕ) (f : (Sigma V → Y) → Score2 (Sb (P.J obj))) :=
  Mobile (panelAction P obj (shear k)) (blocks c) 0 B m (fun s => (f s).toScore)

private lemma dark (hb : 0 ≤ B) : Light P c B 0 (fun _ => 0) := by
  apply Mobile.leaf
  · exact fun _ => ⟨Score.constant_mono (neg_nonpos.mpr hb), Score.constant_mono hb⟩
  · intro r
    change Readable _ _ _ (fun _ => (Score.constant 0).ge r)
    rw [Score.ge_constant]
    split
    · exact Or.inl (fun _ => rfl)
    · exact Or.inr (.inl (fun _ => rfl))

private lemma lit_path (i) (l) (x : Score2 (Sb (P.J obj))) (seed : Light P c B 0 (fun _ => x)) :
    Light P c B (List.length l) (fun s => route (jaw P c t s i) x l) := by
  classical
  induction l with
  | nil => exact seed
  | cons j l ih =>
    apply Mobile.move (e := fun s => jaw P c t s i j) ih _ (fun s r => turn_ge ..)
    let S := Finset.univ.image (Sigma.mk (i,j) : V (i,j) → Sigma V)
    have cov : S.sup (blocks c) = ⊤ :=
      cover (i,j) (fun v => Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
    refine Route.gates (fun v y => shift (amount (t v) y)) cov
      (fun _ _ _ _ => (activate ..).symm) ?_
    intro s a ha x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
    rw [blocks, P.exactJ.sub_block] at hx
    exact P.splitGate_apply _ (fun v => move t s ⟨(i,j),v⟩) v hx

private lemma lit_tail (hb : 0 ≤ B)
    {r : (Sigma V → Y) → Fin n → Score2 (Sb (P.J obj))}
    (hr : ∀ i, Light P c B (d+1) (fun s => r s i)) (i : Fin (n+1)) :
    Light P c B (d+1+n) (fun s => tail (r s) i) := by
  suffices Light P c B (d+1+(n-i)) (fun s => tail (r s) i) from Mobile.mono this (by omega)
  induction i using Fin.reverseInduction with
  | last =>
    simp_rw [Meter.last]
    exact Mobile.mono (dark hb) (by omega)
  | cast i ih =>
    simp_rw [Meter.step]
    rw [show d+1+(n-i.castSucc) = d+1+(n-i.succ)+1 by rw [Fin.val_castSucc, Fin.val_succ]; omega]
    exact Mobile.add (Mobile.mono (hr i) (by omega)) ih

variable [Panel.BookAPI]

private lemma seed (hb : 0 ≤ B) (i : Fin n) {z : BookPoint (Ω k Y)}
    (hz : ∀ h, z.comap (shear k h) = z) :
    Light P c B 0 (fun _ => cap B (P.book obj z)) := by
  refine Mobile.leaf (fun _ => cap_range _ hb) (fun a => ?_)
  simp only [ge_cap]
  split_ifs
  · exact Or.inl fun _ => rfl
  · rw [P.ge_book]
    exact Readable.slice P obj (cover (i,0) (fun _ => Finset.mem_univ _)) hz _
  · exact Or.inr (.inl (fun _ => rfl))

variable {t} {ρ ε : ℝ} [NeZero k] [Finite Y] [Panel.SplitAPI]

lemma clash (H : Stage n d B ρ ε P obj) {run}
    (vert : Vertical ε c run) : ¬ Echo t c ε run := by
  rintro ⟨μ,mild,aud⟩
  refine Meter.impossible H.hn (fun s hs => H.start_signal (c := c) (mild s hs)) ?_
  intro i
  obtain ⟨ν,η,hη,close,low⟩ := aud i
  obtain ⟨δ,hδ,mobile⟩ := H.mobile
  let x := cap B (unit P obj)
  let r s i := route (jaw P c t s i) x (List.finRange _)
  have lx : Light P c B 0 (fun _ => x) := seed H.cutoff.le i X_shear
  have lr j : Light P c B (d+1) (fun s => r s j) := by
    simpa using lit_path t j (List.finRange _) x lx
  have dr s j : dist (row P c t s j) (r s j) ≤ fuzz n :=
    (route_dist ..).le.trans (H.unit_cap.trans H.fuzz)
  have test {m} {f g : (Sigma V → Y) → Score2 (Sb (P.J obj))}
      (lg : Light P c B m g) (hm : m ≤ d+1+n)
      (df : ∀ s, dist (f s) (g s) ≤ fuzz n) (hf : ∀ s, dist (f s) 0 ≤ 2) :
      testPair μ ν f (fun s => tail (row P c t s) i.succ) (1/64) := by
    refine Meter.transfer _ (fun _ => H.row_norm) dr df hf ?_
    have z : len D (P.J obj) = 1 := (P.len_J obj).trans H.norm
    have ok : |(0:ℝ)| ≤ δ * len D (P.J obj) := by simpa [z] using H.eps.le.trans hδ
    unfold testPair
    simp_rw [Score2.pairing_eq]
    exact (mobile rfl close (hη.trans hδ) ok (Mobile.mono lg hm)
      (lit_tail H.cutoff.le lr i.succ)).trans (by rw [z,mul_one])
  apply audible_bound (ν := ν)
  · apply test (lr i) (by omega) (fun s => dr s i)
    intro s
    rw [H.row_norm]
    norm_num
  · apply test lx (by omega) (fun _ => H.unit_cap.trans H.fuzz)
    intro s
    rw [H.unit_norm]
    norm_num
  · exact test (seed H.cutoff.le i J_shear) (by omega)
      (fun _ => H.joint_cap.trans H.fuzz) (fun _ => H.joint_norm)
  · exact fun s h => H.low vert i (low s h)

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Resonance.Stage
