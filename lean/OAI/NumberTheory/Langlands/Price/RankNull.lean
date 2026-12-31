module

public import OAI.NumberTheory.Langlands.RankBand
public import OAI.NumberTheory.Langlands.Price.RCost
public import OAI.NumberTheory.Langlands.Price.Complete

/-!
# Vanishing through bounded phases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology

variable {C E : TriCat.{0}} {P : Price C} {Q : Price E} {F : C ⥤ E}
variable {ι : Type*} {l : Filter ι} {X Y Z : ι → C}

lemma rankNull_of_mass (h : Tendsto (fun i => P.mass (X i)) l (𝓝 0)) :
    P.RankNull l X :=
  fun _ => squeeze_zero (fun _ => P.r_nonneg ..) (fun _ => P.r_le_mass ..) h

lemma RankNull.cut (hy : P.RankNull l Y) {p : ι → ℝ}
    (h : ∀ i, P.IsCut (p i) (X i) (Y i) (Z i)) :
    P.RankNull l X ∧ P.RankNull l Z := by
  constructor <;> intro a
  · refine squeeze_zero (fun _ => P.r_nonneg ..) (fun i => ?_) (hy a)
    rw [P.r_split a (h i)]
    exact le_add_of_nonneg_right (P.r_nonneg ..)
  · refine squeeze_zero (fun _ => P.r_nonneg ..) (fun i => ?_) (hy a)
    rw [P.r_split a (h i)]
    exact le_add_of_nonneg_left (P.r_nonneg ..)

lemma RankNull.mass (h : P.RankNull l X) (hb : P.Bounded X) :
    Tendsto (fun i => P.mass (X i)) l (𝓝 0) := by
  obtain ⟨a,b,k⟩ := hb
  obtain ⟨n,w⟩ := exists_nat_gt ((b-a)*2)
  induction n generalizing a X with
  | zero =>
    have e (i) := P.isZero (k i).1 (P.low_mono (k i).2 (by push_cast at w; linarith))
    exact tendsto_const_nhds.congr (fun i => (P.mass_of_isZero (e i)).symm)
  | succ n ih =>
    let c (i) := P.cut (a+1/2) (X i)
    have hic (i) := ((c i).ioc (k i)).1
    have lo (i) : P.Icc (a-1/4+1/4) (a-1/4+1-1/4) (P.lower (a+1/2) (X i)) := by
      rw [sub_add_cancel, show a-1/4+1-1/4 = a+1/2 by ring]
      exact ⟨P.high_ge ((c i).ioc (k i)).2.1,(c i).low⟩
    have small : Tendsto (fun i => P.mass (P.lower (a+1/2) (X i))) l (𝓝 0) := by
      refine squeeze_zero (fun _ => P.mass_nonneg _)
        (fun i => P.mass_le_r_margin (δ := 1/4) (by norm_num) (by norm_num) (lo i)) ?_
      simpa only [mul_zero] using ((h.cut c).2 (a-1/4)).const_mul (1/4)⁻¹
    have big := ih (h.cut c).1 _ hic (by push_cast at w; linarith)
    simpa only [← P.mass_split (c _), add_zero] using big.add small

lemma RankNull.piece (h : P.RankNull l X) (a b : ℝ) :
    Tendsto (fun i => P.mass (P.piece a b (X i))) l (𝓝 0) := by
  apply RankNull.mass _ ⟨a,b,fun i => P.piece_ioc ..⟩
  exact ((h.cut (fun _ => P.cut a _)).1.cut (fun _ => P.cut b _)).2

lemma r_map_piece (hf : TriCat.Exact F) {d K : ℝ} (s : P.Sends Q F d)
    (bnd : ∀ T, Q.mass (F.obj T) ≤ K * P.mass T)
    {a b p : ℝ} (ha : a ≤ p-d) (hb : p+1+d ≤ b) (T : C) :
    Q.r p (F.obj T) ≤ K * P.mass (P.piece a b T) := by
  have w := Q.r_triangle p ((P.cut a T).ext.map hf)
  rw [Q.r_low (Q.low_mono (s.low (P.cut a T).low) (by linarith : a + d ≤ p)),add_zero] at w
  let c := P.cut b (P.upper a T)
  refine w.trans ((Q.r_triangle p (c.ext.map hf)).trans ?_)
  rw [Q.r_ge ((s.ge (P.high_ge c.high)).weaken (by linarith : p+1 ≤ b-d)), zero_add]
  exact (Q.r_le_mass ..).trans (bnd (P.piece a b T))

lemma r_le_piece (P : Price C) {a b p : ℝ} (ha : a ≤ p) (hb : p+1 ≤ b) (T : C) :
    P.r p T ≤ P.mass (P.piece a b T) := by
  simpa using r_map_piece C.exact_id (Display.refl P).sends (K := 1) (by simp)
    (p := p) (a := a) (b := b) (by simpa) (by simpa) T

lemma RankNull.map (h : P.RankNull l X) (hf : TriCat.Exact F) (k : P.MapBounded Q F) :
    Q.RankNull l (fun i => F.obj (X i)) := by
  obtain ⟨d,s⟩ := k.phase
  obtain ⟨K,b⟩ := k.mass
  intro p
  refine squeeze_zero (fun _ => Q.r_nonneg ..) (fun _ => r_map_piece hf s b le_rfl le_rfl _) ?_
  simpa only [mul_zero] using (h.piece (p-d) (p+1+d)).const_mul K

lemma RankNull.ext (hx : P.RankNull l X) (hz : P.RankNull l Z)
    (t : ∀ i, C.ext (X i) (Y i) (Z i)) : P.RankNull l Y := by
  intro p
  exact squeeze_zero (fun _ => P.r_nonneg ..) (fun i => P.r_triangle p (t i))
    (by simpa using (hx p).add (hz p))

lemma rankNull_susp (s : ∀ i, C.susp (X i) (Y i)) :
    P.RankNull l Y ↔ P.RankNull l X := by
  constructor
  · intro h p
    simpa only [P.r_susp (s _)] using h (p+1)
  · intro h p
    rw [← sub_add_cancel p 1]
    simpa only [P.r_susp (s _)] using h (p-1)

variable {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}

lemma vanishingErrors_iff (t : ∀ i, C.tri (f i) (g i)) :
    P.VanishingErrors l f ↔ P.RankNull l Z := by
  unfold VanishingErrors
  simp only [P.rcost_eq _ (t _)]
  rfl

namespace VanishingErrors

lemma map (h : P.VanishingErrors l f) (hf : TriCat.Exact F) (k : P.MapBounded Q F) :
    Q.VanishingErrors l (fun i => F.map (f i)) := by
  choose T u t using fun i => C.cone (f i)
  exact (vanishingErrors_iff (fun i => hf (t i))).mpr (((vanishingErrors_iff t).mp h).map hf k)

lemma comp (h : P.VanishingErrors l f) (k : P.VanishingErrors l g) :
    P.VanishingErrors l (fun i => f i ≫ g i) := by
  intro p
  exact squeeze_zero (fun _ => P.rcost_nonneg ..) (fun _ => P.rcost_comp_le ..)
    (by simpa using (h p).add (k p))

lemma left (h : P.VanishingErrors l (fun i => f i ≫ g i)) (k : P.VanishingErrors l g) :
    P.VanishingErrors l f := by
  intro p
  exact squeeze_zero (fun _ => P.rcost_nonneg ..) (fun i => P.rcost_left_le _ _ (g i))
    (by simpa using (h p).add (k (p+1)))

lemma right (h : P.VanishingErrors l (fun i => f i ≫ g i)) (k : P.VanishingErrors l f) :
    P.VanishingErrors l g := by
  intro p
  exact squeeze_zero (fun _ => P.rcost_nonneg ..) (fun i => P.rcost_right_le _ (f i) _)
    (by simpa using (k (p-1)).add (h p))

end VanishingErrors

end OAI.NumberTheory.Langlands.Price
