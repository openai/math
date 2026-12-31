module

public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.NumberTheory.Langlands.Price.SeqDefs
import OAI.NumberTheory.Langlands.Price.SRCCut
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Profile predicting a cut
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory DG

open Filter Topology

variable {D : DGCat.{0}} [Stable D] (P : Price D.triCat) (p : ℝ)
variable {K Y A B : Diag seq D}

/-- An arrow whose limit is the upper cut, by profile tests. -/
structure Predict (f : K ⟶ Y) : Prop where
  strong : P.StrongSeq K
  high ⦃T⦄ (b : Y ⟶ T) (hb : P.SRC b) (i : ℕ) (q : ℝ) :
    Tendsto (fun n : ℕ => P.r q (K.ob n)) atTop (𝓝 (P.r q (P.upper p (T.ob i))))
  low (q : ℝ) (hq : p < q) :
    Tendsto (fun n : ℕ => P.rcost q (atV f n)) atTop (𝓝 0)

variable {P p} {f : K ⟶ Y}

lemma Predict.iso (h : Predict P p f) (dc : P.DirectComplete)
    {K' Y' : Diag seq D} {f' : K' ⟶ Y'} (u : K ≅ K') (v : Y ≅ Y')
    (eq : ∀ n, atV f n ≫ atV v.hom n = atV u.hom n ≫ atV f' n) : Predict P p f' where
  strong := (P.stable_strongSeq dc).via_iso u h.strong
  high _ b hb i q := by
    have b' := Price.SRC.iso (f' := v.hom ≫ b) hb v.symm (Iso.refl _) (by simp)
    exact (h.high _ b' i q).congr (fun n => P.r_iso q (asIso (atV u.hom n)))
  low q hq := (h.low q hq).congr fun n => (P.rcost_square q (eq n)).symm

lemma Predict.cut (h : Predict P p f)
    {Z U V W : Diag seq D} {g : Y ⟶ Z} (t : (seq ⤇ D).triCat.tri f g)
    {a : K ⟶ U} {b : Y ⟶ V} {c : Z ⟶ W} (ha : P.SRC a) (hb : P.SRC b) (hc : P.SRC c)
    (i : ℕ) (s : D.triCat.ext (U.ob i) (V.ob i) (W.ob i)) :
    P.High p (U.ob i) ∧ P.Low p (W.ob i) := by
  have lo : P.Low p (W.ob i) := by
    refine P.low_iff_r.mpr (fun q hq => tendsto_nhds_unique (hc.r q i)
      ((h.low q hq).congr fun n => P.rcost_eq q (t.vertex n)))
  refine ⟨?_,lo⟩
  obtain ⟨_,s,l⟩ := (P.cut p _).ext.assoc s
  have t : P.IsCut p _ _ _ :=
    ⟨P.upper_high .., P.low_ext l (P.lower_low ..) lo, s⟩
  have r : P.mass (U.ob i) = P.mass (P.upper p (U.ob i)) := by
    apply P.mass_eq_of_r_eq
    intro q
    exact (tendsto_nhds_unique (ha.r q i) (h.high b hb i q)).trans
      (P.r_iso q ((P.cut ..).iso t).1.some)
  rw [P.mass_upper] at r
  exact (P.cut p _).high_iff.mpr (P.mass_eq_zero_iff.mp (by linarith))

lemma predict (dc : P.DirectComplete) (hy : P.StrongSeq Y)
    {θ : ℕ → ℝ} (ht : Tendsto θ atTop (𝓝 p)) (hp : ∀ i, p ≤ θ i)
    {Z : Diag seq D} {g : Y ⟶ Z} (t : (seq ⤇ D).triCat.tri f g)
    (cuts : ∀ i, P.High (θ i) (K.ob i) ∧ P.Low (θ i) (Z.ob i)) :
    Predict P p f where
  strong := by
    obtain ⟨_,_,b⟩ := hy.exists_src dc
    obtain ⟨_,_,_,_,_,_,a,_⟩ := b.cut dc ht hp t cuts
    exact a.strong
  high T b hb i q := by
    obtain ⟨_,_,_,_,_,_,a,_,_,_,t,h⟩ := hb.cut dc ht hp t cuts
    rw [P.r_iso q ((P.cut ..).iso ⟨(h i).1,(h i).2,(t.vertex i).ext⟩).1.some]
    exact a.r q i
  low q hq := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (gt_mem_nhds hq)] with i hi
    exact ((P.rcost_eq q (t.vertex i)).trans (P.low_iff_r.mp (cuts i).2 q hi)).symm

-- Comparison through a display.
variable {C : TriCat.{0}} {Q : Price C} {F : D.triCat ⥤ C} (d : P.Display Q F)
  (κ : ∀ n : ℕ, F.obj (K.ob n) ⟶ F.obj (A.ob n))
  (nat : ∀ {i j} (h : i ≤ j), F.map (K.go h) ≫ κ j = κ i ≫ F.map (A.go h))
  (err : ∀ p, Tendsto (fun n => Q.rcost p (κ n)) atTop (𝓝 0))

include d err

private lemma profile {x : ℝ} (ha : Tendsto (fun n : ℕ => P.r p (A.ob n)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => P.r p (K.ob n)) atTop (𝓝 x) := by
  have l := ha.sub (err p)
  have u := (err (p+1)).add ha
  rw [sub_zero] at l
  rw [zero_add] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l u (fun n => ?_) (fun n => ?_)
  · rw [← d.r, ← d.r _ (K.ob n)]
    exact (sub_le_comm.mp (Q.rk_target_defect p (κ n))).trans (Q.rk_le_source ..)
  · rw [← d.r, ← d.r _ (A.ob n)]
    exact sub_le_iff_le_add.mp ((sub_le_sub_left (Q.rk_le_target ..) _).trans
      (Q.rk_source_defect p (κ n)))

include nat

lemma Predict.approx {a : A ⟶ Y}
    (eq : ∀ n : ℕ, F.map (atV f n) = κ n ≫ F.map (atV a n))
    (h : Predict P p a) : Predict P p f where
  high _ b hb i q := profile d κ err (h.high b hb i q)
  low q hq := by
    have u := (err q).add (h.low q hq)
    rw [zero_add] at u
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
      (fun _ => P.rcost_nonneg ..) (fun n => ?_)
    rw [← d.rcost, ← d.rcost _ (atV a n), eq]
    exact Q.rcost_comp_le ..
  strong := by
    constructor
    · intro q ε e
      have e' : 0 < ε/3 := by positivity
      obtain ⟨i,hi⟩ := eventually_atTop.mp
        ((err (q+1)).eventually (gt_mem_nhds e'))
      filter_upwards [eventually_ge_atTop i,h.strong.cauchy q _ e',
        (err q).eventually (gt_mem_nhds e')] with n hn h k m le
      rw [← d.rcost]
      refine (Q.rcost_left_le _ _ (κ m)).trans_lt ?_
      rw [nat]
      refine (add_lt_add ((Q.rcost_comp_le ..).trans_lt (add_lt_add k
        ((d.rcost q _).trans_lt (h le)))) (hi m (hn.trans le))).trans_eq ?_
      ring
    · obtain ⟨_,_,h⟩ := h.strong.compact
      exact ⟨_,_,fun _ k => profile d κ err (h _ k)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
