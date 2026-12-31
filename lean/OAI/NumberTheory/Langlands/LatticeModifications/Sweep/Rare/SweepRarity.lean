module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Dial
public import OAI.NumberTheory.Langlands.Price.SeqDefs
import OAI.NumberTheory.Langlands.Price.RankNull
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pull
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-!
# Finite gate assays suffice even after passing to an SRC limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Filter Topology

/-- Small-fee criterion, at i here for convenience. -/
def Rare {X : Dial} {ι : Type} (test : ι → X.C.Obj) (v : X.C.Obj) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ (L : Finset ι), ∃ δ > 0, ∀ (g : Gate X) {η},
    g.Fits I η → (∀ i ∈ L, g.fee (test i) ≤ δ * (X.price I).mass (test i)) →
      g.fee v ≤ ε

namespace Rare

variable {X : Dial} {ι : Type} {test : ι → X.C.Obj} {u v w : X.C.Obj}

lemma hit (i) : Rare test (test i) := by
  intro ε he
  have m := (X.price I).mass_nonneg (test i)
  refine ⟨{i}, ε / ((X.price I).mass (test i) + 1), by positivity, ?_⟩
  intro _ _ _ h
  refine (h i (by simp)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

lemma iso (h : Rare test u) (e : u ≅ v) : Rare test v := by
  intro ε he
  obtain ⟨L,δ,p,k⟩ := h he
  exact ⟨L,δ,p,fun _ _ f b => (Gate.fee_iso e).ge.trans (k _ f b)⟩


lemma of_isZero (z : Limits.IsZero v) : Rare test v := by
  intro ε he
  refine ⟨∅,1,one_pos,?_⟩
  intro g _ f _
  exact (f.mass v).trans (by simpa [(X.price I).mass_of_isZero z] using he.le)

lemma of_add (hu : Rare test u) (hw : Rare test w)
    (c : ∀ g : Gate X, g.fee v ≤ g.fee u + g.fee w) :
    Rare test v := by
  classical
  intro ε he
  obtain ⟨L,δ,p,k⟩ := hu (half_pos he)
  obtain ⟨M,ρ,r,j⟩ := hw (half_pos he)
  refine ⟨L ∪ M,min δ ρ,by positivity,?_⟩
  intro g _ f b
  have n := (X.price I).mass_nonneg
  refine (c g).trans ((add_le_add (k _ f ?_) (j _ f ?_)).trans (by linarith))
  · exact fun i hi => (b i (by simp [hi])).trans
      (mul_le_mul_of_nonneg_right (min_le_left ..) (n _))
  · exact fun i hi => (b i (by simp [hi])).trans
      (mul_le_mul_of_nonneg_right (min_le_right ..) (n _))

lemma tri (t : X.C.triCat.ext u v w) :
    (Rare test u → Rare test w → Rare test v) ∧
    (Rare test v → Rare test w → Rare test u) ∧
    (Rare test u → Rare test v → Rare test w) :=
  ⟨fun a b => of_add a b fun g => g.Q.mass_triangle (t.map g.G.exact),
   fun a b => of_add a b fun g => g.Q.mass_triangle_left (t.map g.G.exact),
   fun a b => of_add a b fun g => g.Q.mass_triangle_right (t.map g.G.exact)⟩


private lemma viaRank (b a : ℝ) :
    ∃ K > 0, ∀ {C : TriCat.{0}} (P : Price C) {x : C}, P.Ioc a b x →
      ∀ {δ : ℝ}, 0 ≤ δ → (∀ p, P.r p x ≤ δ) → P.mass x ≤ K*δ := by
  obtain ⟨n,h⟩ := exists_nat_gt (2*(b-a))
  induction n generalizing a with
  | zero =>
    push_cast at h
    refine ⟨1, one_pos, fun P x bd δ nn _ => ?_⟩
    rw [P.mass_of_isZero (P.isZero bd.1 (P.low_mono bd.2 (by linarith)))]
    positivity
  | succ n ih =>
    push_cast at h
    obtain ⟨K,pos,k⟩ := ih (a+1/2) (by linarith)
    refine ⟨K+4, by positivity, ?_⟩
    intro C P x bd δ nn step
    have c := P.cut (a+1/2) x
    have sp (p) : P.r p _ + P.r p _ ≤ δ := (P.r_split p c).ge.trans (step p)
    rw [P.mass_split c, add_mul]
    refine add_le_add (k P ⟨c.high,(c.ioc bd).1.2⟩ nn (fun p =>
      (le_add_of_nonneg_right (P.r_nonneg ..)).trans (sp p))) ?_
    have rr := P.mass_le_r_margin (δ := 1/4) (p := a-1/4)
      (by norm_num) (by norm_num)
      (X := P.lower (a+1/2) x)
      (by rw [sub_add_cancel, show a-1/4+1-1/4 = a+1/2 by ring]
          exact ⟨P.high_ge (c.ioc bd).2.1,c.low⟩)
    refine rr.trans ?_
    norm_num
    exact (le_add_of_nonneg_left (P.r_nonneg ..)).trans (sp _)


lemma apex {A B : Diag seq X.C} {f : A ⟶ B} (c : (X.price I).SRC f)
    (h : ∀ i, Rare test (A.ob i)) :
    Rare test (B.ob 0) := by
  intro ε he
  let P := X.price I
  obtain ⟨a,b,bd⟩ := P.bounded (B.ob 0)
  choose Z _ t using fun i => X.C.triCat.cone (atV f i)
  obtain ⟨K,hK,k⟩ := viaRank (b+2) (a-2)
  have tn := ((Price.vanishingErrors_iff t).mp c.error).piece (a-5) (b+5)
  obtain ⟨i,hi⟩ := (tn.eventually (gt_mem_nhds
    (show 0 < ε/K/6 by positivity))).exists
  obtain ⟨L,δ,d,g⟩ := h i (show 0 < ε/K/2 by positivity)
  refine ⟨L,δ,d,?_⟩
  intro G η fit read
  have send : P.Sends G.Q G.G.h 2 :=
    ⟨fun _ _ hu _ lt => fit.lower hu (by linarith),
      fun _ _ hu => G.Q.low_mono (fit.upper hu) (by linarith)⟩
  have sf := P.high_ge bd.1
  have bounds : G.Q.Ioc (a-2) (b+2) (G.G.obj (B.ob 0)) :=
    ⟨fit.lower sf (by linarith), send.low bd.2⟩
  refine (k G.Q bounds (show 0 ≤ ε/K by positivity) ?_).trans
    (by rw [mul_div_cancel₀ _ hK.ne'])
  intro p
  rcases le_total p (a-3) with l|l
  · rw [G.Q.r_ge ((G.Q.high_ge bounds.1).weaken (by linarith : p+1 ≤ a-2))]
    positivity
  rcases le_total (b+2) p with r|r
  · rw [G.Q.r_low (G.Q.low_mono bounds.2 r)]
    positivity
  have := c.isConst.go (Nat.zero_le i)
  rw [G.Q.r_iso p (G.G.h.mapIso (asIso (B.go (Nat.zero_le i))))]
  refine (G.Q.r_triangle p ((t i).ext.map G.G.exact)).trans ?_
  refine (add_le_add ((G.Q.r_le_mass ..).trans (g _ fit read))
    (Price.r_map_piece G.G.exact send fit.mass
      (by linarith : a-5 ≤ _) (by linarith : _ ≤ b+5) (Z i))).trans ?_
  change P.mass _ < _ at hi
  linarith

end Rare
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
