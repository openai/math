module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Regular
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Move
import OAI.NumberTheory.Langlands.TriCat.TriBiprod
import OAI.NumberTheory.Langlands.Price.SplitCells
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.Price.Rank

/-! # Extending a comparison square across an attachment -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

variable {R : Route} {i : ℕ}

abbrev Route.focus (R : Route) (i : ℕ) := lens R.G (R.X (i+1)) i

variable {C δ ε μ : ℝ} {E : R.EdgeAt i}

/-- Properties actually needed of the vault presentation. -/
structure Veil (R : Route) (i : ℕ) (ε μ : ℝ) {U M : (R.X (i+1)).Act} (c : U ⟶ M) :
    Prop where
  top : ((R.X (i+1)).P (R.G.gap (turn R.G))).Ge (-(wid ε)) U
  covers : ∃ F, ∃ p : F ⟶ U, (R.X (i+1)).Act.tri p c ∧
    ∃ V H, (R.X (i+1)).Act.ext V F H ∧
    ((R.X (i+1)).P (R.G.gap (turn R.G))).Ge (-(wid ε)) V ∧
    Mist ((R.X (i+1)).P (R.G.gap (turn R.G))) ε μ H

lemma Vault.veil {B M} (v : Vault R (i+1) ε μ B M) :
    ∃ U, ∃ c : U ⟶ M, Veil R i ε μ c := by
  obtain ⟨U,l,V,k,F,H,⟨p,c,t⟩,u,_,m⟩ := v.holds
  exact ⟨U,c,(v.shelf₁.phase _ le_rfl _ l).1,F,p,t,V,H,u,
    (v.shelf₂.phase _ le_rfl _ k).1,m⟩

private lemma through (law : LensLaw R.G (R.X (i+1))) (hi : i < turn R.G)
    (sm : Small ε) :
    let P := (R.X (i+1)).Q; let G := R.focus i
    ∃ K, 0 < K ∧ ∀ {μ U M N} {c : U ⟶ M} {b : M ⟶ N}, Veil R i ε μ c →
      Remainder b (fun Z => (R.Q (i+1)).mass Z ≤ μ) →
      ∀ a, a ≤ -1/2 → P.r a (G.obj N) - P.rk a (G.map (c ≫ b)) ≤ K * μ := by
  intro P G
  obtain ⟨K,p,m⟩ := law.mass i (turn R.G)
  obtain ⟨L,q,l⟩ := law.mass i 0
  refine ⟨K+L,add_pos p q,?_⟩
  intro μ U M N c b veil tiny a le
  obtain ⟨F,_,t,V,H,u,x,W,T,h,w,s⟩ := veil.covers
  have ex : TriCat.Exact G := law.exact i
  have e : P.r (a-1) (G.obj F) ≤ K * μ := by
    apply (P.r_triangle _ (u.map ex)).trans
    have ev : P.r (a-1) (G.obj V) = 0 :=
      P.r_ge (fun _ z => law.ge hi x (by unfold wid; linarith [sm.2]))
    rw [ev, zero_add]
    apply (P.r_triangle _ (h.map ex)).trans
    have ew : P.r (a-1) (G.obj W) = 0 :=
      P.r_ge (fun _ z => law.ge hi w (by unfold wid; linarith [sm.2]))
    rw [ew, zero_add]
    exact (P.r_le_mass ..).trans ((m T).trans (mul_le_mul_of_nonneg_left s p.le))
  have d : P.r a (G.obj M) - P.rk a (G.map c) ≤ K * μ := by
    obtain ⟨_,o⟩ := (R.X (i+1)).Coef.exists_susp (G.obj F)
    obtain ⟨_,z⟩ := (ex t).rot o
    rw [← P.rk_add _ z, add_sub_cancel_left]
    rw [← P.r_susp o, sub_add_cancel] at e
    exact (P.rk_le_target ..).trans e
  have d' : P.r a (G.obj N) - P.rk a (G.map b) ≤ L * μ := by
    obtain ⟨Z,_,z,s⟩ := tiny
    rw [← P.rk_add _ (ex z), add_sub_cancel_left]
    exact (P.rk_le_target ..).trans ((P.r_le_mass ..).trans ((l Z).trans
      (mul_le_mul_of_nonneg_left s q.le)))
  rw [G.map_comp]
  linarith only [d,d', P.rk_le_comp_add a (G.map c) (G.map b)]

/-- The comparison square, now also on the attaching arrow (via the
long cell), up to a tiny enlargement. `j` is the previous sign on X,
`m` is the natural tag action on S; no sign identities needed.

```
 SD ──────────────→ N
 ↑                   ↑
 SX ─→ SX ────────→ SM
```

and on the new attachment:

```
 SD ──────────────→ N
 ↑                   ↑
 L(A) ─────→ SU ──→ SM
```
-/
@[expose] def Crosses (R : Route) (i : ℕ) (E : R.EdgeAt i) (ε μ η : ℝ) : Prop :=
  ∀ {X D M N U : (R.X (i+1)).Act}
    {u : X ⟶ D} {v : X ⟶ M} {j : X ⟶ X} {w : D ⟶ N}
    {b : M ⟶ N} {c : U ⟶ M},
    u ≫ w = j ≫ v ≫ b →
    Remainder b (fun Z => (R.Q (i+1)).mass Z ≤ μ) →
    Veil R i ε μ c →
    ∀ (m : E.S ⟶ E.S) {k : ℤ}, 0 ≤ k → ∀ {A}, (R.X (i+1)).Q.Icc (-k) (-k) A →
    ∀ q : A ⟶ (R.focus i).obj D,
      ∃ N', ∃ w' : E.S.obj D ⟶ N', ∃ b' : E.S.obj M ⟶ N', ∃ l : A ⟶ (R.focus i).obj U,
        E.S.map u ≫ w' = (E.S.map j ≫ m.app X) ≫ E.S.map v ≫ b' ∧
        Remainder b' (fun Z => (R.Q i).mass Z ≤ η) ∧
        (E.L.map q ≫ E.β.app D) ≫ w' =
          E.L.map l ≫ E.β.app U ≫ m.app U ≫ E.S.map c ≫ b' ∧
        (0 < k → l = 0)

open Limits Preadditive

lemma Runs.cross (run : Runs R i E C δ)
    (law : LensLaw R.G (R.X (i+1))) (d : δ ≤ 1)
    (sm : Small ε) {η : ℝ} (ep : 0 < η) :
    ∃ μ, 0 < μ ∧ 2*μ ≤ η ∧ (i < turn R.G → Crosses R i E ε μ η) := by
  by_cases hi : i < turn R.G
  swap
  · exact ⟨η/2, by positivity, by linarith, fun h => False.elim (hi h)⟩
  obtain ⟨K,p,f⟩ := through law hi sm
  obtain ⟨L,r,_,cost⟩ := run.cost
  obtain ⟨μ,z,h⟩ : ∃ μ, 0 < μ ∧ 2*μ + L*(K*μ) = η := by
    refine ⟨η/(2+L*K), by positivity, ?_⟩
    rw [← mul_assoc, ← add_mul, mul_div_cancel₀ _ (by positivity)]
  refine ⟨μ,z,h ▸ le_add_of_nonneg_right (by positivity), ?_⟩
  intro _ X D M N U u v j w b c sq tiny veil m k pos A a q
  let G := R.focus i
  have split : (R.X (i+1)).Q.OrthoSplit := fun _ _ _ => law.split
  rw [← Int.cast_neg] at a
  obtain ⟨B,x,y,l,e,_,mc⟩ :=
    split.liftCell law.integral a (q ≫ G.map w) (G.map (c ≫ b))
  rw [Int.cast_neg] at mc a
  have le : (0:ℝ) ≤ k := by exact_mod_cast pos
  have mt := mc.trans (f veil tiny _ (by linarith))
  obtain ⟨N',g,t⟩ := (R.X i).Act.cone (E.L.map y ≫ E.β.app N ≫ m.app N)
  refine ⟨N', E.S.map w ≫ m.app N ≫ g, E.S.map b ≫ g, l, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← E.S.map_comp, sq]
    simp only [Functor.map_comp, Category.assoc, m.naturality_assoc]
  · have t₁ : Remainder (E.S.map b) (fun Z => (R.Q i).mass Z ≤ 2*μ) :=
      tiny.map run.exactS fun _ => run.glove.mass_le d (k := 0) (Nat.zero_le _)
    obtain ⟨_,o⟩ := (R.X i).Act.exists_susp (E.L.obj B)
    obtain ⟨_,t'⟩ := t.rot o
    have t₂ : Remainder g (fun Z => (R.Q i).mass Z ≤ L*(K*μ)) :=
      ⟨_,_,t', ((R.Q i).mass_susp o).le.trans ((cost B).trans
        (mul_le_mul_of_nonneg_left mt r.le))⟩
    exact t₁.comp t₂ fun v a b => ((R.Q i).mass_triangle v).trans
      ((add_le_add a b).trans_eq h)
  · have vanish : E.L.map (x ≫ y) ≫ E.β.app N ≫ m.app N ≫ g = 0 := by
      rw [E.L.map_comp, Category.assoc]
      -- use t.comp
      simpa only [Category.assoc] using
        (show E.L.map x ≫ ((E.L.map y ≫ E.β.app N ≫ m.app N) ≫ g) = 0 from by
          rw [t.comp, comp_zero])
    have := run.exactL.additive
    rw [← e, E.L.map_sub, sub_comp, sub_eq_zero, E.L.map_comp, E.L.map_comp] at vanish
    erw [Category.assoc, E.β.naturality_assoc w, Category.assoc (E.L.map l),
      E.β.naturality_assoc (c ≫ b)] at vanish
    simp only [Category.assoc, m.naturality_assoc, E.S.map_comp]
      at vanish ⊢
    exact vanish
  · intro kpos
    have b : (1 : ℝ) ≤ k := by exact_mod_cast kpos
    exact law.split a.2 (law.ge hi veil.top (by unfold wid; linarith [sm.2])) _

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
