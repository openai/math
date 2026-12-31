module

public import OAI.NumberTheory.Langlands.LatticeModifications.MintRaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Garland
import OAI.NumberTheory.Langlands.LatticeModifications.TrajSpan

/-!
# Calibration for albums
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crochet

open Wall AG FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape} {s : Bool}

lemma calibration_ready (hc : S.clock.auxCap.val ≤ Digit.logP p)
    {d : S.Dial} (ho : S.clock.Strict (a.order s) d.color)
    (hs : S.clock.Spread (Digit.logP p) d.color) :
    Cursor.Ready (a.arr s) p d where
  leg i := (ho.basic.mono (.inl i) (show (1 : Fin 5) < 3 by decide)).le
  order := ho.pairwise.imp (fun h => (h (3 : Fin 5) (1 : Fin 5)).le)
  spread i j := (sub_le_iff_le_add'.mp (hs i (3 : Fin 5) j (1 : Fin 5)).le)
  aux i := by
    refine ⟨(ho.basic.mono (.inr i) (show (0 : Fin 2) < 1 by decide)).le,?_⟩
    exact sub_le_iff_le_add'.mp ((ho.basic.aux i).le.trans hc)

def webWidth (h : Neutral l.perm (a.profile s).word) (t : S.clock.Color) :
    (a.one s h).Panel → ℝ :=
  fun j => S.clock.span (S.clock.len t) ((a.arr s).panelEquiv j.2)

set_option backward.isDefEq.respectTransparency.types false in
lemma mask_sum (h : Neutral l.perm (a.profile s).word)
    (t : S.clock.Color) (ho : S.clock.Strict (a.order s) t)
    (hs : S.clock.Spread (Digit.logP p) t) :
    ∑ k, ∑ w : a.Horizon s k,
      (a.slab p s t w).mass • (a.one s h).deskMask () ((a.profile s).seat w) =
      webWidth h t := by
  classical
  let T := a.one s h
  let e := (a.arr s).panelEquiv
  let d : S.Dial := ⟨t,0,0⟩
  let H (j : S.clock.Panel) : T.Panel → ℝ := Pi.single ⟨(),e.symm j⟩ 1
  have ec : H ∘ e = fun i => Pi.single ⟨(),i⟩ 1 := by funext i; simp [H]
  have hh := a.sum_sticker (calibration_ready (s := s) (a := a) (d := d) l.cap_ok ho hs) H
  rw [ec] at hh
  have he : ∑ j, S.clock.signed (S.clock.span (S.clock.len d.color)) j • H j =
      T.signed (webWidth h t) := by
    rw [← e.sum_comp]
    funext ⟨_,j⟩
    rw [Finset.sum_apply,Fintype.sum_eq_single j]
    · simp only [Pi.smul_apply,H,e.symm_apply_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
      cases j <;> rfl
    · intro i hi
      simp [H,Ne.symm hi]
  rw [he] at hh
  simp only [Shape.deskMask, ← map_smul, ← map_sum]
  exact (congrArg T.signed hh).trans (T.signed_signed _)


variable {ι : Type} {V : Type*} [Fintype ι] {ss : Finset Bool}
  [AddCommGroup V] [Module ℝ V]

set_option backward.isDefEq.respectTransparency.types false in
lemma calibrate (G : Garland a ss ι) (hg : G.Good p)
    (h : ∀ s : ↥ss, Neutral l.perm (a.profile s).word)
    (L : ∀ s : ↥ss, ((a.one s (h s)).Panel → ℝ) →ₗ[ℝ] V)
    (z : G.marks.Atom → V)
    (hZ : ∀ s k w, z (G.marks.usual s k w) =
      L s ((a.one s (h s)).deskMask () ((a.profile s).seat w)))
    (f : ι → ℝ) :
    Pie.tally z (G.hope p (G.full f)) =
      ∑ i, f i • L (G.side i) (webWidth (h (G.side i)) (G.color i)) := by
  rw [G.tally_hope,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,
    ← mask_sum _ _ (hg.ordered i).1 (hg.ordered i).2,
    map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  let s := G.side i
  let c := (Fintype.card S.clock.Variant : ℝ)
  have hc : c ≠ 0 := by
    have : Nonempty S.clock.Variant := ⟨none⟩
    unfold c
    positivity
  change (∑ v, (f i / c) • ∑ w : a.Horizon s k,
    (a.slab p s (S.clock.variantColor (G.color i) v) w).mass • z (G.marks.usual s k w)) = _
  rw [← Finset.smul_sum, Finset.sum_comm, Finset.smul_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_smul, a.variant_mass, smul_smul,
    ← mul_assoc, div_mul_cancel₀ _ hc, hZ, map_smul, smul_smul]

set_option backward.isDefEq.respectTransparency.types false in
lemma calibrate_one (G : Garland a {false} ι) (hg : G.Good p)
    (h : Neutral l.perm (a.profile false).word)
    (L : ((a.one false h).Panel → ℝ) →ₗ[ℝ] V)
    (z : G.marks.Atom → V)
    (hZ : ∀ k w, z (G.marks.usual ⟨false,by simp⟩ k w) =
      L ((a.one false h).deskMask () ((a.profile false).seat w)))
    (f : ι → ℝ) :
    Pie.tally z (G.hope p (G.full f)) =
      ∑ i, f i • L (webWidth h (G.color i)) := by
  let s₀ : G.marks.Side := ⟨false,by simp⟩
  have e (s : G.marks.Side) : s₀ = s :=
    Subtype.ext (Finset.mem_singleton.mp s.prop).symm
  have h' (s : G.marks.Side) : Neutral l.perm (a.profile s).word := by
    rw [← e s]; exact h
  let L' : ∀ s : G.marks.Side, ((a.one s (h' s)).Panel → ℝ) →ₗ[ℝ] V :=
    fun s => Eq.rec (motive := fun t _ => ((a.one (t : G.marks.Side) (h' t)).Panel → ℝ) →ₗ[ℝ] V)
      L (e s)
  rw [calibrate G hg h' L' z]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e (G.side i)]
  · intro s
    rw [← e s]
    exact hZ

end OAI.NumberTheory.Langlands.LatticeModifications.Crochet
