module

public import OAI.NumberTheory.Langlands.Hasse
public import OAI.NumberTheory.Langlands.AG.WeakCut

/-!
# Hasse systems from successive rational cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space GD

namespace Hasse
variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {s : Pixel G} {r : ℕ} {e : ℤ} {L : EPicR s.gd}

/-- Assemble actual invariant sections in a common power. -/
lemma series
    (f : ℕ → Pixel G)
    (rat : RealCoeff.Rational L)
    (anti : Antitone f)
    (zero : f 0 = s)
    (last : f (r+1) = ⊥)
    (dim : ∀ i : Fin (r+1), DimLE (f i).space (e+r-i.val))
    (shade : ∀ i : Fin (r+1), ∀ h : f i ≤ s,
      (EPicR.pull (Pixel.down h) L).Shade
        ((ptMap (f i).inc ⁻¹' (f (i.val+1)).set)ᶜ)) :
    ∃ H : Hasse s r, H.Proper e ∧ H.step = f ∧ H.line = L := by
  let D (i : Fin (r+1)) := (ptMap (f i).inc ⁻¹' (f (i.val+1)).set)ᶜ
  have sub (i) : f i ≤ s := zero ▸ anti (Nat.zero_le _)
  obtain ⟨n,hn,l,el⟩ := rat
  have one (i : Fin (r+1)) :
      ∃ m : ℕ, 0 < m ∧ EPic.Cut (m • EPic.pull (Pixel.down (sub i)) l) (D i) := by
    apply EPicR.shade_of.mp
    rw [← EPicR.pull_of, ← el,map_nsmul]
    exact (EPicR.Shade.nsmul_iff hn).mpr (shade ..)
  choose m hp cut using one
  let a := ∏ i, m i
  have ha : 0 < a := Finset.prod_pos fun _ _ => hp _
  obtain ⟨M,eM,-⟩ := EPic.Cut.empty (a • l)
  have many (i : Fin (r+1)) : let E := M.pull (Pixel.down (sub i))
                                ∃ t, E.sheaf.Inv t ∧ t.nonvanishing = D i := by
    obtain ⟨u,eu⟩ : m i ∣ a := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    have hu : 0 < u := Nat.pos_of_mul_pos_left (eu ▸ ha)
    dsimp only
    rw [← EPic.cut_cls, ← EPic.pull_cls,eM,map_nsmul,eu,mul_comm,mul_smul]
    exact (cut i).smul hu
  choose t inv eq using many
  have pos : (0 : ℝ) < ((a*n:ℕ) : ℝ) := by positivity
  refine ⟨⟨(((a*n:ℕ) : ℝ))⁻¹,M,f,sub,t,inv⟩,⟨inv_pos.mpr pos,zero,anti,?_,dim,last⟩,rfl,?_⟩
  · intro i
    change _ = (t i).zeroSet
    rw [(t i).zeroSet_eq,eq]; exact (compl_compl _).symm
  change _ • RealCoeff.of M.cls = L
  rw [eM,map_nsmul,← el,← mul_smul, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ pos.ne']

lemma iterate
    (p : Pixel G → Pixel G → Prop)
    (start : DimLE s.space (e+r))
    (floor : ∀ t : Pixel G, DimLE t.space (e-1) → t = ⊥)
    (rat : RealCoeff.Rational L)
    (next : ∀ t (h : t ≤ s), ∃ u, u ≤ t ∧
      (EPicR.pull (Pixel.down h) L).Shade ((ptMap t.inc ⁻¹' u.set)ᶜ) ∧
      (∀ d, DimLE t.space d → DimLE u.space (d-1)) ∧ p t u) :
    ∃ H : Hasse s r, H.Proper e ∧ H.line = L ∧
      ∀ i, p (H.step i) (H.step (i+1)) := by
  choose g less shade dim avoids using next
  let F : ℕ → {t // t ≤ s} := Nat.rec ⟨s, le_rfl⟩
    (fun _ t => ⟨g t.1 t.2, le_trans (less _ _) t.2⟩)
  let f (i) := (F i).1
  have anti : Antitone f :=
    antitone_nat_of_succ_le (fun i => less _ _)
  have hd (i) : DimLE (f i).space (e+r-i) := by
    induction i with
    | zero => rw [Nat.cast_zero, sub_zero]; exact start
    | succ i ih =>
      rw [Nat.cast_succ, ← sub_sub]
      exact dim _ _ _ ih
  have last := hd (r+1)
  rw [Nat.cast_add, ← sub_sub, add_sub_cancel_right, Nat.cast_one] at last
  obtain ⟨H,h,eq,c⟩ := series f rat anti rfl (floor _ last)
    (fun i => hd i) (fun i ht => shade _ ht)
  refine ⟨H,h,c,?_⟩
  rw [eq]
  exact fun i => avoids _ _
end Hasse
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
