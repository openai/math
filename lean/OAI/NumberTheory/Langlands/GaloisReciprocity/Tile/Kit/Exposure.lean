module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.ExposureBase

/-!
# Exposure inequalities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Kit
open Real ArithmeticGeometry.Langlands.Pack Digit
open scoped Pointwise

variable {Ω α : Type} {r c f : ℕ}

def Script (k : Kit r c f) (p : FinLaw Ω) (H : Ω → Digit f) (A : Ω → α)
    (a : ℝ) (v : Ω → ℝ) : Prop :=
  ∃ (F : α → Digit f) (z : Ω → ℝ), (∀ x, z x ∈ k.hull 6) ∧
    Close k.R p (N (c+f)) 40 (fun x => residue c (H x - F (A x)))
      (fun x => z x + a * v x)

variable [HAPI]

lemma script (k : Kit r c f) (p : FinLaw Ω) (X : Ω → Cell c f) (A : Ω → α)
    (a : ℝ) (v z : Ω → ℝ) (F : α → Cell c f)
    (hz : ∀ x, z x ∈ k.hull 2)
    (h : Close k.R p (N (c+f)) 38 (fun x => Cell.val (X x) - Cell.val (F (A x)))
      (fun x => z x + a * v x)) :
    k.Script p (fun x => k.S.top (X x)) A a v := by
  let Y x := F (A x)
  refine ⟨fun y => k.S.top (F y), fun x => z x + k.L (Y x).1 + -k.L (X x).1,
    fun x => k.plus (k.plus (hz x) (k.point _)) (k.minus (k.point _)), ?_⟩

  have h' := ((k.close_top p X).sub (k.close_top p Y)).symm.trans h
  have carry := (close_digit_sub k.R p (N f) (fun x => k.S.top (X x))
    (fun x => k.S.top (Y x))).fine c
  apply (carry.add h').also
  intro x
  simp only [residue,Y]
  ring

namespace Script

variable [HProd] {k : Kit r c f} {p : FinLaw Ω} {H : Ω → Digit f} {A : Ω → α}
  {a : ℝ} {v : Ω → ℝ} {D : Set ℝ} {err : ℝ}

/-- Upper bound: add a fresh coarse cell with zero offset to the
prediction error, earning m nats and still fitting in the cover. -/
theorem predict (h : k.Script p H A a v) (hv : ∀ x, v x ∈ D-D)
    {extra} (hs : k.W.Small k.prec extra a D)
    (he : k.R.cost 44 ≤ err) : Predicted p H A (extra + err) := by
  obtain ⟨F,z,hz,hf⟩ := h
  let E x := H x - F (A x)
  use F
  let q := p.prod (FinLaw.unif (Digit c))
  let X (x : Ω × Digit c) : Cell c f := (x.2,E x.1 + k.S.rep x.2)
  have top (x) : k.S.top (X x) = E x.1 := add_sub_cancel_right ..
  have hc : Close k.R q (N (c+f)) 41 (fun x => Cell.val (X x))
      (fun x => k.L x.2 + z x.1 + a * v x.1) := by
    apply ((k.close_top q X).add (hf.pull (show q.map Prod.fst = p from FinLaw.map_fst_prod ..))).also
    intro x
    rw [top]
    simp only [X,E]
    ring

  have hm : p.entropy E + k.W.m ≤ k.W.m + extra + k.R.cost 44 := by
    refine (add_le_add le_rfl k.m_le).trans ?_
    rw [← HProd.fresh]
    refine (HAPI.mono q X ?_).trans (k.cover_entropy q hc hs ?_)
    · exact fun x y hxy => Prod.ext (by rw [← top, ← top, hxy])
        (congrArg Prod.fst hxy)
    · exact fun x => Set.add_mem_add (k.plus (k.point _) (hz _)) ⟨_,hv _,rfl⟩
  change p.entropy E ≤ _
  linarith only [hm,he]

/-- Lower bound: a fresh letter of a separated packing t = w + a*d
can be recovered (hence v recovered) by giving z+w, v+d, H, A, and low
entropy side information. We assume the v+d entropy does not greatly
exceed the entropy of v given A. -/
theorem thin (h : k.Script p H A a v) (zfee : ℝ)
    (hv : ∀ (B : Type) [Fintype B] [Nonempty B] (d : B → ℝ), (∀ b, d b ∈ D) →
      (p.prod (FinLaw.unif B)).entropy (fun x => v x.1 + d x.2) ≤
        p.condEntropy v A + zfee + k.R.cost 42)
    {target} (he : p.condEntropy H A + zfee + k.R.cost 44 ≤ target) :
    k.W.Thin k.prec target a D := by
  obtain ⟨F,z,hz,hf⟩ := h
  intro t ht sep
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simp [(exp_pos _).le]
  have := hne.to_subtype
  have pos : (0 : ℝ) < t.card := by exact_mod_cast hne.card_pos
  rw [← Real.log_le_log_iff pos (exp_pos _), Real.log_exp]
  have (x : t) : ∃ w ∈ k.W.carrier, ∃ d ∈ D, w + a*d = x := by
    obtain ⟨w,hw,_,⟨d,hd,rfl⟩,e⟩ := ht x.2
    exact ⟨w,hw,d,hd,e⟩
  choose w hw d hd e using this
  let q := p.prod (FinLaw.unif t)
  have fst : q.map Prod.fst = p := FinLaw.map_fst_prod ..
  let B (x : Ω × t) := (H x.1,A x.1)

  let Z (x : Ω × t) := z x.1 + w x.2
  let V (x : Ω × t) := v x.1 + d x.2
  have hc : Close k.R q (N (c+f)) 40 (fun x => (x.2 : ℝ))
      (fun x => Z x + a * V x - residue c (H x.1 - F (A x.1))) := by
    apply (hf.pull fst).also
    intro x
    rw [← e]
    unfold Z V
    ring
  have encode :
      p.entropy (fun x => (v x,A x)) + log (Fintype.card t) ≤
      q.entropy B + (q.entropy Z + q.entropy V) + k.R.cost 42 := by
    rw [← HProd.fresh]
    refine (k.code q hc (fun x => (B x,Z x,V x)) _ ?_ ?_).trans
      (add_le_add ((HAPI.pair q B _).trans (add_le_add le_rfl (HAPI.pair q Z V))) le_rfl)
    · intro x y eq
      simp only [B, Prod.mk.injEq] at eq
      rw [eq.1.1, eq.1.2, eq.2.1, eq.2.2]
    · intro x y eq ef
      have e2 : x.2 = y.2 := Subtype.ext (injOn_floor _ _ (N_pos _)
        (sep_mesh sep k.scales.full) x.2.property y.2.property ef)
      simp only [B, V, Prod.mk.injEq] at eq
      have hh := eq.2.2
      rw [e2,add_left_inj] at hh
      rw [hh, eq.1.2,e2]
  have hb : q.entropy B = p.entropy (fun x => (H x,A x)) := by
    rw [FinLaw.entropy, ← q.map_map Prod.fst (fun x => (H x,A x)), fst]
    rfl

  have cz : q.entropy Z ≤ k.W.m + k.R.J :=
    k.cheap q (by decide) (fun x => k.plus (hz _) (k.single (hw _)))
  have cv : q.entropy V ≤ _ := hv _ d hd
  rw [hb,Fintype.card_coe] at encode
  unfold FinLaw.condEntropy at he cv
  linarith only [cv,cz,he,encode,k.R.cost_J 42,k.R.cost_step 42,
    k.R.cost_mono (by decide : 43 ≤ 44),k.R.cost_nn 42]

end Script
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Kit
