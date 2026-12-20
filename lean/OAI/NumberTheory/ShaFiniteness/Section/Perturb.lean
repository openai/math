module
public import OAI.NumberTheory.ShaFiniteness.Section.Split

/-!
# Root localization at finite places

If a section is more expensive at a nearby test point than at a
given point, then a genuine root is nearby too. This elementary
substitute for local analytic charts also works at bad places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter


variable {E : Geo} {w : World} [Mist.Ultra w.v]

private lemma delta_mid {P Q} (h : E.rho w Q < E.rho w P) :
    E.delta w P ^ 2 = E.delta w (P+Q) * E.delta w (P-Q) := by
  rcases eq_or_ne Q 0 with rfl|hq
  · simp [sq]
  have hp : P ≠ 0 := by mist only [h]
  rw [← E.chordal w hp hq,E.delta_small w (h.trans_le (E.rho_le_one ..))]
  mist only [h,E.rho_x w hq,E.rho_x w hp]

lemma delta_add_lt {P Q} (h : E.rho w Q < E.rho w P) :
    E.delta w (P+Q) ≤ E.delta w P := by
  let D := {X | E.rho w X < E.rho w P}
  let S := (fun X => E.delta w (P+X)) '' D
  let M := sSup S
  have bd (X) (hx : X ∈ D) : E.delta w (P+X) ≤ M := by
    have hb : BddAbove S := ⟨E.slack w,by rintro _ ⟨_,_,rfl⟩; exact E.delta_le ..⟩
    exact le_csSup hb ⟨X,hx,rfl⟩
  have hM : M ≤ Real.sqrt (M * E.delta w P) := by
    refine csSup_le ⟨_,Q,h,rfl⟩ ?_
    rintro _ ⟨X,hx,rfl⟩
    change E.rho w X < E.rho w P at hx
    apply Real.le_sqrt_of_sq_le
    rw [delta_mid (Q := X) (by mist only [hx]),add_sub_cancel_right,add_assoc]
    exact mul_le_mul_of_nonneg_right
      (bd _ (show E.rho w (X+X) < E.rho w P by mist only [hx]))
      (E.delta_nonneg ..)
  mist only [bd Q h,hM]

lemma delta_add_le {P Q} (h : E.rho w Q ≤ E.rho w P) (hQ : E.rho w Q < 1) :
    E.delta w (P+Q) ≤ E.delta w P := by
  rcases h.lt_or_eq with h|h
  · exact delta_add_lt h
  · rw [E.delta_small w (by mist only [h,hQ]), E.delta_small w (by mist only [h,hQ])]
    mist only [h]

variable {m d : ℕ} {f g : Pt → ℂ}

omit [Mist.Ultra w.v] in
private lemma ne_of_probe {P Q}
    (hlt : feeS E m d w f P < feeS E m d w f Q) :
    f ≠ 0 := by
  rintro rfl
  simp [feeS] at hlt

lemma Sects.root_near (hf : f ∈ Sects E m d) {P Q}
    (hQ : E.rho w (Q-P) < 1) (hlt : feeS E m d w f P < feeS E m d w f Q) :
    ∃ R, f R = 0 ∧ E.rho w (R-P) < E.rho w (Q-P) := by
  obtain ⟨R,hR,c,hc,e⟩ := Sects.factor hf (ne_of_probe hlt) w
  by_contra! hn
  rw [e,e] at hlt
  apply hlt.not_ge
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => E.delta_nonneg ..)
    (fun i _ => ?_)) hc.le
  rw [show Q-R i = (P-R i) + (Q-P) by abel]
  refine delta_add_le ?_ hQ
  rw [E.rho_sub_swap w P]
  exact hn _ ((hR _).mpr ⟨i,rfl⟩)

lemma probe_of_approx {P Q}
    (hp : feeS E m d w g P < feeS E m d w g Q)
    (h1 : feeS E m d w (f-g) P < feeS E m d w g Q)
    (h2 : feeS E m d w (f-g) Q < feeS E m d w g Q) :
    feeS E m d w f P < feeS E m d w f Q := by
  mist only [feeS_ultra E m d w f g P,feeS_ultra E m d w f g Q,hp,h1,h2]

lemma Sects.split_near (hf : f ∈ Sects E m d)
    {ι : Type*} [Fintype ι] [Nonempty ι] (R : ι → Pt) {r : ℝ}
    (hc : Fintype.card ι = m^2*d)
    (hr : r < 1)
    (hsep : Pairwise fun i j => r ≤ E.rho w (R i - R j))
    (probe : ∀ i, ∃ P, E.rho w (P-R i) ≤ r ∧
      feeS E m d w f (R i) < feeS E m d w f P) :
    ∃ S : ι → Pt, SplitS E m d f S ∧
      (∀ i, E.rho w (S i - R i) < r) ∧
      (∀ i X, f X = 0 → E.rho w (X-R i) < r → X = S i) := by
  choose P hP hp using probe
  choose S hz hs using fun i => Sects.root_near hf ((hP i).trans_lt hr) (hp i)
  have close := fun i => (hs i).trans_le (hP i)
  have uniq (i j : ι) (h : E.rho w (S i - R j) < r) : i = j := by
    by_contra ne
    have t := hsep ne
    dsimp only at t
    rw [show R i - R j = (S i - R j) - (S i - R i) by abel] at t
    mist only [h,close i,t]
  have split : SplitS E m d f S :=
    ⟨hf,ne_of_probe (hp (Classical.ofNonempty)),hc,
      fun i j h => uniq i j (h.symm ▸ close j),hz⟩
  refine ⟨S,split,close,fun i X hX h => ?_⟩
  obtain ⟨j,rfl⟩ := (split.eq_zero X).mp hX
  rw [uniq j i h]

end OAI.NumberTheory.ShaFiniteness
