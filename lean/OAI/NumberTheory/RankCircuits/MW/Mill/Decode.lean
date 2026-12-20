/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.RankCircuits.HX.Iso
public import OAI.NumberTheory.RankCircuits.MW.Ticket.Book
public import OAI.NumberTheory.RankCircuits.HX.Hyper
public import OAI.NumberTheory.RankCircuits.MW.Average

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Tally
set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

namespace Book

variable {I : NSA.Obj.{0}} [G.Small I]
variable (B : Book C)

def readCut (D : (Πₕ _ : I, V).Sub) (i : I) :=
  (Hom.eval (fun _ => V) i).image D

@[legal] theorem legal_readCut : Legal (fun (D : (Πₕ _ : I, V).Sub) => readCut D) := by
  unfold readCut; legal

theorem readCut_len_le (D : (Πₕ _ : I, V).Sub) :
    B.len D ≤ Scale.sum (fun i => B.len (readCut D i)) := by
  have e : D ≤ Sub.pi (readCut D) := by
    rw [Sub.le_iff]
    intro x hx
    exact (Sub.mem_pi ..).mpr fun i =>
      (Hom.eval (fun _ => V) i).mem_image_of_mem hx
  refine (B.len_mono e).trans_eq ?_
  unfold len
  rw [Sub.dim_pi (readCut D)]
  focus_sum; intro; rfl


/-- Projection coefficients recovering row i. -/
def Extracts (f : I → ((Πₕ _ : I, V) ⟶ₕ V)) (i : I) (letter : V.Aut) (c : I → (V ⟶ₕ V)) : Prop :=
  letter.hom.comp (Hom.eval (fun _ => V) i) = ∑ₕ j, (c j).comp (f j)


theorem extracts_copi [DecidableEq I]
    (m : I → I → (V ⟶ₕ V)) (i : I) (l : V.Aut) (c : I → (V ⟶ₕ V))
    (extract : ∀ k, ∑ₕ j, (c j).comp (m j k) = if i = k then l.hom else 0)
    (lm : Legal m := by legal) (lc : Legal c := by legal) :
    Extracts (fun j => Hom.copi (m j)) i l c := by
  unfold Extracts
  refine Hom.pi_left_ext (fun k => ?_)
  rw [Hom.sum_comp _ (by legal)]
  calc
    _ = if i = k then l.hom else 0 := by
      split
      · subst k; ext; simp (disch := licit)
      · rename_i ne; ext; simp; exact Hom.eval_single_of_ne ne
    _ = _ := by
      rw [← extract]
      refine Hom.sum_congr fun j => ?_
      ext; simp (disch := licit)

theorem extract_bound {f : I → ((Πₕ _ : I, V) ⟶ₕ V)} {i} {letter : V.Aut} {c : I → (V ⟶ₕ V)}
    (e : Extracts f i letter c)
    (D : (Πₕ _ : I, V).Sub) (A : V.Sub)
    (ok : ∀ j, (f j).image D ≤ A)
    (lf : Legal f := by legal) (lc : Legal c := by legal) :
    B.leak (readCut D i) (letter.preimage A) ≤
      Scale.sum (fun j => B.leak ((c j).image A) A) := by
  have le : letter.image (readCut D i) ≤ ⋁ₕ j, (c j).image A := by
    rw [readCut, ← Hom.image_comp, e, Sub.le_iff]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
    rw [Hom.sum_apply (by legal)]
    refine Sub.sum_mem_join ?_
    intro j; rw [Hom.comp_apply]
    exact (c j).mem_image_of_mem (ok j ((f j).mem_image_of_mem hy))
  unfold leak
  rw [← Hom.leak_image]
  refine (div_le_div_of_nonneg_right ((Sub.leak_mono_left le _).trans
    (Sub.join_leak _ _)) B.unit_pos.le).trans_eq ?_
  focus_sum; intro; rfl


/-- Spill charge is negligible whenever the measurements fit. -/
structure Decodes (s : G.R) (f : I → ((Πₕ _ : I, V) ⟶ₕ V)) (A : V.Sub) (U : I → V.Sub) : Prop where
  legal : Legal f
  rows : Legal U
  spill (D : (Πₕ _ : I, V).Sub) (ok : ∀ j, (f j).image D ≤ A) (i) :
    B.leak (readCut D i) (U i) ≤ₐ[s] 0

theorem decodes_of_coeff
    {f : I → ((Πₕ _ : I, V) ⟶ₕ V)} {A : V.Sub} {letter : I → V.Aut}
    (small : G.res (hcard I) ≼ₐ[B.r] 1)
    (e : ∀ i, ∃ c, Legal c ∧ Extracts f i (letter i) c ∧
      ∀ j, B.leak ((c j).image A) A ≤ₐ[B.r] 0)
    (lf : Legal f := by legal) (ll : Legal letter := by legal) :
    B.Decodes B.r f A (fun i => (letter i).preimage A) where
  legal := lf
  rows := by legal
  spill D ok i := by
    obtain ⟨c,lc,x,h⟩ := e i
    refine (AlmostLE.of_le (B.extract_bound x D A ok)).trans ?_
    focus_sum
    exact h

include B in
theorem separates_of_coeff
    {f : I → ((Πₕ _ : I, V) ⟶ₕ V)}
    (e : ∀ i, ∃ l c, Legal c ∧ Extracts f i l c)
    {D : (Πₕ _ : I, V).Sub} (zero : ∀ j, (f j).image D ≤ ⊥) (lf : Legal f := by legal) :
    D = ⊥ := by
  have h (i) : B.len (readCut D i) ≤ 0 := by
    obtain ⟨l,c,lc,x⟩ := e i
    have z := B.extract_bound x D ⊥ zero
    simpa [len,leak,Iso.preimage_eq] using z
  have u := (B.readCut_len_le D).trans (show Scale.sum (fun i => B.len (readCut D i)) ≤ 0 by
    focus_sum; exact h)
  apply Eq.symm
  refine Sub.eq_of_le_of_dim_ge bot_le ?_
  rw [Sub.dim_bot]; cash only [u] unfold [len]

namespace Decodes

variable {B}
variable {s : G.R}
variable {f g : I → ((Πₕ _ : I, V) ⟶ₕ V)} {A Z : V.Sub} {U Q : I → V.Sub}

theorem enlarge (h : B.Decodes s f A U) {t : G.R}
    (m : t ≼ₐ[s] 1)
    (spill : ∀ i, B.leak (U i) (Q i) ≤ₐ[t] 0)
    (lq : Legal Q := by legal) : B.Decodes t f A Q := by
  refine ⟨h.legal,lq,?_⟩
  intro D ok i
  have l : B.leak (readCut D i) (Q i) ≤ B.leak (readCut D i) (U i) + B.leak (U i) (Q i) := by
    rw [leak,leak,leak,← add_div]
    exact div_le_div_of_nonneg_right (Sub.leak_triangle ..) B.unit_pos.le
  trop -triggers only [l,h.spill D ok i,spill i,m]

section
variable [HFinite I] [Nonempty I]

/-- Budget from two accurate families of measurements. -/
theorem joint
    (u : V.Sub)
    (dc : B.Decodes s f A (fun _ => u))
    (dd : B.Decodes s g Z Q)
    (D : (Πₕ _ : I, V).Sub)
    (exact_f : ∀ i, (f i).image D ≤ A)
    (exact_g : ∀ i, (g i).image D ≤ Z) :
    avg (fun i => B.leak u (Q i)) - B.len u + B.len D / G.res (hcard I) ≤ₐ[s] 0 := by
  have len_le : B.len D / G.res (hcard I) ≤ avg (fun i => B.len (readCut D i)) := by
    rw [div_le_iff₀' (G.small_card_pos I),← sum_avg _ (by legal)]
    exact B.readCut_len_le D
  refine (AlmostLE.of_le (add_le_add le_rfl len_le)).trans ?_
  have : Legal Q := dd.rows
  focus_sum; intro i
  have e (x : V.Sub) : B.leak u (Q i) - B.len u + B.len x ≤
      B.leak x u + B.leak x (Q i) := by
    cash only [x.dim_le_add_leak (u ⊓ Q i),x.leak_inf u (Q i),
      Sub.leak_mono_left (show x ⊓ u ≤ x from inf_le_left) (Q i)]
      unfold [leak,len,Sub.leak]
  trop -triggers only [e (readCut D i),dc.spill D exact_f i,dd.spill D exact_g i]

/-- Probe against a half measurement family. -/
theorem probe
    (u v : V.Sub)
    (dc : B.Decodes s f A (fun _ => u))
    (dd : B.Decodes s g Z (fun _ => v))
    (D : (Πₕ _ : I, V).Sub)
    (exact_f : ∀ i, (f i).image D ≤ A) :
    B.leak u v - B.len u + B.len D / G.res (hcard I) ≤ₐ[s]
      avg (fun i => B.leak D ((g i).preimage Z)) := by
  have : Legal g := dd.legal
  let K := D ⊓ (⋀ₕ i, (g i).preimage Z)
  have drop :
      (B.len D - B.len K) / G.res (hcard I) ≤
        avg (fun i => B.leak D ((g i).preimage Z)) := by
    rw [div_le_iff₀' (G.small_card_pos I),← sum_avg _ (by legal)]
    unfold K; rw [← B.leak_inf,leak]
    refine (div_le_div_of_nonneg_right (D.leak_meet _ (by legal)) B.unit_pos.le).trans_eq ?_
    focus_sum; intro; rfl
  have j := joint u dc dd K
    (fun i => ((f i).image_mono inf_le_left).trans (exact_f i))
    (fun i => Hom.image_le.mpr (inf_le_right.trans (Sub.meet_le _ i)))
  rw [sub_div] at drop
  tally_trop only [drop,j]

theorem energy
    (letter : I → V.Aut) (ll : Legal letter)
    (dc : B.Decodes s f A (fun _ => A))
    (dd : B.Decodes s g A (fun i => (letter i).preimage A))
    (D : (Πₕ _ : I, V).Sub)
    (exact_f : ∀ i, (f i).image D ≤ A) (exact_g : ∀ i, (g i).image D ≤ A) :
    avg (fun i => B.leak ((letter i).image A) A) ≤ₐ[s] B.len A - B.len D / G.res (hcard I) := by
  have e : avg (fun i => B.leak ((letter i).image A) A) =
      avg (fun i => B.leak A ((letter i).preimage A)) := by
    focus_sum; intro; rw [leak,leak,Hom.leak_image]
  rw [e]; trop only [joint A dc dd D exact_f exact_g]

end
end Decodes
end Book
end OAI.NumberTheory.RankCircuits.MW
