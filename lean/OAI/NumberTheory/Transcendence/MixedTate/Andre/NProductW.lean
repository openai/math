module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NTriple
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NSegrePol

/-! # Weyl on products -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

variable {X Y : SP} {L : X.H ℚ 2} {M : Y.H ℚ 2} {P : (X.prod Y).H ℚ 2}
  {i j k : ℤ}

namespace Sl

open Module Analytic.Kahler

attribute [local instance 100] LieRing.ofAssociativeRing

section Hom

variable {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]

lemma W_bilin (hl : HL L) (S : LefTriple ℚ A) (T : LefTriple ℚ B)
    (v : ∀ i, X.H ℚ i →ₗ[ℚ] A →ₗ[ℚ] B)
    (hh : ∀ i x y, T.h (v i x y) - v i x (S.h y) = ((i : ℚ)-X.dim) • v i x y)
    (he : ∀ i x y, T.e (v i x y) - v i x (S.e y) = v _ (cupH rfl L x) y)
    (d : i+j = 2 * X.dim) (x : X.H ℚ i) (y : A) :
    T.weyl (v i x y) = v j (W L d x) (S.weyl y) := by
  let P := prod S T
  let w (i) : X.H ℚ i →ₗ[ℚ] End ℚ (A × B) :=
    ((v i).compl₂ (LinearMap.fst ..)).compr₂ (LinearMap.inr ..)
  have hw : P.adjoint.weyl (w i x) = w j (W L d x) := by
    refine W_map hl _ _ ?_ ?_ d x
    · intro i x
      refine LinearMap.ext (fun z => Prod.ext ?_ (hh i x z.1))
      change S.h 0 - 0 = ((i : ℚ)-X.dim) • (0 : A)
      simp
    · intro i x
      refine LinearMap.ext (fun z => Prod.ext ?_ (he i x z.1))
      change S.e 0 - 0 = 0
      simp
  have ha (z) : (P.weyl z).1 = S.weyl z.1 :=
    P.weyl_intertwine S (LinearMap.fst ℚ A B) (fun _ => rfl) (fun _ => rfl) z
  have hb (z) : (P.weyl z).2 = T.weyl z.2 :=
    P.weyl_intertwine T (LinearMap.snd ℚ A B) (fun _ => rfl) (fun _ => rfl) z
  change T.weyl (w i x (y,0)).2 = _
  rw [← hb, P.weyl_adjoint, hw]
  change v j _ (P.weyl (y,0)).1 = _
  rw [ha]

end Hom

def Bx (X Y : SP) (i : ℤ) :
    X.H ℚ i →ₗ[ℚ] Total Y →ₗ[ℚ] Total (X.prod Y) :=
  (DirectSum.toModule _ _ _ (fun _ => ((box rfl).compr₂ (incl _)).flip)).flip

lemma Bx_incl (d : i+j=k) (x : X.H ℚ i) (y : Y.H ℚ j) :
    Bx X Y i x (incl j y) = incl k (box d x y) := by
  subst k
  simp [Bx,incl]

lemma Bx_h (x : X.H ℚ i) (y : Total Y) :
    h _ (Bx X Y i x y) - Bx X Y i x (h _ y) = ((i : ℚ)-X.dim) • Bx X Y i x y := by
  induction y using total_ind with
  | zero => simp
  | add _ _ a b => simp only [map_add, add_sub_add_comm, a, b, smul_add]
  | inc j y =>
    rw [Bx_incl rfl, h_incl, h_incl, map_smul, Bx_incl rfl, dim_prod]
    push_cast
    module

lemma Bx_e (d : P = pb (X.fst Y) L + pb (X.snd Y) M) (x : X.H ℚ i) (y : Total Y) :
    e P (Bx X Y i x y) - Bx X Y i x (e M y) = Bx X Y _ (cupH rfl L x) y := by
  induction y using total_ind with
  | zero => simp
  | add _ _ a b => simp only [map_add, add_sub_add_comm, a, b]
  | inc j y =>
    have l : 2+i+j = 2+(i+j) := by omega
    have r : i+(2+j) = 2+(i+j) := by omega
    rw [e_incl M rfl, Bx_incl rfl, Bx_incl r, Bx_incl l, e_incl P rfl, d,
      map_add, LinearMap.add_apply, map_add, cup_left_box rfl rfl l,
      cup_right_box (by simp) rfl rfl r, add_sub_cancel_right]

lemma W_incl (hl : HL L) (d : i+j = 2 * X.dim) (x : X.H ℚ i) :
    (triple hl).weyl (incl i x) = incl j (W L d x) :=
  W_map hl _ incl (fun _ => h_incl) (fun _ => e_incl _ rfl) d x

end Sl

open Sl

lemma W_box (hl : HL L) (hm : HL M) (hp : HL P)
    (d : P = pb (X.fst Y) L + pb (X.snd Y) M)
    {a b c : ℤ} (hx : i+a = 2 * X.dim) (hy : j+b = 2 * Y.dim)
    (hz : k+c = 2 * (X.prod Y).dim) (m : i+j=k)
    (x : X.H ℚ i) (y : Y.H ℚ j) :
    W P hz (box m x y) = box (by have := dim_prod X Y; omega) (W L hx x) (W M hy y) := by
  apply incl_inj
  rw [← W_incl hp, ← Bx_incl, ← Bx_incl, ← W_incl hm]
  exact W_bilin hl (triple hm) (triple hp) (Bx X Y) (fun _ => Bx_h) (fun _ => Bx_e d)
    hx x (incl j y)

lemma W_segre [Kit] {e : X.Emb} {f : Y.Emb}
    (l : e.Polarity L) (m : f.Polarity M) (p : (e.segre f).Polarity P)
    {a b c : ℤ} (hx : i+a = 2 * X.dim) (hy : j+b = 2 * Y.dim)
    (hz : k+c = 2 * (X.prod Y).dim) (t : i+j=k) :
    ∃ r : ℚ, r ≠ 0 ∧ ∀ x y, W P hz (box t x y) =
      r • box (by have := dim_prod X Y; omega) (W L hx x) (W M hy y) := by
  obtain ⟨u,v,hu,hv,d⟩ := segre_split l m p
  refine ⟨_ * _, mul_ne_zero (zpow_ne_zero ((X.dim : ℤ) - i) hu)
    (zpow_ne_zero ((Y.dim : ℤ) - j) hv), fun x y => ?_⟩
  rw [W_box (pol_hl (pol_smul l _ hu)) (pol_hl (pol_smul m _ hv)) (pol_hl p) d hx hy,
    W_scale (pol_hl l) hu, W_scale (pol_hl m) hv,
    map_smul (box _), LinearMap.smul_apply, map_smul, smul_smul]

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back
