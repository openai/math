module

public import OAI.NumberTheory.ShaFiniteness.Spec.Term
public import OAI.NumberTheory.ShaFiniteness.Spec.Reduction
import OAI.NumberTheory.ShaFiniteness.Spec.Follow
import OAI.NumberTheory.ShaFiniteness.Spec.Light
import OAI.NumberTheory.ShaFiniteness.Green.Local
import OAI.NumberTheory.RankCircuits.EC.Metric

/-!
# Making a switch and verifying its shift property
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]
    {B : Arena E u K} {M : Type}

structure Table (S : Switch B M) (t : u.Index → Term E)
    (β : u.Index → M → ℤ) : Prop where
  z : S.z = fun i => (t i).z
  coeff : S.β = β

lemma Pole.table {Z b} (p : Pole B Z b)
    {ι : Type} [Finite ι] (L : ι → Amb) [∀ i, NumberField (L i)]
    (sm : Nat.card ι ≤ u.d+1) (r : ∀ i, Ready B (L i))
    (t) (hp : ∀ j, Term.Proper u Z K j (t j)) (h : ∀ j, ∃ i, (t j).Over (L i))
    (β : u.Index → M → ℤ) (hb : ∀ j m, |β j m| ≤ u.r) :
    ∃ S : Switch B M, Table S t β := by
  refine ⟨⟨β,hb,fun j => (t j).z,?_,fun j _ => (hp j).height _,
    b,p.mem,p.tors,p.avoid,fun j _ => p.add _ ((hp j).used _),
    light t L sm r h,?_⟩,rfl,rfl⟩
  · intro j σ
    obtain ⟨i,hi⟩ := h j
    exact (hi.mono (r i).le).mem (hp j) σ
  · intro q hq w τ j
    obtain ⟨i,hi⟩ := h j
    exact hi.follows (r i) hq w τ

/-- Reduction after subtracting the local center. -/
def Stamp {q} (e : Pad q) (T : Twist E) (P : Pt) (x : u.Γ) : Prop :=
  red E e (P - T.ctr e) = red E e (mark x)

lemma Stamp.transfer {e : Pad B.p} {T : Twist E} {P : Pt} {x : u.Γ} (h : Stamp e T P x)
    (c : Centered B) (σ : Gal(K/ℚ)) :
    Stamp ((above σ).trans e) T (T.twist (above σ)⁻¹ P) ((B.action σ).symm x) := by
  rw [Stamp, red_eq] at h ⊢
  change E.rho (wact (.fin e) (above σ)) _ < _
  rw [rho_wact, map_sub, ← T.sub_twist, T.twist_twist_inv, T.twist_ctr,
    ← c.act σ, AddEquiv.apply_symm_apply]
  exact h

omit [IsGalois ℚ K] in
lemma vertical_res {q} (e : Pad q) (σ : Gal(K/ℚ)) :
    padRes K ((above σ).trans e) = (padRes K e).comp σ :=
  RingHom.ext fun x => congrArg e (covers_above σ x)

theorem Table.shift {S : Switch B M} {t β}
    (h : Table S t β) (c : Centered B)
    (e : Pad B.p) (σ : Gal(K/ℚ)) (tag sh : M → u.Γ)
    (v w : u.Index → u.Γ)
    (sv : ∀ i, Stamp ((above σ).trans e) (t i).T (t i).ver (v i))
    (sw : ∀ i, Stamp e (t i).T (t i).hor (w i))
    (hv : ∀ m, tag m = ∑ i, β i m • v i)
    (hw : ∀ m, sh m = ∑ i, β i m • w i) :
    S.CanShift (padRes K e) σ tag sh := by
  refine ⟨fun i => v i - (B.action σ).symm (w i),
    ⟨(above σ).trans e,RingHom.congr_fun (vertical_res e σ),?_⟩,
    B.action σ, ?_⟩
  · intro i
    rw [h.z, c.iso, E.delta_good _ B.p_good, ← red_eq, map_sub, map_sub,
      ← sv i, ← (sw i).transfer c σ, ← map_sub, sub_sub_sub_cancel_right]
    rfl
  · intro m
    rw [h.coeff, hv, hw]
    simp only [smul_sub, Finset.sum_sub_distrib, map_neg, map_sub, map_sum,
      map_zsmul, AddEquiv.apply_symm_apply]
    abel

end OAI.NumberTheory.ShaFiniteness.Spec
