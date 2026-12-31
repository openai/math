module

public import OAI.NumberTheory.Langlands.Law.InkAPI
public import OAI.NumberTheory.Langlands.Law.Slots
public import OAI.NumberTheory.Langlands.ActionA.Functor
import OAI.NumberTheory.Langlands.TransverseStable
import Mathlib.Tactic.LinearCombination

/-!
# Growing frames in clubs

Given a cut containing a partial frame, one can extend the frame in an
extension until the cut is nearly filled.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
open Slots Finset

variable {K : Ac.{0}} [Tensor K] [Abel K] [Measured K]
variable {p : Bench K → Prop} {P Q R : Bench K} {X U : P.H}

namespace BExt

@[instance_reducible] def id (P : Bench K) : BExt P P where
  toModFun := .id P.S
  scales := AF.scales_id P.H

@[instance_reducible] def seq (b : BExt P Q) (c : BExt Q R) : BExt P R where
  toModFun := b.toModFun.seq c.toModFun
  scales := b.scales.seq_one c.scales

theorem exact (b : BExt P Q) : b.toAF.Exact := b.scales.exact
theorem len_eq (b : BExt P Q) (X : P.H) : len Q.H (b X) = len P.H X := b.scales.len_eq X
theorem rk_sub (b : BExt P Q) (S : Sb X) : rk (b.sub S) = rk S := b.scales.sb_eq _
theorem seq_sub (b : BExt P Q) (c : BExt Q R) (S : Sb X) :
    (b.seq c).sub S = c.sub (b.sub S) := b.exact.seq_sub c.toAF S
theorem id_sub (S : Sb X) : (id P).sub S = S := S.range_incl

end BExt


/-- Auxiliary size condition. -/
def Plenty (K : Ac.{0}) [Abel K] [Measured K] : Prop :=
  ∀ x : ℝ, 0 ≤ x → ∃ Y : K, len K Y = x

theorem Plenty.bench (h : Plenty K) (hX : 0 < len P.H X) : Plenty P.H := by
  intro x hx
  obtain ⟨Y,r⟩ := h (x / len P.H X) (div_nonneg hx hX.le)
  exact ⟨P.S X Y, by rw [P.meas.len_mul, r, mul_div_cancel₀ _ hX.ne']⟩

namespace Club

variable (club : Club p)
include club

theorem embed (hp : p P) (hP : Plenty P.H) (h : len P.H U ≤ len P.H X) :
    ∃ Q, p Q ∧ ∃ (b : BExt P Q) (e : Mor (b U) (b X)), e.Monic := by
  obtain ⟨Z,hZ⟩ := hP _ (sub_nonneg.mpr h)
  have w : len P.H (bip U Z) = len P.H X := by
    rw [Length.bip,hZ,add_sub_cancel]
  obtain ⟨Q,q,b,⟨i⟩⟩ := club.iso hp w
  exact ⟨Q,q,b,_, (b.exact.map_monic (bip.short_inl U Z).monic).seq i.hom_monic⟩

theorem hit {Y : P.H} (hp : p P) (hP : Plenty P.H)
    (f : Mor X Y) (h : len P.H U ≤ (len P.H).rk f) :
    ∃ Q, p Q ∧ ∃ (b : BExt P Q) (e : Mor (b U) (b X)), (e ≫ₐ b.map f).Monic := by
  obtain ⟨Q,q,b,e,he⟩ := club.embed hp hP (show len P.H U ≤ len P.H f.range.obj from h)
  obtain ⟨R,r,c,t,ht⟩ := club.split q (b.exact.map_monic f.ker.incl_monic)
  let d := b.seq c
  obtain ⟨s,hs⟩ := (d.exact f.short_factor).section_of_row
    ⟨t, show (c.map (b.map f.ker.incl) ≫ₐ t).IsIso from ht.symm ▸ .aid _⟩
  refine ⟨R,r,d,c.map e ≫ₐ s, ?_⟩
  conv => rhs; rhs; rw [← f.factor_incl, d.toAF.map_seq]
  erw [Mor.seq_assoc, ← Mor.seq_assoc s, hs, Mor.aid_seq]
  exact (c.exact.map_monic he).seq (d.exact.map_monic f.range.incl_monic)

theorem enlarge (hp : p P) (hP : Plenty P.H)
    {V W : Sb X} (le : V ≤ W) (g : rk V + len P.H U ≤ rk W) :
    ∃ Q, p Q ∧ ∃ (b : BExt P Q) (e : Mor (b U) (b X)),
      e.range ≤ b.sub W ∧ rk (e.range ⊔ b.sub V) = len P.H U + rk V := by
  have h : len P.H U ≤ (len P.H).rk (W.incl ≫ₐ V.proj) := by
    rw [← Sb.gap_eq_rk, gap, inf_eq_right.mpr le]
    linear_combination g
  obtain ⟨Q,q,b,e,m⟩ := club.hit hp hP _ h
  let t := e ≫ₐ b.map W.incl
  refine ⟨Q,q,b,t,Mor.range_seq_le _ _,?_⟩
  rw [b.toAF.map_seq, ← Mor.seq_assoc] at m
  have a := (len Q.H).rk_seq_add t (b.map V.proj)
  rw [Length.rk_monic _ m, ← b.exact.sub_eq_ker_proj,b.len_eq] at a
  rw [← b.rk_sub V]
  change len P.H U + rk (t.range ⊓ b.sub V) = rk t.range at a
  linear_combination rk_sup_add_rk_inf t.range (b.sub V) - a

theorem grow {ι : Type} [Fintype ι] (many : Plenty K)
    (hp : p P) {S : Finset ι} {u : ι → Mor U X} (hu : Together u S)
    (pos : 0 < len P.H U) (eq : Fintype.card ι * len P.H U = len P.H X)
    {V : Sb X} (hv : span u S ≤ V) :
    ∃ Q, p Q ∧ ∃ (b : BExt P Q) (T : Finset ι) (v : ι → Mor (b U) (b X)),
      S ⊆ T ∧ (∀ i ∈ S, v i = b.map (u i)) ∧ Together v T ∧
        span v T ≤ b.sub V ∧ rk V < rk (span v T) + len P.H U := by
  classical
  generalize hm : Fintype.card ι - #S = m
  induction m using Nat.strong_induction_on generalizing P S with
  | _ m ih =>
    rcases lt_or_ge (rk V) (rk (span u S) + len P.H U) with hl|hg
    · refine ⟨P,hp,.id P,S,u,subset_rfl, fun _ _ => rfl, hu,?_,hl⟩
      rw [BExt.id_sub]; exact hv
    obtain ⟨i,hi⟩ : ∃ i, i ∉ S := by
      by_contra! hn
      obtain rfl : S = univ := eq_univ_of_forall hn
      rw [hu.top eq] at hg
      exact (lt_add_of_pos_right _ pos).not_ge (hg.trans (rk_mono le_top))
    obtain ⟨Q,hq,b,e,he,hr⟩ := club.enlarge hp (many.bench pos) hv hg
    let w j := if j = i then e else b.map (u j)
    have hw : ∀ j ∈ S, w j = b.map (u j) :=
      fun j hj => ite_eq_right (fun he : j = i => hi (he ▸ hj))
    have hspan : span w (insert i S) = e.range ⊔ b.sub (span u S) := by
      rw [insert_span, Slots.congr w (v := fun j => b.map (u j)) hw, Slots.map u b.exact]
      simp [w]
    have kt : Together w (insert i S) := by
      rw [Together,hspan,hr,hu,card_insert_of_notMem hi,b.len_eq]
      push_cast; ring
    have lt : Fintype.card ι - #(insert i S) < m := by
      have h := card_le_univ (insert i S)
      have := card_insert_of_notMem hi
      omega
    obtain ⟨R,hR,c,T,v,hs,hv,tv,lie,last⟩ :=
      ih _ lt hq kt (by rwa [b.len_eq]) (by rwa [b.len_eq, b.len_eq]) (V := b.sub V)
        (by rw [hspan]; exact sup_le he (b.toAF.sub_mono hv)) rfl
    rw [b.rk_sub, b.len_eq] at last
    refine ⟨R,hR,b.seq c,T,v,(subset_insert ..).trans hs,?_,tv,?_,last⟩
    · intro j hj
      exact (hv j ((subset_insert ..) hj)).trans (congrArg _ (hw j hj))
    · rw [BExt.seq_sub]; exact lie

end Club
end OAI.NumberTheory.Langlands.Law
