module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Peak
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Hub.Taper
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Window

/-!
# Tapes: signals for tents with radius cutoff

Raise query temperatures, then apply shifted-list and loosen.
The result is independent of representation and temperature once
high enough. We use 'eventually in temperature, eventually in node'.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter
open scoped Classical

namespace Hub

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {l : ℕ}
    {H : Hub B p} {A : Node p}
    {R S : ℝ} {f g : Image}

lemma Valid.cool (v : Valid H A R f) (w : Valid H A R g)
    {t} (ht : 0 ≤ t) (h : f = g - flat t) :
    loosen t (H.query A l R g) = H.query A l R f := by
  subst f
  apply test_ext
  intro x
  rw [loosen,floorQ,sees_drop,query,query,(v.weave l).sees,(w.weave l).sees]
  simp only [Knows,qc,lit_sub_flat _ _ _ _ ht,
    (H.glass A).peel_iff (w.fit _) ht,forall_and]
  apply and_congr_left'
  constructor
  · intro k i
    exact Low.comp k (labOf A.s) ⟨fun z => z.coeff i,True.intro⟩
  exact floor_assemble

abbrev strip (H : Hub B p) (l) (R : ℝ) (s : Sheetlet) (t : ℝ) (A : Node p) :=
  loosen t (H.raw A l R (s.heat t))

variable (H)

lemma strip_ok (l) (hr : 0 < R) (s : Sheetlet) :
    ∀ᶠ t in atTop, Signal H (film p R (peak p s)) (H.strip l R s t) := by
  filter_upwards [eventually_ge_atTop 0,s.high p] with t ht h
  apply (H.loosen_signal l hr (s.heat t) ht).congr
  intro i
  rw [film,← lit_sub_flat _ _ _ _ ht,← lit_pos]
  exact lit_congr p h R i

lemma strip_down (l) (hr : 0 < R) (s : Sheetlet) {a b : ℝ} (ha : 0 ≤ a) (le : a ≤ b) :
    ∀ᶠ A in big p, H.strip l R s b A ≤ H.strip l R s a A := by
  filter_upwards [H.ev_uses hr (s.heat a),H.ev_uses hr (s.heat b)] with A u v
  unfold strip
  conv_lhs => arg 1; rw [← sub_add_cancel b a]
  rw [← loosen_more _ _ ha]
  apply loosen_mono
  apply le_by
  intro m x hx
  refine u.reason hx _ ?_ (fun _ _ i j => i.add j)
  intro r k y hy
  have ok := u.valid r k
  obtain ⟨z,h,rfl⟩ := Finset.mem_image.mp k
  have j : z.heat b ∈ (s.heat b).rows := Finset.mem_image_of_mem _ h
  rw [← ok.cool (v.valid _ j) (sub_nonneg.mpr le)
    (by ext; simp only [Row.heat,Pi.add_apply,flat,Pi.sub_apply]; ring)] at hy
  exact looser_one (Q := H.raw A l R (s.heat b)) (biller A l z.k) (fun _ => v.speak j) hy

lemma strip_mono (l) (hr : 0 < R) (s w : Sheetlet)
    (h : ∀ i : Fin l, film p R (peak p s) i ≤ᵐ[rays] film p R (peak p w) i) :
    ∀ᶠ t in atTop, ∀ᶠ A in big p, H.strip l R s t A ≤ H.strip l R w t A := by
  filter_upwards [H.strip_ok l hr s, H.strip_ok l hr (s.union w)] with t a b
  filter_upwards [a.sheet,b.sheet,H.ev_uses hr (s.heat t),H.ev_uses hr (w.heat t),
    H.ev_uses hr ((s.union w).heat t)] with A a b u v k
  simp only [peak_union] at b
  have b' := b.congr (g := film p R (peak p s)) fun i => by
    rw [film,lit_inf]
    exact (h i).mono fun _ j => min_eq_left j
  rw [← b'.eq a (loosen_mono t (u.mono k (Finset.image_mono _ Finset.subset_union_left)))]
  exact loosen_mono t (v.mono k (Finset.image_mono _ Finset.subset_union_right))

structure Tape (l) (R : ℝ) (f : Image) (U : Family B p l) : Prop where
  signal : Signal H (film p R f) U
  plays (s) : peak p s = f → ∀ᶠ t in atTop, ∀ᶠ A in big p, U A = H.strip l R s t A

def tape (l) (R : ℝ) (f : Image) := Classical.epsilon (H.Tape l R f)

lemma good (l) (hr : 0 < R) (hf : Tent f) : H.Tape l R f (H.tape l R f) := by
  suffices ∃ U, H.Tape l R f U from Classical.epsilon_spec this
  obtain ⟨s,rfl⟩ := hf.encode p
  obtain ⟨a,ha,h⟩ := ((eventually_ge_atTop 0).and (H.strip_ok l hr s)).exists
  refine ⟨_,h,fun w e => ?_⟩
  filter_upwards [eventually_ge_atTop a, H.strip_ok l hr w,
    H.strip_mono l hr w s (by rw [e]; intro; exact .rfl)] with b le k u
  rw [e] at k
  filter_upwards [h.sheet,k.sheet,u,H.strip_down l hr s ha le] with A v k i j
  exact (k.eq v (i.trans j)).symm

lemma tape_mono (hr : 0 < R) (hf : Tent f) (hg : Tent g)
    (le : ∀ i : Fin l, film p R f i ≤ᵐ[rays] film p R g i) :
    ∀ᶠ A in big p, H.tape l R f A ≤ H.tape l R g A := by
  obtain ⟨s,rfl⟩ := hf.encode p
  obtain ⟨w,rfl⟩ := hg.encode p
  obtain ⟨_,u,v,k⟩ := (((H.good l hr hf).plays s rfl).and
    (((H.good l hr hg).plays w rfl).and (H.strip_mono l hr s w le))).exists
  filter_upwards [u,v,k] with _ i j l
  rwa [i,j]


lemma tape_cut (l) (hr : 0 < R) (hf : Tent f) (le : R ≤ S) :
    ∀ᶠ A in big p, H.tape l R f A ≤ H.tape l S f A := by
  obtain ⟨s,e⟩ := hf.encode p
  have hs := hr.trans_le le
  obtain ⟨t,a,b⟩ := (((H.good l hr hf).plays s e).and ((H.good l hs hf).plays s e)).exists
  filter_upwards [a,b,H.ev_uses hr (s.heat t),H.ev_uses hs (s.heat t)] with _ i j u v
  rw [i,j]
  apply loosen_mono
  apply le_by
  intro m x hx
  refine v.reason hx _ ?_ (fun _ _ a b => a.add b)
  intro r k _ hy
  refine u.speak k (hy.mono ((u.valid r k).mono (v.valid r k) ?_))
  intro z
  refine .of_forall fun x => ?_
  by_cases h : radius x ≤ R
  · simp [film,lit_apply,h,h.trans le]
  · rw [film,lit_apply,ite_eq_right h]
    exact lit_nonneg ..

lemma tape_peel (l) (hr : 0 < R) (hf : Tent f) {d} (hd : 0 ≤ d) :
    ∀ᶠ A in big p, H.tape l R (peel d f) A = loosen d (H.tape l R f A) := by
  obtain ⟨s,rfl⟩ := hf.encode p
  obtain ⟨t,a,b⟩ := (((H.good l hr hf).plays s rfl).and
    ((tendsto_atTop_add_const_right atTop d tendsto_id).eventually
      ((H.good l hr (hf.peel hd)).plays _ (peak_peel p s hd)))).exists
  filter_upwards [a,b] with _ i j
  rw [j,i,strip,heat_twice,id_eq,neg_add_eq_sub,add_sub_cancel_right,strip,loosen_more _ _ hd]

lemma tape_beam (l) (hr : 0 < R) (hf : Beam f) :
    ∀ᶠ A in big p, H.tape l R (f ⊔ 0) A = H.query A l R f := by
  obtain ⟨t,ht,h⟩ := ((eventually_ge_atTop 0).and
    ((H.good l hr hf.tent).plays _ (peak_lone p hf))).exists
  filter_upwards [h,H.ev_valid hr hf,H.ev_valid hr (hf.add t),H.ev_uses hr (lone (hf.add t))]
    with _ i a b u
  have e : (lone hf).heat t = lone (hf.add t) := Sheetlet.ext (Finset.image_singleton ..)
  rw [i,strip,e,u.lone,a.cool b ht (add_sub_cancel_right ..).symm]

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
