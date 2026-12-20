module
public import OAI.NumberTheory.RankCircuits.EC.Addition
public import OAI.NumberTheory.RankCircuits.EC.Zeta

/-!
# Calculus of regular meromorphic sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace Theta

open Filter

variable {T : Theta} {d e : ℤ} {z w : Z} {S S' : Set Z} {f g : Z → ℂ}

lemma Regular.restrict (hf : T.Regular d z S f) (h : S' ⊆ S) :
    T.Regular d z S' f := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  exact ⟨_,_,_,_,a,b,fun x hx ↦ c x (h hx)⟩

lemma Regular.congr (hf : T.Regular d z S f) (h : ∀ x ∈ S, f x = g x) :
    T.Regular d z S g := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  exact ⟨_,_,_,_,a,b,fun x hx ↦ by rw [←h x hx]; exact c x hx⟩

lemma Sec.regular (hf : T.Sec d z f) : T.Regular d z S f :=
  ⟨0,0,_,_,hf.adjust (add_zero _).symm (add_zero _).symm,T.sec_const 1,by simp⟩

lemma Regular.add (hf : T.Regular d z S f) (hg : T.Regular d z S g) :
    T.Regular d z S (fun x ↦ f x + g x) := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  obtain ⟨_,_,_,_,a',b',c'⟩ := hg
  refine ⟨_,_,_,_, ((a.mul b').adjust (add_assoc ..) (add_assoc ..)).add
    ((a'.mul b).adjust (by abel) (by abel)), b.mul b',fun x hx ↦ ?_⟩

  exact ⟨mul_ne_zero (c x hx).1 (c' x hx).1, by rw [(c x hx).2,(c' x hx).2]; ring⟩

lemma Regular.neg (hf : T.Regular d z S f) : T.Regular d z S (fun x ↦ -f x) := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  exact ⟨_,_,_,_,a.neg,b,fun x hx ↦ ⟨(c x hx).1, by rw [(c x hx).2,neg_mul]⟩⟩

lemma Regular.sub (hf : T.Regular d z S f) (hg : T.Regular d z S g) :
    T.Regular d z S (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma Regular.mul (hf : T.Regular d z S f) (hg : T.Regular e w S g) :
    T.Regular (d+e) (z+w) S (fun x ↦ f x * g x) := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  obtain ⟨_,_,_,_,a',b',c'⟩ := hg
  exact ⟨_,_,_,_, (a.mul a').adjust (add_add_add_comm ..) (add_add_add_comm ..), b.mul b',
    fun x hx ↦ ⟨mul_ne_zero (c x hx).1 (c' x hx).1,
      by rw [(c x hx).2,(c' x hx).2]; ring⟩⟩

lemma Regular.inv (hf : T.Regular d z S f) (h : ∀ x ∈ S, f x ≠ 0) :
    T.Regular (-d) (-z) S (fun x ↦ (f x)⁻¹) := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  refine ⟨_,_,_,_, b.adjust ?_ ?_, a, fun x hx ↦ ?_⟩

  · simp
  · simp
  · rw [(c x hx).2]
    simp [h x hx,(c x hx).1]

lemma Regular.div (hf : T.Regular d z S f) (hg : T.Regular e w S g) (h : ∀ x ∈ S, g x ≠ 0) :
    T.Regular (d-e) (z-w) S (fun x ↦ f x / g x) := by
  simpa [sub_eq_add_neg,div_eq_mul_inv] using hf.mul (hg.inv h)

lemma Regular.translate (hf : T.Regular d z S f) (u : Z) (h : ∀ x ∈ S', x+u ∈ S) :
    T.Regular d (z+d • u) S' fun x ↦ f (x+u) * phase (d • u) x := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  refine ⟨_,_,_,_,(a.translate u).adjust rfl ?_, b.translate u,fun x hx ↦ ?_⟩
  · rw [add_smul]; exact add_add_add_comm ..
  · obtain ⟨ne,e⟩ := c _ (h x hx)
    exact ⟨mul_ne_zero ne (phase.ne_zero _ _),by rw [e,add_smul,phase.add_left]; ring⟩

lemma Regular.pull (hf : T.Regular d z S f) (n : ℤ) (h : ∀ x ∈ S', n • x ∈ S) :
    T.Regular (n^2*d) (n • z) S' fun x ↦ f (n • x) := by
  obtain ⟨_,_,_,_,a,b,c⟩ := hf
  exact ⟨_,_,_,_,(a.pull n).adjust (mul_add ..) (smul_add ..),b.pull n,
    fun x hx ↦ c _ (h x hx)⟩

/-- Meromorphic function on the elliptic curve, regular on a set. -/
def Ell (T : Theta) (s : Set Pt) (f : Pt → ℂ) :=
  T.Regular 0 0 (pr ⁻¹' s) (fun x ↦ f (pr x))

variable {s s' : Set Pt} {f g : Pt → ℂ}

lemma Ell.regular (hf : T.Ell s f) : T.Regular 0 0 (pr ⁻¹' s) (fun x ↦ f (pr x)) := hf

lemma Ell.restrict (hf : T.Ell s f) (h : s' ⊆ s) : T.Ell s' f :=
  hf.regular.restrict fun _ hx ↦ h hx

lemma Ell.congr (hf : T.Ell s f) (h : ∀ x ∈ s, f x = g x) : T.Ell s g :=
  hf.regular.congr (fun _ hx ↦ h _ hx)

lemma ell_const (T : Theta) (c : ℂ) : T.Ell s fun _ ↦ c := (T.sec_const c).regular

lemma Ell.neg (hf : T.Ell s f) : T.Ell s fun x ↦ -f x := hf.regular.neg

lemma Ell.add (hf : T.Ell s f) (hg : T.Ell s g) :
    T.Ell s fun x ↦ f x + g x := hf.regular.add hg.regular

lemma Ell.sub (hf : T.Ell s f) (hg : T.Ell s g) :
    T.Ell s fun x ↦ f x - g x := hf.regular.sub hg.regular

lemma Ell.mul (hf : T.Ell s f) (hg : T.Ell s g) :
    T.Ell s fun x ↦ f x * g x := by simpa [Ell] using hf.regular.mul hg.regular

lemma Ell.div (hf : T.Ell s f) (hg : T.Ell s g) (h : ∀ x ∈ s, g x ≠ 0) :
    T.Ell s fun x ↦ f x / g x := by
  simpa [Ell] using hf.regular.div hg.regular (fun _ hx ↦ h _ hx)

lemma Ell.pow (hf : T.Ell s f) (n : ℕ) : T.Ell s fun x ↦ f x ^ n := by
  induction n with
  | zero => simpa using T.ell_const (s := s) 1
  | succ n ih => simpa [pow_succ] using ih.mul hf

lemma Ell.sum {ι : Type*} {t : Finset ι} {f : ι → Pt → ℂ}
    (h : ∀ i ∈ t, T.Ell s (f i)) : T.Ell s fun x ↦ ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using T.ell_const (s := s) 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h _ (by simp [hj]))

lemma Ell.prod {ι : Type*} {t : Finset ι} {f : ι → Pt → ℂ}
    (h : ∀ i ∈ t, T.Ell s (f i)) : T.Ell s fun x ↦ ∏ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using T.ell_const (s := s) 1
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj ↦ h _ (by simp [hj]))

lemma Ell.translate (hf : T.Ell s f) (P : Pt) (h : ∀ x ∈ s', x+P ∈ s) :
    T.Ell s' fun x ↦ f (x+P) := by
  simpa [Ell] using hf.regular.translate P.up (S' := pr ⁻¹' s') (fun x hx ↦ by
    rw [Set.mem_preimage,map_add,pr_up]; exact h _ hx)

lemma Ell.pull (hf : T.Ell s f) (n : ℤ) (h : ∀ x ∈ s', n • x ∈ s) :
    T.Ell s' fun x ↦ f (n • x) := by
  simpa [Ell] using hf.regular.pull n (S' := pr ⁻¹' s') (fun x hx ↦ by
    rw [Set.mem_preimage,map_zsmul]; exact h _ hx)

lemma ell_of_sections {N D : Z → ℂ} (hn : T.Sec d z N) (hd : T.Sec d z D)
    (h : ∀ x, pr x ∈ s → D x ≠ 0 ∧ N x = f (pr x) * D x) : T.Ell s f :=
  ⟨_,_,_,_,hn.adjust (zero_add _).symm (zero_add _).symm,hd,h⟩

lemma Ell.sections (hf : T.Ell s f) :
    ∃ d z N D, T.Sec d z N ∧ T.Sec d z D ∧
      ∀ x, pr x ∈ s → D x ≠ 0 ∧ N x = f (pr x) * D x := by
  simpa [Ell,Regular] using hf

variable (T)

lemma ell_x (h : ∀ x ∈ s, x ≠ 0) : T.Ell s T.x := by
  refine ell_of_sections T.sec_X ((T.sec_sigma.pow 2).adjust (by simp) (by simp)) ?_
  intro u hu
  have hn := h _ hu
  exact ⟨pow_ne_zero _ (by simpa), (T.X_of_ne hn).trans (mul_comm ..)⟩

lemma ell_y (h : ∀ x ∈ s, x ≠ 0) : T.Ell s T.y := by
  refine ell_of_sections T.sec_Y ((T.sec_sigma.pow 3).adjust (by simp) (by simp)) ?_
  intro u hu
  have hn := h _ hu
  exact ⟨pow_ne_zero _ (by simpa), (T.Y_of_ne hn).trans (mul_comm ..)⟩

lemma ell_zeta (n : ℤ) (p q : Pt) (hp : ∀ x ∈ s, n • x+p ≠ 0)
    (hq : ∀ x ∈ s, x+q ≠ 0) :
    T.Ell s fun x ↦ T.zeta (n • x+p) - n * T.zeta (x+q) := by
  have hd := ((T.sec_psi p.up).pull n).mul (T.sec_psi q.up)
  refine ell_of_sections
    (((hd.withZeta n p (by intro u h; simp [h])).sub
      ((hd.residue q (by intro u h; simp [h])).const_mul n)).sec (fun _ ↦ sub_self _))
    hd (fun u hu ↦ ?_)
  constructor
  · simp [hp _ hu,hq _ hu]
  rw [T.withZeta_of_ne _ _ _ (hp _ hu),residue_eq,ite_eq_right (hq _ hu)]
  ring

lemma ell_zeta_sub (p q : Pt) (hp : ∀ x ∈ s, x+p ≠ 0) (hq : ∀ x ∈ s, x+q ≠ 0) :
    T.Ell s fun x ↦ T.zeta (x+p) - T.zeta (x+q) := by
  simpa using T.ell_zeta 1 p q (by simpa) hq

lemma ell_slope (p : Pt) (h : ∀ x ∈ s, x ≠ 0) (hp : ∀ x ∈ s, x+p ≠ 0) :
    T.Ell s fun x ↦ T.slope x p := by
  simpa [slope] using
    (T.ell_zeta_sub p 0 hp (by simpa)).sub (T.ell_const (T.zeta p))

end Theta
end OAI.NumberTheory.RankCircuits.EC
