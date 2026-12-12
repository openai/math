module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.ROne
import OAI.NumberTheory.Transcendence.Groups.Hodge.ShortOpposed
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-!
# The mixed Hodge structure of a 1-motive

We prove opposition using the isomorphism of real vector spaces in
`bijective_both`. Here `pv` is the period vector (in Lie algebra of
the semiabelian variety) projected to the Lie algebra of the abelian
part. A pair composed of an ordinary period vector and a conjugate
projected one fully determines an element of W_{-1}; likewise, it
lets us construct such elements and prove the complementarity
statements required for opposition.

The proof of the isomorphism:

* The period vector on W_{-2} ranges over the toric subspace, which
  is spanned by periods of the torus.
* On W_{-1}, the projected period and conjugate projected period can
  be prescribed independently: one first prescribes them equal (using
  real spanning of the period lattice in Lie A); then uses the
  anti-linearity of the second entry to separate them.
* Together these allow prescribing the full period vector and the other
  projected one. Comparing dimensions yields the isomorphism.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.OneMotive.Frame

open AGp Groups

variable {M : OneMotive qbar} {n : Type} (f : M.Frame n)

lemma W_neg_one :
    f.W (-1) = Submodule.span ℂ (f.vec '' {x | x.u = 0}) := by simp [W]

lemma W_neg_two :
    f.W (-2) = Submodule.span ℂ
      (f.vec '' {x | x.u = 0 ∧ M.semi.p.d qbarPt x.log = 0}) := by simp [W]

lemma W_mono : Monotone f.W := by
  intro i j h
  unfold W
  split_ifs <;> try omega
  all_goals try exact le_top
  all_goals try exact bot_le
  all_goals try exact le_rfl
  exact Submodule.span_mono (Set.image_mono (fun _ hx => hx.1))

lemma W_step : f.W (-2) ≤ f.W (-1) := W_mono f (by decide)

lemma rat_vec (x : M.Lattice) : IsRationalPoint ℚ (f.vec x) := by
  intro σ _
  ext i
  change σ (f.vec x i) = _
  simp [vec_apply]

lemma W_defined (w : ℤ) : DefinedOver ℚ (SetLike.coe (f.W w)) := by
  have h (s : Set M.Lattice) : DefinedOver ℚ (f.vec '' s) := by
    rintro σ hσ _ ⟨x,hx,rfl⟩
    rw [f.rat_vec x σ hσ]
    exact Set.mem_image_of_mem _ hx
  unfold W
  split_ifs
  · exact definedOver_sub_top
  · exact (h _).sub_span
  · exact (h _).sub_span
  · exact definedOver_sub_bot

lemma W_star {w : ℤ} {x : n → ℂ} (hx : x ∈ f.W w) : star x ∈ f.W w :=
  f.W_defined w Complex.conjAe.toRingEquiv (fun _ => by simp) hx

lemma vec_incl_mem (x : M.G.lattice qbarPt) :
    f.vec (Lambda.incl _ _ _ x) ∈ f.W (-1) := by
  rw [W_neg_one]
  exact Submodule.subset_span (Set.mem_image_of_mem _ (Lambda.u_incl ..))

lemma W_neg_one' :
    f.W (-1) = Submodule.span ℂ (Set.range (f.vec ∘ Lambda.incl _ _ _)) := by
  apply le_antisymm
  · rw [W_neg_one]
    apply Submodule.span_mono
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,rfl⟩ := (Lambda.exact_incl_uLinear _ _ _ x).mp hx
    exact ⟨y,rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    exact f.vec_incl_mem x

open scoped TensorProduct
open Module

variable [Fintype n]

omit [Fintype n] in
lemma finrank_W_neg_one_le [ExpTheory] :
    finrank ℂ (f.W (-1)) ≤ finrank ℤ (M.G.lattice qbarPt) := by
  let g := f.vec ∘ₗ Lambda.incl _ _ _
  have h : f.W (-1) ≤ LinearMap.range (g.liftBaseChange ℂ) := by
    rw [W_neg_one', Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    exact ⟨1 ⊗ₜ x, one_smul ℂ (g x)⟩
  apply (Submodule.finrank_mono h).trans
  exact ((g.liftBaseChange ℂ).finrank_range_le).trans finrank_baseChange.le

variable [DecidableEq n]

def pv : (n → ℂ) →ₗ[ℂ] M.semi.A.Lie qbarPt := M.semi.p.d qbarPt ∘ₗ f.period

lemma pv_eq_zero_of_mem {x : n → ℂ} (hx : x ∈ f.W (-2)) : f.pv x = 0 := by
  suffices f.W (-2) ≤ LinearMap.ker f.pv from this hx
  rw [W_neg_two, Submodule.span_le]
  rintro _ ⟨x,hx',rfl⟩
  simpa [pv] using hx'.2

variable [ExpTheory]

omit [Fintype n] [DecidableEq n] in
lemma vec_i_mem (x : M.semi.T.lattice qbarPt) :
    f.vec (Lambda.incl _ _ _ (M.semi.i.dZ qbarPt x)) ∈ f.W (-2) := by
  rw [W_neg_two]
  refine Submodule.subset_span (Set.mem_image_of_mem _ ⟨rfl,?_⟩)
  exact M.semi.seq.zero_d _

lemma map_period_torus : (f.W (-2)).map f.period = LinearMap.ker (M.semi.p.d qbarPt) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact f.pv_eq_zero_of_mem hx
  rw [(M.semi.seq.exact_d qbarPt).linearMap_ker_eq, ← Submodule.map_top,
    ← (M.semi.torus.balanced qbarPt).span, Submodule.map_le_iff_le_comap, Submodule.span_le]
  intro x hx
  exact ⟨_, f.vec_i_mem ⟨x,hx⟩, by simp⟩

lemma pv_real (a : M.semi.A.Lie qbarPt) :
    ∃ x ∈ f.W (-1), star x = x ∧ f.pv x = a := by
  have ha : a ∈ Submodule.span ℝ (SetLike.coe (M.semi.A.lattice qbarPt)) := by
    rw [M.semi.av.span_lattice]
    trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x,hx⟩ := M.semi.surj_dZ qbarPt ⟨a,ha⟩
    exact ⟨_, f.vec_incl_mem x, star_vec .., by
      simpa [pv] using congrArg Subtype.val hx⟩
  | zero => exact ⟨0, zero_mem _, star_zero _, map_zero _⟩
  | add _ _ _ _ h h' =>
    obtain ⟨x,hx,hs,rfl⟩ := h
    obtain ⟨y,hy,ht,rfl⟩ := h'
    exact ⟨_, add_mem hx hy, by rw [star_add, hs, ht], map_add ..⟩
  | smul r _ _ h =>
    obtain ⟨x,hx,hs,rfl⟩ := h
    exact ⟨_, (f.W _).smul_mem (r : ℂ) hx, by simp [star_smul, hs], by rw [map_smul, Complex.coe_smul]⟩

lemma pv_pair (a b : M.semi.A.Lie qbarPt) :
    ∃ x ∈ f.W (-1), f.pv x = a ∧ f.pv (star x) = b := by
  obtain ⟨u,hu,su,pu⟩ := f.pv_real ((2 : ℂ)⁻¹ • (a+b))
  obtain ⟨v,hv,sv,pv⟩ := f.pv_real (Complex.I⁻¹ • (2 : ℂ)⁻¹ • (a-b))
  refine ⟨_, add_mem hu ((f.W _).smul_mem Complex.I hv), ?_, ?_⟩
  · rw [map_add, map_smul, pu, pv, smul_inv_smul₀ Complex.I_ne_zero]
    module
  · rw [star_add, star_smul, su, sv, map_add, map_smul, pu, pv]
    rw [show star Complex.I = -Complex.I from Complex.conj_I, neg_smul,
      smul_inv_smul₀ Complex.I_ne_zero]
    module

lemma exists_both (v : M.G.Lie qbarPt) (a : M.semi.A.Lie qbarPt) :
    ∃ x ∈ f.W (-1), f.period x = v ∧ f.pv (star x) = a := by
  obtain ⟨x,hx,px,sx⟩ := f.pv_pair (M.semi.p.d qbarPt v) a
  have h : v - f.period x ∈ (f.W (-2)).map f.period := by
    rw [map_period_torus, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact px.symm
  obtain ⟨t,ht,pt⟩ := h
  exact ⟨_, add_mem (f.W_step ht) hx, by rw [map_add, pt, sub_add_cancel],
    by rw [star_add, map_add, f.pv_eq_zero_of_mem (f.W_star ht), sx, zero_add]⟩

omit [ExpTheory] in
def both : (f.W (-1)) →ₗ[ℝ] M.G.Lie qbarPt × M.semi.A.Lie qbarPt where
  toFun x := (f.period x, f.pv (star x.val))
  map_add' := by intros; simp
  map_smul' := by intros; simp [star_smul]

lemma bijective_both : Function.Bijective f.both := by
  have hs : Function.Surjective f.both := by
    rintro ⟨v,a⟩
    obtain ⟨x,hx,h⟩ := f.exists_both v a
    exact ⟨⟨x,hx⟩, Prod.ext h.1 h.2⟩
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hs,hs⟩
  apply le_antisymm _ (LinearMap.finrank_le_finrank_of_surjective hs)
  rw [← finrank_mul_finrank ℝ ℂ, ← finrank_mul_finrank ℝ ℂ (_ × _), finrank_prod,
    ← M.semi.finrank_lattice]
  exact Nat.mul_le_mul_left _ f.finrank_W_neg_one_le

lemma zero_of_both {x : n → ℂ} (hx : x ∈ f.W (-1)) (px : f.period x = 0)
    (sx : f.pv (star x) = 0) : x = 0 :=
  congrArg Subtype.val (f.bijective_both.1 (a₁ := ⟨x,hx⟩) (a₂ := 0)
    ((Prod.ext px sx).trans (map_zero _).symm))

omit [ExpTheory] in
lemma mem_F_zero {x : n → ℂ} : x ∈ f.F 0 ↔ f.period x = 0 := by simp [F]

lemma W_F_neg_two : Disjoint (f.W (-2)) (f.F 0) := by
  refine Submodule.disjoint_def.mpr fun x hx px =>
    f.zero_of_both (f.W_step hx) (f.mem_F_zero.mp px) (f.pv_eq_zero_of_mem (f.W_star hx))

lemma W_F_zero : f.W (-1) ⊔ f.F 0 = ⊤ := by
  refine top_unique (fun x _ => ?_)
  obtain ⟨y,hy,py,-⟩ := f.exists_both (f.period x) 0
  exact Submodule.mem_sup.mpr
    ⟨y,hy,x-y, f.mem_F_zero.mpr (by rw [map_sub, py, sub_self]), add_sub_cancel ..⟩

lemma mem_W_F_neg_one {x : n → ℂ} :
    x ∈ f.W (-2) ⊔ f.W (-1) ⊓ f.F 0 ↔ x ∈ f.W (-1) ∧ f.pv x = 0 := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨t,ht,y,⟨hy,py⟩,rfl⟩
    refine ⟨add_mem (f.W_step ht) hy, ?_⟩
    rw [map_add, f.pv_eq_zero_of_mem ht, zero_add, pv, LinearMap.comp_apply,
      f.mem_F_zero.mp py, map_zero]
  · rintro ⟨hx,px⟩
    have h : f.period x ∈ (f.W (-2)).map f.period := by rw [map_period_torus]; exact px
    obtain ⟨t,ht,pt⟩ := h
    exact ⟨t,ht,x-t,⟨sub_mem hx (f.W_step ht), f.mem_F_zero.mpr (by rw [map_sub, pt, sub_self])⟩,
      add_sub_cancel ..⟩

omit [DecidableEq n] [Fintype n] [ExpTheory] in
lemma conj_W (w : ℤ) : conjSub (f.W w) = f.W w := by
  ext x
  rw [mem_conjSub]
  exact ⟨fun h => by simpa using f.W_star h, f.W_star⟩

lemma opposed : IsOpposed f.W f.F (fun p => conjSub (f.F p)) := by
  have fb : f.F 1 = ⊥ := by simp [F]
  have ft : f.F (-1) = ⊤ := by simp [F]
  have mf : Antitone f.F := by
    intro i j h
    unfold F
    split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega
  refine opposed_of_short f.W_mono (by simp [W]) (by simp [W])
    mf fb ft (fun _ _ h => conjSub.monotone (mf h))
    (by simp [fb]) (by simp [ft]) f.W_F_neg_two ?_ f.W_F_zero ?_ ?_ ?_
  · rw [← f.conj_W, disjoint_iff, ← map_inf, f.W_F_neg_two.eq_bot, map_bot]
  · rw [← f.conj_W, ← map_sup, f.W_F_zero, map_top]
  · rintro x ⟨h,h'⟩
    have sx : f.pv (star x) = 0 := by
      have : x ∈ conjSub (f.W (-2) ⊔ f.W (-1) ⊓ f.F 0) := by
        rw [map_sup, map_inf, conj_W, conj_W]
        exact h'
      exact (f.mem_W_F_neg_one.mp this).2
    obtain ⟨t,ht,y,⟨hy,py⟩,rfl⟩ := Submodule.mem_sup.mp h
    rw [star_add, map_add, f.pv_eq_zero_of_mem (f.W_star ht), zero_add] at sx
    rw [f.zero_of_both hy (f.mem_F_zero.mp py) sx, add_zero]
    exact ht
  · intro x hx
    obtain ⟨y,hy,py,sy⟩ := f.exists_both 0 (f.pv (star x))
    rw [sup_right_comm]
    refine Submodule.mem_sup.mpr
      ⟨x-y,?_,y,⟨hy,f.mem_F_zero.mpr py⟩,sub_add_cancel ..⟩
    have h : x-y ∈ conjSub (f.W (-2) ⊔ f.W (-1) ⊓ f.F 0) := by
      rw [mem_conjSub]
      exact f.mem_W_F_neg_one.mpr ⟨f.W_star (sub_mem hx hy), by rw [star_sub, map_sub, sy, sub_self]⟩
    rwa [map_sup, map_inf, conj_W, conj_W] at h

def mhs : MHS n where
  W := f.W
  F := f.F
  defined_W := f.W_defined
  opposed := f.opposed

end OAI.NumberTheory.Transcendence.OneMotive.Frame
