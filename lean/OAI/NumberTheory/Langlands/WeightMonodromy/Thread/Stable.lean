module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Hol
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Select
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Slide
import OAI.NumberTheory.Langlands.MeanLimit

/-!
# Stable raw families

We will use an exchange lemma on deterministic selections, for the
second-order expansion recovering quadratic distance. So we need
stability of our families in every resampling of the thermal price,
and even when the external parameter may vary along the ultrafilter.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Filter Topology

variable {Ω K : Type} [Field K] {T : Thermal K} {A B : Row Wires}

def splice (x : Ω → T.Raw A) (z : Index → Ω) : T.Raw A where
  dn i := (x (z i)).dn i
  up i := (x (z i)).up i

lemma splice_const (x : Ω → T.Raw A) (a : Ω) : splice x (fun _ => a) = x a := rfl

lemma price_splice_left (x : Ω → T.Raw A) (z : Index → Ω) (y : T.Raw A) r i w :
    T.price (splice x z) y r i w = T.price (x (z i)) y r i w := rfl

lemma price_splice_right (x : Ω → T.Raw A) (z : Index → Ω) (y : T.Raw A) r i w :
    T.price y (splice x z) r i w = T.price y (x (z i)) r i w := rfl

def Thermal.View.eval (V : T.View) (M : Model V.src)
    (x : Ω → T.Raw A) (z : Index → Ω) :=
  M.pt (V.raw (splice x z))

variable [TopologicalSpace Ω]

structure Stable (J : JensenTest Ω) (R : Subalgebra K (Ω → K)) (x : Ω → T.Raw A) : Prop where
  hol : Hol J R x
  ok z : (splice x z).Good
  rank : ∃ h ∈ J.h, ∀ (V : T.View) (M : Model V.src) z y,
    Tendsto (fun i => h (z i) - h (y i)) omega.f
      (𝓝 (rk (V.eval M x z) - rk (V.eval M x y)))
  flat a : ∃ S ∈ 𝓝 a, ∀ (V : T.View) (M : Model V.src) z, (∀ i, z i ∈ S) →
    V.eval M x z = V.eval M x (fun _ => a)

namespace Stable

variable {J : JensenTest Ω} {R : Subalgebra K (Ω → K)}
  {x : Ω → T.Raw A} {y : Ω → T.Raw B}

lemma good (hx : Stable J R x) (a : Ω) : (x a).Good :=
  hx.ok (fun _ => a)

lemma harmonic (hx : Stable J R x) (M : Model T) :
    (fun z => rk (M.pt (x z))) ∈ J.h := by
  obtain ⟨h,hh,q⟩ := hx.rank
  have eqn z : h z + (rk (M.pt (x J.center)) - h J.center) = rk (M.pt (x z)) := by
    have e : h z - h J.center = rk (M.pt (x z)) - rk (M.pt (x J.center)) :=
      tendsto_nhds_unique tendsto_const_nhds
        (q (.id T) M (fun _ => z) (fun _ => J.center))
    linarith
  rw [← funext eqn]
  exact J.h.add_mem hh (J.const_mem _)

lemma const {x : T.Raw A} (hx : x.Good) : Stable J R (fun _ => x) where
  hol := .const _
  ok _ := hx
  rank := by
    refine ⟨_, J.const_mem 0, fun V M z y => ?_⟩
    change Tendsto (fun _ => (0:ℝ) - 0) _ (𝓝 (rk (M.pt (V.raw x)) - rk (M.pt (V.raw x))))
    rw [sub_self, sub_self]
    exact tendsto_const_nhds
  flat _ := ⟨_, Filter.univ_mem, fun _ _ _ _ => rfl⟩

variable [ThreadAPI]

lemma act (hx : Stable J R x) (e : A.Iso B) :
    Stable J R (fun a => (x a).act e) := by
  have eqn (V : T.View) (M : Model V.src) z :
      V.eval M (fun a => (x a).act e) z = M.sys.act e (V.eval M x z) :=
    M.pt_act (V.good (hx.ok z)) e
  refine ⟨hx.hol.act e, fun z => (hx.ok z).act e, ?_, fun a => ?_⟩
  · simpa only [eqn, LMS.rk_act] using hx.rank
  · obtain ⟨S,hS,f⟩ := hx.flat a
    exact ⟨S,hS,fun V M z hz => by rw [eqn,eqn,f V M z hz]⟩

lemma mul (hx : Stable J R x) (hy : Stable J R y) :
    Stable J R (fun a => (x a).mul (y a)) := by
  have eqn (V : T.View) (M : Model V.src) z :
      V.eval M (fun a => (x a).mul (y a)) z = M.sys.mul (V.eval M x z) (V.eval M y z) :=
    M.pt_mul (V.good (hx.ok z)) (V.good (hy.ok z))
  refine ⟨hx.hol.mul hy.hol, fun z => (hx.ok z).mul (hy.ok z), ?_, fun a => ?_⟩
  · obtain ⟨f,hf,F⟩ := hx.rank
    obtain ⟨g,hg,G⟩ := hy.rank
    refine ⟨_, J.h.add_mem hf hg, fun V M z w => ?_⟩
    rw [eqn,eqn,LMS.rk_mul,LMS.rk_mul,add_sub_add_comm]
    simp only [Pi.add_apply, add_sub_add_comm]
    exact (F V M z w).add (G V M z w)
  · obtain ⟨S,hS,f⟩ := hx.flat a
    obtain ⟨S',hS',g⟩ := hy.flat a
    refine ⟨_, inter_mem hS hS', fun V M z hz => ?_⟩
    rw [eqn,eqn,f V M z (fun i => (hz i).1),g V M z (fun i => (hz i).2)]

lemma sum (hx : Stable J R x) (hy : Stable J R y) (l : A.Same B) :
    Stable J R (fun a => (x a).sum l (y a)) := by
  have eqn (V : T.View) (M : Model V.src) z :
      V.eval M (fun a => (x a).sum l (y a)) z = M.sys.sum l (V.eval M x z) (V.eval M y z) :=
    M.pt_sum (V.good (hx.ok z)) (V.good (hy.ok z)) l
  refine ⟨hx.hol.sum hy.hol l, fun z => (hx.ok z).sum (hy.ok z) l, ?_, fun a => ?_⟩
  · obtain ⟨f,hf,F⟩ := hx.rank
    obtain ⟨g,hg,G⟩ := hy.rank
    refine ⟨_, J.h.smul_mem l.sum.dim⁻¹
      (J.h.add_mem (J.h.smul_mem A.dim hf) (J.h.smul_mem B.dim hg)), fun V M z w => ?_⟩
    have lim := (((F V M z w).const_mul A.dim).add ((G V M z w).const_mul B.dim)).const_mul
      l.sum.dim⁻¹
    have k (a a' : M.sys A) (b b' : M.sys B) :
        rk (M.sys.sum l a b) - rk (M.sys.sum l a' b') = l.sum.dim⁻¹ *
          (A.dim * (rk a - rk a') + B.dim * (rk b - rk b')) := by
      rw [eq_inv_mul_iff_mul_eq₀ l.sum.dim_pos.ne', mul_sub, LMS.rk_sum,LMS.rk_sum]
      ring
    rw [eqn,eqn,k]
    refine lim.congr fun i => ?_
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · obtain ⟨S,hS,f⟩ := hx.flat a
    obtain ⟨S',hS',g⟩ := hy.flat a
    refine ⟨_, inter_mem hS hS', fun V M z hz => ?_⟩
    rw [eqn,eqn,f V M z (fun i => (hz i).1),g V M z (fun i => (hz i).2)]

lemma shift [Tensor.SheetAPI] (hx : Stable J R x) {c} (hc : c ∈ J.h)
    (lc : IsLocallyConstant c) :
    Stable J R (fun a => (x a).shift (c a)) := by
  let L (z : Index → Ω) := limUnder omega.f (fun i => c (z i))
  have lim z : Tendsto (fun i => c (z i)) omega.f (𝓝 (L z)) :=
    ((J.bounded hc).comp z).tendsto_ultra _
  have eqn (V : T.View) (M : Model V.src) z :
      V.eval M (fun a => (x a).shift (c a)) z = BT.shift (V.eval M x z) (L z) :=
    M.pt_slide (V.good (hx.ok z)) (lim z)
  refine ⟨hx.hol.shift hc, fun z => (hx.ok z).slide (lim z), ?_, fun a => ?_⟩
  · obtain ⟨f,hf,F⟩ := hx.rank
    refine ⟨_, J.h.add_mem hf hc, fun V M z w => ?_⟩
    simp only [Pi.add_apply,eqn,BT.rk_shift,LMS.mass,one_mul,add_sub_add_comm]
    exact (F V M z w).add ((lim z).sub (lim w))
  · obtain ⟨S,hS,f⟩ := hx.flat a
    refine ⟨S ∩ {b | c b = c a}, inter_mem hS (lc.eventually_eq a), fun V M z hz => ?_⟩
    have same : L z = L (fun _ => a) :=
      congrArg (limUnder omega.f) (funext fun i => (hz i).2)
    rw [eqn,eqn,f V M z (fun i => (hz i).1),same]

end Stable
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
