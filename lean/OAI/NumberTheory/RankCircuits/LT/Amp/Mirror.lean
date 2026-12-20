module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Product

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B D : Amp X} {s t : Set X} {f g : X → ℂ} {C C' : ℝ}

lemma mirrorAux (h : A.Bound C s) :
    Estimate (fun f => star (A (fun x => star (f x)))) C s := by
  refine ⟨h.nonneg,?_⟩
  intro f hf r hr b
  rw [norm_star]
  exact h.le hf.star hr (fun x hx => by simpa using b x hx)

/-- Conjugate the weights; no inversion. -/
def mirror (A : Amp X) : Amp X :=
  build (fun f => star (A (fun x => star (f x)))) (by
    constructor
    · intro f g hf hg
      simp only [star_add]
      rw [eval_add _ (by fun_prop) (by fun_prop),star_add]
    · intro c f hf
      simp only [star_mul']
      rw [eval_left _ _ (by fun_prop),star_mul',star_star]
    obtain ⟨_,_,hs,h⟩ := A.bounded
    exact ⟨_,_,hs,mirrorAux h⟩)

lemma mirror_apply (A : Amp X) (hf : Continuous f) :
    A.mirror f = star (A (fun x => star (f x))) := by
  rw [mirror,build_apply _ hf]

lemma Bound.mirror (h : A.Bound C s) : A.mirror.Bound C s := by
  refine ⟨h.nonneg,?_⟩
  intro f hf r hr b
  rw [mirror_apply _ hf]
  exact (mirrorAux h).le hf hr b

lemma Within.mirror (h : A.Within s) : A.mirror.Within s := by
  intro f g hf hg e
  rw [mirror_apply _ hf,mirror_apply _ hg]
  exact congrArg _ (h hf.star hg.star (fun _ hx => congrArg star (e hx)))

@[simp] lemma mirror_mirror (A : Amp X) : A.mirror.mirror = A := by
  ext f hf
  rw [mirror_apply _ hf,mirror_apply _ (by fun_prop)]
  simp only [star_star]

@[simp] lemma mirror_zero : (0 : Amp X).mirror = 0 := by
  ext f hf; rw [mirror_apply _ hf, zero_apply, zero_apply, star_zero]

lemma mirror_add (A B : Amp X) : (A+B).mirror = A.mirror+B.mirror := by
  ext f hf; simp only [mirror_apply _ hf,add_apply,star_add]

lemma mirror_smul (c : ℂ) (A : Amp X) : (c • A).mirror = star c • A.mirror := by
  ext f hf; simp only [mirror_apply _ hf,smul_apply,star_mul']

@[simp] lemma mirror_point (x : X) : (point x).mirror = point x := by
  ext f hf
  rw [mirror_apply _ hf, point_apply _ hf,point_apply _ (by fun_prop),star_star]

lemma mirror_push (A : Amp X) (p : X → Y) : (A.push p).mirror = A.mirror.push p := by
  by_cases hp : Continuous p
  · ext f hf
    rw [mirror_apply _ hf,push_apply _ hp hf,push_apply _ hp (by fun_prop),
      mirror_apply _ (by fun_prop)]
  simp only [push_of_not_continuous _ hp,mirror_zero]

lemma mirror_prod (A : Amp X) (B : Amp Y) :
    (A.prod B).mirror = A.mirror.prod B.mirror := by
  apply ext_prod; intro f g hf hg
  rw [prod_apply_mul _ _ hf hg,mirror_apply _ hf,mirror_apply _ hg,
    mirror_apply _ (by fun_prop)]
  simp only [star_mul']
  exact (congrArg star (prod_apply_mul A B hf.star hg.star)).trans (star_mul' ..)

lemma mirror_weigh (A : Amp X) (hf : Continuous f) :
    (A.weigh f).mirror = A.mirror.weigh (fun x => star (f x)) := by
  ext g hg
  rw [mirror_apply _ hg,weigh_apply _ hf (by fun_prop),
    weigh_apply _ (by fun_prop) hg,mirror_apply _ (by fun_prop)]
  simp only [star_mul',star_star]

end OAI.NumberTheory.RankCircuits.LT.Amp
