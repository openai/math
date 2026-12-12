module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.LineTheory
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LineMult
public import OAI.NumberTheory.Transcendence.MixedTate.AV.ThetaBound
import OAI.NumberTheory.Transcendence.MixedTate.AV.ThetaNormalize

/-!
# Period chart of a line extension

Each line extension has an exponential frame over the universal cover
from any Lie splitting. Its constant translation factors can be made
unitary by changing splitting. This gives the flat theta frame,
so by uniqueness computes the extension periods.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.LineExt
open Analytic

variable {k : Type} [Field k] {q : (Sp k).pt ℂ} {A : AGp (Sp k)}
    {L : A.alg.X.Line} (E : A.LineExt L)

def lie (q : (Sp k).pt ℂ) : E.T.Lie q ≃ₗ[ℂ] ℂ :=
  (E.coord.lie q).trans (LinearEquiv.funUnique ..)

lemma lie_apply (v : E.T.Lie q) : E.lie q v = E.coord.lie q v () := rfl

def vert (q : (Sp k).pt ℂ) : ℂ →ₗ[ℂ] E.G.Lie q :=
  E.i.d q ∘ₗ (E.lie q).symm.toLinearMap

@[simp] lemma vert_lie (v : E.T.Lie q) : E.vert q (E.lie q v) = E.i.d q v := by
  simp [vert]

@[simp] lemma p_vert (c : ℂ) : E.p.d q (E.vert q c) = 0 := E.extension.zero_d _

lemma vert_injective : Function.Injective (E.vert q) :=
  (E.extension.inj_d q).comp (E.lie q).symm.injective

lemma chart_of_split {θ : A.Lie q →ₗ[ℝ] ℂ}
    (l : A.Lie q →ₗ[ℂ] E.G.Lie q) (hl : ∀ v, E.p.d q (l v) = v)
    (per : ∀ v ∈ A.lattice q, l v + E.vert q (θ v) ∈ E.G.lattice q) :
    Nonempty (E.Chart θ) := by
  let b := l.coprod (E.vert q)
  have pb (x) : E.p.d q (b x) = x.1 := by simp [b,hl]
  have bij : Function.Bijective b := by
    constructor
    · rintro ⟨x,c⟩ ⟨y,d⟩ e
      have : x = y := by simpa only [pb] using congrArg (E.p.d q) e
      subst y
      simp [b] at e
      rw [E.vert_injective e]
    · intro v
      obtain ⟨w,e⟩ := (E.extension.exact_d q (v-l (E.p.d q v))).mp (by simp [hl])
      exact ⟨(E.p.d q v, E.lie q w),by simp [b,e]⟩
  let f := LinearEquiv.ofBijective b bij
  refine ⟨⟨f.symm, ?_, ?_, per⟩⟩
  · intro v
    obtain ⟨x,rfl⟩ := f.surjective v
    rw [LinearEquiv.symm_apply_apply]
    exact (pb x).symm
  · intro v
    apply f.injective
    rw [LinearEquiv.apply_symm_apply,← lie_apply]
    change _ = l 0 + E.vert q (E.lie q v)
    rw [map_zero,zero_add,vert_lie]

/-- Exponential frame on the total Lie algebra, normalized at zero. -/
def ff (v : E.G.Lie q) : ℂˣ := E.val (E.G.exp q v) / E.val (0 : E.G.pt q)

@[simp] lemma ff_zero : E.ff (0 : E.G.Lie q) = 1 := by simp [ff]

variable [ExpTheory]

lemma ff_hol (v : E.G.Lie q) :
    LineHol A.alg L (fun z => A.expAlg q (E.p.d q z)) E.ff v := by
  apply LineHol.div_fun _ regAt_const
  simpa [LineHol,E.rep_val,expAlg] using E.rep.holLift (regAt_exp v)

lemma ff_vert (v : E.G.Lie q) (c : ℂ) :
    E.ff (v + E.vert q c) = E.ff v * expU c := by
  obtain ⟨c,rfl⟩ := (E.lie q).surjective c
  rw [vert_lie,ff,ff,map_add,← pt_exp,E.act,div_mul_eq_mul_div]
  congr 2
  exact Units.ext (E.coord.val_exp c ())

lemma ff_lattice (v : E.G.Lie q) :
    v ∈ E.G.lattice q ↔ E.p.d q v ∈ A.lattice q ∧ E.ff v = 1 := by
  rw [mem_lattice,mem_lattice,← pt_exp,ff,div_eq_one]
  exact ⟨fun e => by simp [e],fun e => E.ext_pt (by simpa using e.1) e.2⟩

lemma ff_add (v w : E.G.Lie q) (hw : E.p.d q w ∈ A.lattice q) :
    E.ff (v+w) = E.ff v * E.ff w := by
  rw [mem_lattice,← pt_exp] at hw
  obtain ⟨t,e⟩ := (E.extension.exact _ _).mp hw
  unfold ff
  rw [map_add,← e,E.act]
  have he := E.act 0 t
  rw [zero_add] at he
  rw [he,mul_div_cancel_left,div_mul_eq_mul_div]

lemma exists_theta (h : A.AbVar) (q : (Sp k).pt ℂ) :
    ∃ (T : A.Theta q L) (l : A.Lie q →ₗ[ℂ] E.G.Lie q),
      T.H = 0 ∧ (∀ v, E.p.d q (l v) = v) ∧ ∀ v, E.ff (l v) = T.p v := by
  obtain ⟨l,hl⟩ := LinearMap.exists_rightInverse_of_surjective
    _ (LinearMap.range_eq_top.mpr (E.extension.surj_d q))
  have hl (v) : E.p.d q (l v) = v := DFunLike.congr_fun hl v
  have hol (z) : LineHol A.alg L (A.expAlg q) (fun v => E.ff (l v)) z := by
    have hv : HolAt l z := regAt_clm l.toContinuousLinearMap
    simpa only [hl] using! (E.ff_hol _).comp hv
  obtain ⟨r,T,hT,p⟩ := Theta.normalize h 0 (by simp)
    _ hol (by simp) (fun z v hv => by
      simp [E.ff_add _ (l v) (by rwa [hl])])
  exact ⟨T, l + E.vert q ∘ₗ r,hT, by simp [hl], by simp [p,ff_vert]⟩

lemma exists_chart (h : A.AbVar) (T : A.Theta q L)
    (θ : A.Lie q →ₗ[ℝ] ℂ) (r : A.Lie q →ₗ[ℂ] ℂ)
    (hr : ∀ v ∈ A.lattice q, T.p v = expU (r v - θ v)) :
    Nonempty (E.Chart θ) := by
  obtain ⟨U,l,-,hl,p⟩ := E.exists_theta h q
  obtain rfl := T.unique U h
  refine E.chart_of_split (l - E.vert q ∘ₗ r) (by simp [hl]) (fun v hv => ?_)
  rw [ff_lattice,LinearMap.sub_apply,LinearMap.comp_apply,
    sub_eq_add_neg,← map_neg,ff_vert,ff_vert,p,hr v hv,
    ← expU_add,← expU_add]
  simp [hl,hv]
  rw [← expU_zero]; congr 1; ring

end OAI.NumberTheory.Transcendence.AGp.LineExt
