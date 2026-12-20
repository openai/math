/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Intensify
public import OAI.NumberTheory.RankCircuits.Harp.Lyre
public import OAI.NumberTheory.RankCircuits.Harp.Combine

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Harp.Pool

open NSA Growth ScaleSeq EC Igneous

variable {E : Env} {I A : Obj.{0}} {g : Scale} (P : Pool E I)

/-- Literal representative with shape equal through g to the
projected query (zero in non-terminal coordinates). -/
@[internal] def portrait (u : Query E I) := P.spread u.intensify

@[internal] def gallery (a : QPack E I A) : QPack E (Arpeggio E I) A :=
  opack fun z => P.portrait (a z)

@[simp] theorem gallery_apply (a : QPack E I A) (z) :
    P.gallery a z = P.portrait (a z) := by standardize; rfl

variable {P} {u : Query E I}

theorem Ready.portrait_clear (h : P.Ready g) (v : P.Valid g u) :
    P.expanded.Clear g (P.portrait u) :=
  h.spread_clear v.intensify

theorem Ready.portrait_shape (h : P.Ready g) (v : P.Valid g u) (b ir) :
    P.expanded.shape (P.portrait u) b ir =ₐ[g.v]
      P.projection ir * P.shape u b (ifst ir) := by
  have w : gravel ≺ₐ[g.v] u.intensify.rate := by
    simpa [Query.intensify] using v.fine.gains.2.1
  simpa only [portrait,P.shape_intensify v.fine] using h.spread_approx w b ir

theorem Ready.component_portrait (h : P.Ready g) (v : P.Valid g u) (r b ir) :
    P.expanded.shape (P.portrait (u.component r)) b ir =ₐ[g.v]
      rho E u.rate r * P.expanded.shape (P.portrait u) b ir := by
  refine (h.portrait_shape (v.component r).toValid b ir).trans ?_
  rw [shape_component _ v.fine.1, mul_left_comm]
  exact (h.portrait_shape v b ir).symm.mul_left (v.fine.rho_mod r)

structure Bright (P : Pool E I) (g : Scale) (a : QPack E I A) (c : A ⟶ᵢ ℝˢ) : Prop extends
    P.Combo g a c where
  literal (z) : Literal E (Query.rate (a z))

variable {a : QPack E I A} {c : A ⟶ᵢ ℝˢ}

theorem Bright.clear (b : P.Bright g a c) (z) : P.Clear g (a z) :=
  ⟨b.valid z,b.literal z⟩

theorem Ready.gallery_bright (h : P.Ready g) (d : P.Combo g a c) :
    P.expanded.Bright g (P.gallery a) c :=
  ⟨⟨d.small,
    fun z => by rw [gallery_apply]; exact (h.portrait_clear (d.valid z)).toValid,
    d.mod,d.nonneg⟩,
    fun z => by rw [gallery_apply]; exact (h.portrait_clear (d.valid z)).literal⟩

theorem Ready.gram_gallery (h : P.Ready g) [HFinite A] (d : P.Combo g a c) (b i j) :
    P.expanded.gram (P.gallery a) c b i j =ₐ[g.v]
      (P.projection i * P.projection j) * P.gram a c b (ifst i) (ifst j) := by
  have := d.small
  unfold gram hsum hsumOn
  rw [← heval_mul _ _ (by legal)]
  apply heval_aeq
  · exact g.mod_mass _
  · legal
  · legal
  intro z _
  rw [gallery_apply, mul_left_comm _ (c z), mul_mul_mul_comm (P.projection i)]
  exact ((h.portrait_shape (d.valid z) b i).mul (h.portrait_shape (d.valid z) b j)
    ((h.portrait_clear (d.valid z)).mod b i) ((h.portrait_clear (d.valid z)).mod b j)).mul_left
      (d.mod z)

end OAI.NumberTheory.RankCircuits.Harp.Pool
