/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Rebate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Curve

/-- Degree hypothesis for work curves. -/
class Graded {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} (W : Curve C H t) : Prop extends W.Sound where
  grade_mark {X Y X' Y'} {a : W.Bundle X X'} {b : W.Bundle Y Y'} {f f'} :
    a.Arrow b f f' → ∀ U V, t.h.Mod (a.mark U) → t.h.Mod (b.mark V) →
    a.mark U + b.mark V + a.rebate b f U V ≤ₐ[t.h.v]
      a.mark (f.stop U V) + b.mark (f.pass U V)

end Curve

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}
variable [C.Compact] [W.Graded] {f : X ⟶ₕ Y}

namespace Arrow

variable {f' : ∀ p, X' p ⟶ₕ Y' p}

theorem grade_best (hf : a.Arrow b f f') {U U' : X.Sub} {V V' : Y.Sub} {k : t.Speed}
    (hu : a.Best U U' k) (hv : b.Best V V' k) :
    a.d U k + b.d V k + a.rebate b f U' V' ≤ₐ[t.h.v]
      a.d (f.stop U V) k + b.d (f.pass U V) k := by
  have h : (a.d U k + b.d V k) - (a.d (f.stop U V) k + b.d (f.pass U V) k) ≤
      (a.mark U' + b.mark V') - (a.mark (f.stop U' V') + b.mark (f.pass U' V')) := by
    cash [hu.clip, hv.clip, f.delta_stop_pass U U' V V',
      a.le_clip (f.stop U V) (f.stop U' V') k,
      b.le_clip (f.pass U V) (f.pass U' V') k] unfold [d]
  rtrop -triggers only [h, Graded.grade_mark hf U' V' hu.affordable hv.affordable]

theorem grade (hf : a.Arrow b f f') (U : X.Sub) (V : Y.Sub)
    (k : t.Speed := t.fast) :
    a.d U k + b.d V k ≤ₐ[t.h.v] a.d (f.stop U V) k + b.d (f.pass U V) k := by
  obtain ⟨U',hu⟩ := a.best U k
  obtain ⟨V',hv⟩ := b.best V k
  rtrop -triggers only [hf.grade_best hu hv, a.rebate_nonneg b f U' V']

theorem grade_rebate (hf : a.Arrow b f f') (U : X.Sub) (V : Y.Sub)
    (uu : t.r.Mod (a.d U)) (vv : t.r.Mod (b.d V)) :
    a.d U + b.d V + a.rebate b f U V ≤ₐ[t.r.v]
      a.d (f.stop U V) + b.d (f.pass U V) := by
  obtain ⟨U',hu⟩ := a.best U t.fast
  obtain ⟨V',hv⟩ := b.best V t.fast
  rtrop only [hu.close uu, hv.close vv, hf.grade_best hu hv, hf.rebate_lip U U' V V',
    t.r.light_mod t.pays]

end Arrow

theorem super (a : W.Bundle X X') (U V : X.Sub) (k : t.Speed := t.fast) :
    a.d U k + a.d V k ≤ₐ[t.h.v] a.d (U ⊓ V) k + a.d (U ⊔ V) k := by
  simpa using a.arrow_id.grade U V k

namespace Arrow
variable {f' : ∀ p, X' p ⟶ₕ Y' p}

theorem push_d (hf : a.Arrow b f f') (U : X.Sub) (k : t.Speed := t.fast) :
    a.d U k ≤ₐ[t.h.v] a.d (U ⊓ f.ker) k + b.d (f.image U) k := by
  simpa using hf.grade U ⊥ k

theorem d_split (hf : a.Arrow b f f') {g g'} (hg : b.Arrow a g g')
    (h : g.comp f = Hom.id X) (U : X.Sub) (V : Y.Sub) (hv : V ≤ g.ker)
    (k : t.Speed := t.fast) :
    b.d (f.image U ⊔ V) k =ₐ[t.h.v] a.d U k + b.d V k := by
  have hh {s} (x : X.El s) : g (f x) = x := by simpa using Hom.congr h x
  have e₁ : f.stop U V = ⊥ := by
    refine le_bot_iff.mp ?_
    intro s x hx
    simpa [hh] using hv ((Hom.mem_stop _).mp hx).2
  have e₂ : g.image (f.image U ⊔ V) = U := by
    have e : g.image V = ⊥ := le_bot_iff.mp (Hom.image_le.mpr hv)
    rw [Hom.image_sup,e,sup_bot_eq,← Hom.image_comp,h]
    ext; simp [hx_mem]
  have e₃ : V = (f.image U ⊔ V) ⊓ g.ker := by
    apply Sub.eq_of_le_of_dim_ge (le_inf le_sup_right hv)
    have d₁ := f.dim_stop_pass U V
    rw [e₁,Sub.dim_bot,Hom.pass] at d₁
    have d₂ := g.dim_inf_ker_add_image (f.image U ⊔ V)
    rw [e₂] at d₂
    cash
  have up := hg.push_d (f.image U ⊔ V) k
  rw [← e₃,e₂] at up
  have low := hf.grade U V k
  rw [e₁,d_bot _ k,Hom.pass] at low
  rtrop -triggers only [up,low]

theorem d_image (hf : a.Arrow b f f') {g g'} (hg : b.Arrow a g g')
    (h : g.comp f = Hom.id X) (U : X.Sub) (k : t.Speed := t.fast) :
    b.d (f.image U) k =ₐ[t.h.v] a.d U k := by
  simpa using hf.d_split hg h U ⊥ bot_le k

end Arrow

theorem d_prod (a : W.Bundle X X') (b : W.Bundle Y Y') (U : X.Sub) (V : Y.Sub)
    (k : t.Speed := t.fast) :
    (a ×ᵥ b).d (U.prod V) k =ₐ[t.h.v] a.d U k + b.d V k := by
  have h₁ := (a.arrow_inr b).d_image (a.arrow_snd b) (by ext; simp) V k
  have h₂ := (a.arrow_inl b).d_split (a.arrow_fst b) (by ext; simp)
    U ((Hom.inr ..).image V) (by simp [Hom.image_le_iff]) k
  have e : U.prod V = (Hom.inl ..).image U ⊔ (Hom.inr ..).image V := by
    ext; simp [hx_mem, El.ext_iff, El.exists_pair]
  rw [e]
  rtrop -triggers only [h₁,h₂]

theorem vol_prod (a : W.Bundle X X') (b : W.Bundle Y Y')
    (k : t.Speed := t.fast) :
    (a ×ᵥ b).vol k =ₐ[t.h.v] a.vol k + b.vol k := by
  have e : (⊤ : X.Sub).prod (⊤ : Y.Sub) = ⊤ := by ext; simp
  simpa [e] using a.d_prod b ⊤ ⊤ k

section

variable (a b f)

theorem d_graphOver_lower (U : X.Sub) (k : t.Speed := t.fast) :
    a.d U k - a.pole b f k ≤ₐ[t.h.v] (a ×ᵥ b).d (f.graphOver U) k := by
  have h := (a.arrow_fst b).grade (f.graphOver ⊤) U k
  have e : (Hom.fst X Y).stop f.graph U = f.graphOver U := by
    ext; simp; exact and_comm
  rw [Hom.pass, Hom.fst_image_graphOver, top_sup_eq, d_top _ k,
    Hom.graphOver_top, e] at h
  unfold pole
  rtrop -triggers only [h]

theorem d_graphOver_upper (U : X.Sub) (k : t.Speed := t.fast) :
    (a ×ᵥ b).d (f.graphOver U) k ≤ₐ[t.h.v] a.d U k := by
  have h := (a.arrow_fst b).push_d (f.graphOver U) k
  have e : f.graphOver U ⊓ (Hom.fst ..).ker = ⊥ := by
    ext x
    by_cases hx : x.fst = 0
    · simp [El.ext_iff, hx, eq_comm]
    · simp [El.ext_iff,hx]
  simpa [e] using h

theorem pole_nonneg (k : t.Speed := t.fast) :
    0 ≤ₐ[t.h.v] a.pole b f k := by
  have h := a.d_graphOver_upper b f ⊤ k
  rw [Hom.graphOver_top, d_top _ k] at h
  unfold pole
  rtrop -triggers only [h]

omit [C.Compact] [W.Graded] in
private theorem graph_cuts (U : X.Sub) (V : Y.Sub) :
    (Hom.snd X Y).stop (f.graphOver U) V = f.graphOver (f.stop U V) ∧
    (Hom.snd X Y).pass (f.graphOver U) V = f.pass U V := by
  constructor
  · ext x
    by_cases h : f x.fst = x.snd <;> simp [h]
  · simp [Hom.pass]

/-- Grading inequality for general maps. The cost is controlled by pole. -/
theorem grade (U : X.Sub) (V : Y.Sub) (k : t.Speed := t.fast) :
    a.d U k + b.d V k ≤ₐ[t.h.v]
      a.d (f.stop U V) k + b.d (f.pass U V) k + a.pole b f k := by
  have h := (a.arrow_snd b).grade (f.graphOver U) V k
  rw [(graph_cuts f U V).1,(graph_cuts f U V).2] at h
  rtrop -triggers only [h, a.d_graphOver_lower b f U k,
    a.d_graphOver_upper b f (f.stop U V) k]

/-- Grade including rebate for affordable inputs. -/
theorem grade_rebate (U : X.Sub) (V : Y.Sub)
    (uu : t.r.Mod (a.d U)) (vv : t.r.Mod (b.d V)) (pp : t.r.Mod (a.pole b f)) :
    a.d U + b.d V + a.rebate b f U V ≤ₐ[t.r.v]
      a.d (f.stop U V) + b.d (f.pass U V) + a.pole b f := by
  have low := a.d_graphOver_lower b f U
  have h := (a.arrow_snd b).grade_rebate (f.graphOver U) V (by rtrop) vv
  rw [(graph_cuts f U V).1,(graph_cuts f U V).2, rebate_graphOver] at h
  rtrop -triggers only [low, h, a.d_graphOver_upper b f (f.stop U V), t.gaps]

theorem push_d (U : X.Sub) (k : t.Speed := t.fast) :
    a.d U k ≤ₐ[t.h.v] a.d (U ⊓ f.ker) k + b.d (f.image U) k + a.pole b f k := by
  simpa using a.grade b f U ⊥ k

theorem push_inj (hi : f.Injective) (U : X.Sub) (k : t.Speed := t.fast) :
    a.d U k ≤ₐ[t.h.v] b.d (f.image U) k + a.pole b f k := by
  simpa [hi.ker] using a.push_d b f U k

end
end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
