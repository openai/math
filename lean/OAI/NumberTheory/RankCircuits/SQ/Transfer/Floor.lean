/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Wide
public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Rain
public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Footfall

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sail

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

variable {z : Station} (k : Setup z) {y : ℝˢ}

/-- Kernel in an intermediate-width section has cheaply bounded loss
by grading evaluation (B's tax vanishes at our scale). -/
theorem dry (hy : z.Width y) (my : k.T.Mod y) :
    k.W.Mod ((z.sec y).d (z.ev k.B y).ker) := by
  have s : z.u.Mod y := by trop only [my]
  have g := (z.slot_ev k.size_B hy s (by trop only)).grade ⊤ ⊥
  have e : (z.ev k.B y).stop ⊤ ⊥ = (z.ev k.B y).ker := top_inf_eq _
  rw [e, Bundle.d_top, Bundle.d_bot, z.sec_vol] at g
  rtrop -triggers only [k.gaps,my,k.tiny_B_tax,k.tiny_B_nu,g,
    z.slot_upper_canon k.size_B s ((z.ev k.B y).pass ⊤ ⊥),
    z.sec_upper (z.ev k.B y).ker]

variable {k} {s : Slot} (hs : k.Sail s)
include hs

theorem collect_grade (hy : z.Width y) (my : k.T.Mod y)
    (len : s.mu + k.B.mu ≤ₐ[z.G.v] y)
    {x} (hx : z.u.Mod x)
    {e : ℕˢ} (he : z.u.Mod (z.fare k.p₀ e))
    (pay : y ≤ₐ[z.u.v] x + z.fare k.p₀ e)
    {U} (u : z.r.Mod ((z.slot s x (k.pad e)).d U)) :
    let E := z.slot s x (k.pad e)
    ((z.sec y).d (z.ev k.B y).ker + E.d U +
      ((k.screen s).dim - (k.read s U).dim)).val ≤ₐ[z.u.v] E.d ⊤ := by
  dsimp only
  have md : z.d.Mod (z.fare k.p₀ e) := by trop only [he,z.gaps]
  have b := k.drop_budget (s := s) (by trop only [hs]) he hy hx pay
  have g := (z.sec y).grade_rebate _ _ (z.ev k.B y).ker U
    (by trop -triggers only [dry k hy my,k.gaps,z.gaps]) u (b.afford (by trop only))
  have pass : (k.drop s e y).pass (z.ev k.B y).ker U = ⊤ := by
    rw [Hom.pass, hs.poured md hy len, top_sup_eq]
  rw [pass] at g
  rtrop -triggers only [z.gaps,g,b, hs.collect md hy len x U, z.sec_upper ((k.drop s e y).stop (z.ev k.B y).ker U)]

omit hs in
private theorem floor_estimate {f W T u r : Scale}
    {span ν screen mass low high dK b₁ b₂ pad₁ pad₂ : ℝˢ}
    (gaps : f ≤ W ∧ W < T ∧ T ≤ u ∧ u ≤ r)
    (bounds : T.v ≤ span ∧ T.Mod span)
    (grade : dK + pad₁ + (screen - mass) ≤ₐ[u.v] pad₂)
    (kernel : W.Mod dK) (size : screen =ₐ[T.v] span * ν)
    (raw₁ : W.Mod b₁)
    (raw₂ : f.Mod (max b₂ 0))
    (add₁ : b₁ + (span+2*W.v)*low ≤ₐ[r.v] pad₁)
    (add₂ : pad₂ ≤ₐ[r.v] b₂ + (span+2*W.v)*high)
    (lo : f.Mod low) (hi : f.Mod high) (top : high =ₐ[u.v] ν) :
    low ≤ₐ[W.v] mass / span := by
  have l : W.Mod (max (span*low-mass) 0) := by
    trop +ring [span*(high-ν), W.v*(high-low)]
  xtrop only [gaps,bounds,l]

/-- First lower bound on screen mass: via the cheaper hl' side. -/
theorem floor {x} (hx : k.f.Mod x)
    {U} (u : k.W.Mod ((z.slot s x k.base).d U)) :
    (z.rad s).hl' s U ≤ₐ[k.W.v] (k.read s U).dim.val / k.len := by
  let y := k.len + k.W.v
  let e := z.step k.p₀ (k.len + 2*k.W.v)
  have eq : z.fare k.p₀ e =ₐ[z.G.v] k.len + 2*k.W.v := z.step_approx k.has₀ (by trop only)
  obtain ⟨q,he,wy,my,len,mx,me,pay,gaps,size⟩ :
      (z.fare k.p₀ e =ₐ[z.r.v] k.len + 2*k.W.v) ∧
      z.d.Mod (z.fare k.p₀ e) ∧ z.Width y ∧ k.T.Mod y ∧
      (s.mu + k.len ≤ₐ[z.G.v] y) ∧ z.u.Mod x ∧ z.u.Mod (z.fare k.p₀ e) ∧
      (y ≤ₐ[z.u.v] x + z.fare k.p₀ e) ∧
      (k.f ≤ k.W ∧ k.W < k.T ∧ k.T ≤ z.u ∧ z.u ≤ z.r) ∧
      (k.T.v ≤ k.len ∧ k.T.Mod k.len) := by
    unfold y
    have little : k.f.Mod s.mu := by trop only [hs]
    xtrop only [little,hx,eq]
  have a := (hs.pad_shrink he x).mod_degree U |>.mp (by trop -triggers only [u,k.gaps,z.gaps])
  have g := hs.collect_grade wy my len mx me pay a
  dsimp only at g
  have top : z.r.Mod ((z.slot s x (k.pad e)).d ⊤) := by
    rw [Bundle.d_top]; exact Bundle.mod_vol _
  exact floor_estimate gaps size
    g (dry k wy my) hs.screen_dim u (hs.low_upper hx ⊤)
    (hs.pad_gain he a q).1 (hs.pad_gain he top q).2 (hs.mod_hl' U) (hs.mod_hl ⊤) hs.top_hl

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sail
