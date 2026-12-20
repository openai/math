/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.WFlags.Reserve

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
set_option synthInstance.maxSize 4096


namespace Square.Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X : C.Obj} {X' : HPrime → H.Obj} {a : W.Bundle X X'}
  {φ : X.Sub → G.R}

/-- A Lipschitz potential reimbursed on joins. -/
structure Waives (a : W.Bundle X X') (φ : X.Sub → G.R) : Prop where
  legal : Legal φ
  penalty (I : NSA.Obj.{3}) (x : I → X.Sub) : Richly x → Penalty (fun i => φ (x i))
  mod (U) : t.r.Mod (φ U)
  close {U V} : t.r.Tiny (U.delta V) → t.r.Tiny (φ U - φ V)
  waive (U V) :
    φ (U ⊓ V) + φ (U ⊔ V) - (φ U + φ V) ≤ a.rebate a (Hom.id X) U V

variable [C.Compact] [W.Graded]

open scoped HX.Sizes

/-- Clip back after subtracting the potential. This has an add law through h,
and matches subtracting the potential from ordinary d (normalization apart)
on affordable cuts. -/
private theorem reclip_waived (w : Waives a φ) :
    ∃ f, LiftSpec t.h f t.fast.rate ∧
      ∀ U, let diff := f U - a.clip U t.fast + φ U
           t.r.Mod diff ∧ (t.r.Mod (a.d U) → t.r.Tiny diff) := by
  have lx : Legal X' := a.legal_hot
  have lφ : Legal φ := w.legal
  let score (U V : X.Sub) := a.mark V - t.fast.rate * U.delta V - φ V
  have ls : Legal score := by unfold score; legal
  have best (U) : ∃ V, ∀ V', score U V' ≤ score U V := by
    obtain ⟨v, _, h⟩ := (stocked_sub (fun _ : fixed Unit => X)).max
      (fun _ V => score U V) (by unfold score; rich [w.penalty])
    exact ⟨_, h (std ())⟩
  let f (U) := score U (best U).choose
  have le (U V) : a.mark V - t.fast.rate * U.delta V - φ V ≤ f U :=
    (best U).choose_spec V
  have att (U) : ∃ V, f U = a.mark V - t.fast.rate * U.delta V - φ V :=
    ⟨_, rfl⟩
  have lf : Legal f := by
    legal_intro I U lu
    obtain ⟨v, lv, h⟩ := (stocked_sub (fun _ : I => X)).max
      (fun i V => score (U i) V) (by unfold score; rich [w.penalty])
    rw [show (fun i => f (U i)) = fun i => score (U i) (v i)
      from funext fun i => le_antisymm (h i _) (le ..)]
    legal

  have gap := t.gaps
  have afford {U V} (h : f U = a.mark V - t.fast.rate * U.delta V - φ V) :
      t.h.Mod (a.mark V) := by
    obtain ⟨W, b⟩ := a.best U t.fast
    rtrop [w.mod W, w.mod V, b.clip, le U W, a.mark_upper V, a.mod_clip U t.fast]
  have spec := a.liftSpec
  refine ⟨f, ⟨spec.mono, lf, ?_, ?_, spec.nonneg, spec.bound⟩, ?_⟩
  · intro U V
    obtain ⟨R, hr⟩ := att U
    obtain ⟨S, hs⟩ := att V
    have i_image (Z : X.Sub) : (Hom.id X).image Z = Z := by ext; simp [Hom.mem_image]
    have i_pre (Z : X.Sub) : (Hom.id X).preimage Z = Z := by ext; simp
    have g := Graded.grade_mark a.arrow_id R S (afford hr) (afford hs)
    have d := mul_le_mul_of_nonneg_left ((Hom.id X).delta_stop_pass U R V S) t.fast.nonneg
    rw [mul_add, mul_add] at d
    simp only [Hom.stop, Hom.pass, i_image, i_pre] at g d
    rtrop [w.waive R S, le (U ⊓ V) (R ⊓ S), le (U ⊔ V) (R ⊔ S)]
  · have lip (U V) : f U - f V ≤ t.fast.rate * V.delta U := by
      obtain ⟨R, hr⟩ := att U
      cash [le V R, V.delta_triangle U R]
    intro U V
    have h := lip U V
    rw [V.delta_comm] at h
    change _ ≤ _ * U.delta V
    cash [lip V U]

  · intro U
    obtain ⟨R, hr⟩ := att U
    obtain ⟨S, bs⟩ := a.best U t.fast
    have hi : f U + φ R ≤ a.clip U t.fast := by cash [a.le_clip U R t.fast]
    have lo : a.clip U t.fast - φ S ≤ f U := by cash [bs.clip, le U S]
    refine ⟨by rtrop [w.mod U, w.mod S, w.mod R], ?_⟩
    intro m
    have ur : t.r.Tiny (U.delta R) := by
      unfold d at m
      rtrop [w.mod R, w.mod S, a.clip_bot_mod t.fast, a.mark_upper R]
    rtrop [w.close ur, w.close (bs.close m)]

theorem Waives.add (w : Waives a φ)
    {F H' : X.Flag} (ff : F.Fits t.r) (fh : H'.Fits t.r)
    (af : t.r.Mod (a.dg F)) (ah : t.r.Mod (a.dg H'))
    (asum : t.r.Mod (a.dg (F+H'))) :
    a.dg F - F.lift φ + (a.dg H' - H'.lift φ)
      ≤ₐ[G.res t.r.v] a.dg (F+H') - (F+H').lift φ := by
  obtain ⟨f,s,gap⟩ := reclip_waived w
  have lx : Legal X' := a.legal_hot
  have lf : Legal f := s.legal_f
  have lp : Legal φ := w.legal
  have gaps := t.gaps
  have rh : t.r ≤ t.h := by trop
  have bridge {V : X.Flag} (h : V.Fits t.r) (m : t.r.Mod (a.dg V)) :
      V.lift f =ₐ[G.res t.r.v] a.dg V - V.lift φ := by
    obtain ⟨b,p,l,u⟩ := h.bound
    apply spend_abs le_rfl (by trop) (a.reserve V (-b) b)
      (a.mod_reserve u (by trop) m (by trop) l)
    intro c pc big
    have diff (U) : |f U - a.clip U t.fast + φ U| ≤ₐ[G.res t.r.v]
        c * (a.cap - a.d U) := by
      by_cases m : t.r.Mod (a.d U)
      · rtrop only [(gap U).2 m, pc, gaps]
      · rtrop only [(gap U).1, m, pc, big, gaps]
    have eq (U) : a.clip U t.fast = a.d U + a.clip ⊥ t.fast := by unfold d; ring
    constructor <;> layer r
    all_goals
      split
      · right
        refine ⟨?_, by rtrop⟩
        have z : t.r.Mod (a.d ((0 : X.Flag).cut r)) := by
          rw [Flag.cut_zero]
          split <;> simp only [d_top,d_bot] <;> rtrop
        rtrop only [diff (V.cut r), eq (V.cut r), eq ((0 : X.Flag).cut r), (gap _).2 z, gaps]
      · have e : V.cut r = (0 : X.Flag).cut r := by
          rw [Flag.cut_zero]
          split
          · exact u.low (by trop)
          · exact u.high (by trop)
        left; simp [e]
  rtrop only [bridge ff af, bridge fh ah, bridge (ff.add fh) asum,
    s.add (ff.up rh) (fh.up rh), gaps]
