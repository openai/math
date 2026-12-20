/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.WFlags.Crisp

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096


namespace Ceiling
variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable {F : V.Flag} {f : V.Sub → G.R} (h : Ceiling g f)
include h

/-- The affordable-cut principle: a defect bounded above at W and
nonpositive through g on W-affordable cuts integrates to nonpositive
through g. The budget is a g-affordable integral of a ceiling-controlled
fee. Applies also at W=g. -/
lemma pass_window {l r} (hf : F.Within l r) (e : l ≤ r)
    (ml : g.Mod l) (mr : g.Mod r) (cost : g.Mod (F.lift f))
    {W} (high : g ≤ W) (etop : W ≤ G)
    (B : ℝˢ → G.R)
    (up : ∀ x, l < x → x ≤ r → W.Mod (max (B x) 0 : G.R))
    (ok : ∀ x, l < x → x ≤ r → W.Mod (f (F.cut x)) →
      B x ≤ₐ[G.res g.v] 0)
    (L : Legal B := by legal) :
    lineInt l r B ≤ₐ[G.res g.v] 0 := by
  have hg := h.le
  obtain ⟨c,m,b⟩ := h.roof
  have : Legal f := h.legal_f
  rw [hf.lift e f] at cost
  let pot := lineInt l r (fun _ => c) (by trop) (by trop) -
    lineInt l r (fun x => f (F.cut x))
  have mp : g.Mod pot := by
    unfold pot
    rw [lineInt_const e]
    rtrop only [cost,hg,m,h.top,h.bot,ml,mr]
  by_contra bad

  let v := lineInt l r B
  let d := v / (|pot| + 1)
  have pd : 0 < d := by unfold d v; rtrop only [bad]
  have nd : ¬g.Tiny d := by unfold d v; rtrop only [bad,hg,mp]
  have key : v ≤ₐ[G.res g.v] d * pot := by
    unfold v pot
    layer x
    split
    · refine .inr ⟨?_, by rtrop⟩
      obtain ⟨l',r'⟩ := ‹_ ∧ _›
      by_cases mx : W.Mod (f (F.cut x))
      · rtrop only [ok x l' r' mx,pd,b (F.cut x)]
      rtrop only [hg,m,mx,high,etop,up x l' r',pd,nd,b (F.cut x)]
    · exact .inl (by simp)
  have eq : v = d * (|pot| + 1) := by
    unfold d
    field_simp
  rw [mul_add, mul_one] at eq
  rtrop only [mul_le_mul_of_nonneg_left (le_abs_self pot) pd.le,key,eq,pd,nd,hg]


lemma pass (hf : F.Fits g) (cost : g.Mod (F.lift f))
    {W} (high : g ≤ W) (etop : W ≤ G)
    (B : V.Sub → G.R)
    (bot : g.Tiny (B ⊥)) (top : g.Tiny (B ⊤))
    (up : ∀ u, W.Mod (max (B u) 0 : G.R))
    (ok : ∀ x, W.Mod (f (F.cut x)) → B (F.cut x) ≤ₐ[G.res g.v] 0)
    (L : Legal B := by legal) :
    F.lift B ≤ₐ[G.res g.v] 0 := by
  obtain ⟨r,p,m,w⟩ := hf.bound
  have ml : g.Mod (-r) := by trop
  have e : -r ≤ r := by trop
  rw [Flag.Within.lift w e B]
  have a := h.pass_window w e ml m cost high etop (fun x => B (F.cut x))
    (fun _ _ _ => up _) (fun _ _ _ => ok _)
  rtrop only [a,h.le,m,ml,top,bot]

/-- Buffered version: only need the cut estimate at simultaneously-stable cuts.
`k` is the scale of stability needed; `s` the (strictly higher) scale of leakage assumed. -/
lemma pass_buffer (hf : F.Fits g) (cost : g.Mod (F.lift f)) (md : g.Mod V.dim)
    {W k s} (high : g ≤ W) (wk : W ≤ k) (gap : k < s) (sg : s ≤ G)
    (B : V.Sub → G.R)
    (bot : g.Tiny (B ⊥)) (top : g.Tiny (B ⊤))
    (up : ∀ u, W.Mod (max (B u) 0 : G.R))
    (ok : ∀ x, W.Mod (f (F.cut x)) →
      (∀ u : V ⟶ₕ V, s.Tiny (F.leak u F) →
        k.Tiny ((u.image (F.cut x)).leak (F.cut x))) →
      B (F.cut x) ≤ₐ[G.res g.v] 0)
    (L : Legal B := by legal) :
    F.lift B ≤ₐ[G.res g.v] 0 := by
  have wg := wk.trans (gap.le.trans sg)
  obtain ⟨r,p,m,box⟩ := hf.bound
  have ml : g.Mod (-r) := by trop
  have e : -r ≤ r := by trop
  rw [Flag.Within.lift box e B]
  let w := G.res s.v
  let d := (s.v⁻¹)^2
  have pd : 0 ≤ d := sq_nonneg _
  have gd : G.Mod d := by unfold d; trop
  have ds : ¬s.Tiny (G.res d) := by unfold d; rtrop
  have pp : 0 ≤ G.res d := by rtrop
  have wp : 0 ≤ w := by unfold w; rtrop
  have ww : ¬k.Mod w := by unfold w; rtrop
  have tw : g.Tiny (w * G.res d : G.R) := by unfold w d; rtrop
  let need := lineInt (-r) r (fun x => B (F.cut x))
  suffices need ≤ₐ[G.res g.v] w * G.res d * V.dim by
    unfold need at this
    rtrop only [this,h.le,m,ml,tw,md,top,bot]
  let bad := lineInt (-r) r (fun x => B (F.cut x) - w * F.bulge d x)
  have b : bad ≤ₐ[G.res g.v] 0 := by
    refine h.pass_window box e ml m cost high wg _ ?_ ?_
    · intro x _ _
      rtrop only [up (F.cut x),wg,wp,F.bulge_nonneg pd x]

    intro x lo hi afford
    by_cases tiny : k.Tiny (F.bulge d x)
    · have stable := ok x afford (by
        intro u leak
        have tiny' : k.Tiny (F.leak u F / G.res d : G.R) := by
          rtrop only [sg,ds,leak,gap]
        have h := F.cut_leak_bulge u F pd x
        rw [← le_div_iff₀' (by rtrop : 0 < G.res d)] at h
        rtrop only [tiny,tiny',Sub.leak_nonneg (u.image (F.cut x)) (F.cut x),h,gap,sg])
      rtrop only [stable,wp,F.bulge_nonneg pd x]
    rtrop only [up (F.cut x),wp,F.bulge_nonneg pd x,tiny,ww,wk,gap,sg]
  have pay : need ≤ bad + w * G.res d * V.dim := by
    have eq : G.res d * V.dim = (F.shift d gd).tr - F.tr := by
      rw [Flag.tr_shift]; ring
    rw [mul_assoc,eq]
    unfold need bad
    layer x
    rw [Flag.cut_shift]
    have nn := F.bulge_nonneg pd x
    unfold Flag.bulge at nn ⊢
    split
    · linarith
    · linarith [mul_nonneg wp nn]
  trop only [pay,b]

end Ceiling
end OAI.NumberTheory.RankCircuits
