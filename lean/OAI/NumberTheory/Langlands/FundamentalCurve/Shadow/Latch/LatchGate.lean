module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchToken
public import OAI.NumberTheory.Langlands.FundamentalCurve.Unary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Frame
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProfileMonoid.Interpolate
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.ScoresBasic

/-! # Unary gates from tokens -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} {P : Pool W.Live} {d : Model k P}
variable {F : W.Frame d} {s : Scores A d.R} {a b : G.Pt → ℝ}

private theorem put [W.Laws] (H : F.Good s) (h : Token W a b) :
    ∃ (i : P.I) (g : d.Rˣ), ↑g ∈ d.onWord {i} ∧ Bounds s a b ↑g ↑(g⁻¹) := by
  obtain ⟨X,hx,e,t⟩ := h
  let Y : W.Live := ⟨X,hx.trans_gt zero_lt_one⟩
  obtain ⟨⟨i,hi⟩⟩ : Nonempty {i // P.wire i = Y} := Cardinal.mk_ne_zero_iff.mp
    ((zero_le.trans_lt (P.large.trans_eq (P.fiber Y).symm)).ne')
  let w := P.single Y i hi
  let g : d.Rˣ := ⟨F.put w e.hom,F.put w e.inv,
    by erw [← H.seq,e.inv_hom,H.aid],
    by erw [← H.seq,e.hom_inv,H.aid]⟩
  have up (p) : s.depth p ↑(g⁻¹) = W.score.depth p e.inv :=
    (H.pres w).depth p ((W.inverse e).rat t.strict.rat)
  exact ⟨i,g, (Pool.Word.rows_single Y i hi) ▸ H.mem w e.hom, (H.pres w).strict t.strict,
    fun x => (t.low x).trans_eq ((H.pres w).depth _ t.strict.rat).symm,
    fun x => (t.high x).trans_eq (up _).symm,
    fun p k => (t.wander p k).trans_eq (up _).symm⟩


private theorem nil {g : d.Rˣ} (t : Bounds s a b ↑g ↑(g⁻¹))
    {S : Set G.Pt} (hb : ∀ x ∉ S, b x = 0) :
    ∀ p ∉ A.inc '' S, 0 ≤ s.depth p ↑(g⁻¹) := by
  intro p hp
  by_cases k : p ∈ Set.range A.inc
  · obtain ⟨x,rfl⟩ := k
    simpa [hb x (fun h => hp ⟨x,h,rfl⟩)] using t.high x
  · exact t.wander _ k

private theorem pad {S : Set G.Pt} (e : IsClopen S) {h : S → ℝ}
    (ch : Continuous h) (pos : ∀ x, 0 ≤ h x) :
    ∃ f : G.Pt → ℝ, Continuous f ∧ (∀ x : S, f x = h x) ∧
      (∀ x ∉ S, f x = 0) ∧ (∀ x, 0 ≤ f x) := by
  classical
  let f (x : G.Pt) := if hx : x ∈ S then h ⟨x,hx⟩ else 0
  have eq (x : S) : f x = h x := dite_eq_left x.property
  have z (x) (hx : x ∉ S) : f x = 0 := dite_eq_right hx
  refine ⟨f,?_,eq,z,fun x => by unfold f; split; exact pos _; exact le_rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ S
  · have c : ContinuousOn f S := continuousOn_iff_continuous_domRestrict.mpr
      (ch.congr (fun y => (eq y).symm))
    exact c.continuousAt (e.isOpen.mem_nhds hx)
  · have c : ContinuousOn f Sᶜ := continuousOn_const.congr z
    exact c.continuousAt (e.compl.isOpen.mem_nhds hx)

public theorem gates [W.Laws] [T2Space G.Pt]
    (H : F.Good s) (p : ProfileMonoid (Token W)) :
    Scores.Gates d s where
  localGate {C U l t} c op sub hl ht := by
    obtain ⟨i,g,hg,z⟩ := put H (p.spike c op sub hl ht)
    have off := nil (g := g) z (S := U) (fun _ hx => Set.indicator_of_notMem hx _)
    refine ⟨i,g,hg,z.strict,fun x hx => ?_,fun y => ?_,off⟩
    · simpa [hx] using z.low x
    · by_cases hy : y ∈ A.inc '' U
      · obtain ⟨x,hx,rfl⟩ := hy
        simpa [hx] using z.high x
      · exact le_trans (by simpa using (hl.trans ht).le) (off y hy)

  profileGate {S h ε} c op ch pos he := by
    obtain ⟨a,ca,ae,az,ap⟩ := pad ⟨c.isClosed,op⟩ ch pos
    obtain ⟨b,cb,be,bz,bp⟩ := pad ⟨c.isClosed,op⟩ (ch.add (continuous_const (y := ε)))
      (fun _ => add_nonneg (pos _) he.le)
    have gap (x : S) : a x < b x := by rw [ae,be]; exact lt_add_of_pos_right _ he
    obtain ⟨i,g,hg,z⟩ := put H (p.interpolate c ca cb ap az bp (fun x hx => gap ⟨x,hx⟩))
    exact ⟨i,g,hg,z.strict,fun x => ⟨ae x ▸ z.low x,
      by simpa only [be,Pi.add_apply] using z.high x⟩,nil z bz⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

