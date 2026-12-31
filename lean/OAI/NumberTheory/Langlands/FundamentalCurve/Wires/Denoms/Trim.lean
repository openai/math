module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Bounds
public import OAI.NumberTheory.Langlands.FundamentalCurve.Stability
public import OAI.NumberTheory.Langlands.FundamentalCurve.LongView

/-!
# Lower sandwich criterion

Mixed division once provided a pole bound: approximate using trimmed
lower denominators; strictness by envelope margin as for ordinary denominators.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {D : W.Denoms} {X Y Z T : W.C} {U F : Pattern G.Z} {d : G.Z → G.Z → Mor X X}

/-- Binary full background at distinct legs. -/
@[expose] public def Admits (D : W.Denoms) {X Y : W.C} (d : G.Z → G.Z → Mor X Y) : Prop := D.Binary ⊥ d

/-- Trims (P ▷ d ▷ T) to ordinary denominators of arbitrarily close size. -/
@[expose] public def Trims (D : W.Denoms) (U : Pattern G.Z)
    (d : G.Z → G.Z → Mor X X) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (Y Z : W.C) (i : G.Z → G.Z → Mor Y X) (p : G.Z → G.Z → Mor X Z),
      D.Admits i ∧ D.Admits p ∧
      D.Has U (fun x y => i x y ≫ₐ d x y ≫ₐ p x y) ∧ W.size X < W.size Y + ε

variable [W.Laws] [D.Laws] [G.LambdaRules] [A.Top] [W.AmpPack]

variable {dx : G.Z → G.Z → Mor X Y}

public lemma Admits.strict (h : D.Admits dx) (x y) : W.score.Strict (dx x y) :=
  (Binary.selected h).eligible.strict x y


omit [W.AmpPack] in
public lemma Admits.wr (h : D.Admits dx) (Z) : D.Admits (fun x y => dx x y ▷ₐ Z) :=
  Background.wr h Z

omit [W.AmpPack] in
public lemma Admits.wl (h : D.Admits dx) (Z) : D.Admits (fun x y => Z ◁ₐ dx x y) :=
  Background.wl h Z

omit [W.AmpPack] in
public lemma Admits.seq (h : D.Admits dx) {dy : G.Z → G.Z → Mor Y Z} (h' : D.Admits dy) :
    D.Admits (fun x y => dx x y ≫ₐ dy x y) :=
  Background.seq h h'

omit [W.AmpPack] in
public lemma Trims.wr (h : D.Trims U d) {Z} (hz : 0 < W.size Z) :
    D.Trims U (fun x y => d x y ▷ₐ Z) := by
  intro ε he
  obtain ⟨_,_,_,_,hi,hp,r,a⟩ := h _ (div_pos he hz)
  refine ⟨_,_,_,_,hi.wr Z,hp.wr Z, ?_,?_⟩
  · simpa only [← wr_seq] using D.amp r Z hz
  · rw [W.size_tensor, W.size_tensor]
    have : W.size X - _ < ε / W.size Z := sub_lt_iff_lt_add'.mpr a
    rw [lt_div_iff₀ hz] at this
    linarith

/-- Rank closure. -/
public lemma Admits.limit {f : G.Z → G.Z → Mor X Y}
    (hs : ∀ x y, W.score.Strict (f x y))
    (hg : W.score.Growth (Context.two G.Z ⊥) (fun p => f (p 0) (p 1)))
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, D.Admits g ∧ ∀ x y, W.score.rank (g x y - f x y) < ε) :
    D.Admits f :=
  ⟨(D.selection.limit (fun ε he => by
    obtain ⟨g,hg,e⟩ := h ε he; exact ⟨g,Binary.selected hg,e⟩) hs).two _, hg⟩

open Ground

omit [A.Top] [W.AmpPack] in
-- As in Eligible pole_gain; here only need strictness.
private lemma gain
    {x y} {a : Mor X Y} {b : Mor Y Z}
    (ha : W.score.Strict a) (hb : W.score.Pole U x y b)
    (out : x / y ∉ U.carrier) (h : U.Envelope F) (ht : G.TestsAt W.score.nu F x y a) :
    W.score.Strict (a ≫ₐ b) := by
  refine ⟨W.seq.rat ha.rat hb.rat, fun p => ?_⟩
  by_cases hp : p ∈ Set.range A.inc
  swap; · exact ((ha.strictAt p).seq (hb.wandering hp)).ok
  obtain ⟨χ, rfl⟩ := hp
  by_cases hi : χ ∈ G.incidence x y U.carrier
  swap
  · exact ((ha.strictAt _).seq
      ⟨hb.rat, by simpa [D_out hi] using hb.depth χ⟩).ok
  have bnd := EReal.coe_ennreal_lt_coe_ennreal_iff.mpr (D_margin h out hi)
  apply le_trans _ (W.seq.depth _ ha.rat hb.rat)
  apply le_trans _ (add_le_add (ht.depth χ) (hb.depth χ))
  rw [← sub_eq_add_neg]
  exact (EReal.sub_pos.mpr bnd).le

variable [W.Sylvester]

public theorem Trims.division (hd : D.Trims U d) (sh : W.Shield U d) (h : D.Admits d)
    {f : G.Z → G.Z → Mor Y X} (hf : D.Admits f)
    (ht : G.Tests W.score.nu F f) (he : U.Envelope F) :
    ∃ q, D.Admits q ∧ Quotient U d f q := by
  have aux (x y) : ∃ q : Mor Y X, q ≫ₐ d x y = f x y ∧ (0 < U (x/y) → q = 0) ∧
      W.score.Strict q ∧ W.score.height q ≤ W.score.height (f x y) + W.score.height (d x y) := by
    have r := (h.strict x y).rat
    have s := (hf.strict x y).rat
    by_cases hx : x / y ∈ U.carrier
    · refine ⟨0, ?_, fun _ => rfl,W.score.strict_zero,?_⟩
      · rw [(ht x y).zero ((U.nonneg _).trans_lt (he.margin _ hx)), Mor.zero_seq]
      · rw [W.score.height_zero]
        exact add_nonneg (W.score.height_nonneg s) (W.score.height_nonneg r)
    · have hu := U.of_notMem hx
      obtain ⟨e, eq, hp⟩ := sh x y hu
      rw [← eq] at r ⊢
      refine ⟨f x y ≫ₐ e.inv, ?_, fun hp => (hp.ne hu.symm).elim,
        gain (hf.strict x y) hp hx he (ht x y),
        (W.seq.height s hp.rat).trans_eq ?_⟩
      · rw [Mor.seq_assoc,e.inv_hom,Mor.seq_aid]
      · rw [(W.inverse e).height r]
  choose q seq zero strict hh using aux

  refine ⟨q, Admits.limit strict (hf.2.le_add h.2 (fun _ => hh _ _)) (fun ε hε => ?_), seq, zero⟩
  obtain ⟨Z,T,i,p,hi,hp,den,gap⟩ := hd _ hε
  obtain ⟨g,hg,r⟩ := Binary.division (D := D) (p := ⊥)
    (f := fun x y => f x y ≫ₐ p x y) (hf.seq hp) den he (fun x y =>
    W.seq.testsAt_left (hf.strict x y).rat (hp.strict x y) (ht x y))
  refine ⟨_, (show D.Admits g from hg).seq hi, fun x y => ?_⟩
  rcases (U.nonneg (x/y)).eq_or_lt with hx|hx
  · obtain ⟨e,eq,_⟩ := D.pole den x y hx.symm
    have k : W.size Z ≤ W.score.rank (d x y ≫ₐ p x y) := by
      rw [← W.rank_iso e,eq]; exact W.seq.rank_right ..
    have a := W.sylvester ((g x y ≫ₐ i x y) - q x y) (aid _) (d x y ≫ₐ p x y)
    rw [Mor.aid_seq,Mor.seq_aid,W.rank_aid,
      Mor.sub_seq, Mor.seq_assoc, r.seq, ← Mor.seq_assoc (q x y), seq, sub_self, W.score.rank_zero] at a
    linarith
  · rw [r.zero _ _ hx, zero _ _ hx,Mor.zero_seq,sub_self,W.score.rank_zero]
    exact hε

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
