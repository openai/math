module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Calm
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Modulus
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Loan

/-!
# Calm at a foundation

Lift the passive single insertion estimates through cash pockets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Insert
open scoped Ac

theorem Lamp.Good.damage_coin {B : Bench} {p : Lamp B} (h : p.Good)
    {X Y Z E T : B.N} {m : Mor (X ⊗ₒ Y) Z} {q : Mor T (Y ⊗ₒ E)}
    {g : Coin B Y} {tol t}
    (b : Single p.cost m tol t) (x : TurnedVia g q) (k : OK p.cost tol q) :
    p.damage (spend m g) ≤ p.unit * (t+t+(B.rank Z - B.rank X)) := by
  obtain ⟨e,v,d,i,j,rfl,r,s⟩ := x
  rw [spend_cash,h.damage_iso_seq (pocket_iso _ r),h.damage_seq_iso _ (redeem_iso _ s),
    h.damage_passive]
  apply mul_le_mul_of_nonneg_left _ h.unit_pos.le
  have b := b q e k v d
  have r : p.cost.rank (X ⊗ₒ v.carrier) = B.rank X := by
    change B.rank _ = _
    rw [B.rank_tensor,d.rank,mul_one]
  have u : p.cost.rank (Z ⊗ₒ E ⊗ₒ v.carrier) = B.rank Z := by
    change B.rank _ = _
    rw [B.rank_tensor,B.rank_tensor,e,d.rank,mul_one,mul_one]
  rw [Cost.loss,r] at b
  rw [Cost.loss,Cost.deficit,r,u]
  linarith

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}

theorem Foundation.calm (h : Foundation s p) : Calm s p := by
  obtain ⟨v,hv⟩ := h.positive
  obtain ⟨c,hc⟩ := h.bound
  obtain ⟨i,hi⟩ := hc.exists
  have cp := lt_of_lt_of_le (h.furnished i).unit_pos hi
  intro R ε hr he
  have rr : R ≤ R+R := le_add_of_nonneg_right hr.le
  let u := ε/c/5
  have uu : 0 < u := by unfold u; positivity
  have eu : c * (5*u) = ε := by unfold u; field_simp
  obtain ⟨d,dp,w⟩ := width_modulus (τ := Unit) isCompact_univ
    (hv.continuous.comp continuous_snd) R uu
  refine ⟨d,dp,fun δ e => ?_⟩
  obtain ⟨η,f,_,ck⟩ := hv.checks (R+R) u δ uu e
  refine ⟨η,f,?_⟩
  filter_upwards [hc,ck] with i l k
  have one {A B : Tokens} {m} {tol} {E T : M.N i} {q : Mor T (M.V i B ⊗ₒ E)} {g : EntryCoin M i B}
      (a : TestWord s.F (s.K i) R A m) (b : Box s.F (s.K i) R B)
      (y : ∀ j, B.widthR j ≤ d) (dj : Disjoint A B) (bf : (s.K i).Before B m.word)
      (t : TurnedVia g q) (o : OK (p i).cost tol q)
      (z : Single (p i).cost ((M.book i).mul A B (A ∪ B)) tol (u*(s.s i).unit m)) :
      (p i).damage (put M i A B (A ∪ B) g) / (s.s i).unit m ≤ ε := by
    apply le_trans (div_le_div_of_nonneg_right ((h.furnished i).damage_coin z t o)
      ((s.s i).unit_pos m).le)
    rw [mul_div_assoc,add_div,add_div,sub_div,mul_div_cancel_right₀ _ ((s.s i).unit_pos m).ne',
      ← eu]
    apply le_trans _ (mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ 5*u))
    apply mul_le_mul_of_nonneg_left _ (h.furnished i).unit_pos.le
    have x := (abs_le.mp (k.rank (a.union b dj bf))).2
    rw [Tokens.widthR_union dj] at x
    change u+u+((p i).cost.rank ((M.book i).v (A ∪ B)) / _ -
      (p i).cost.rank ((M.book i).v A) / _) ≤ _
    have ew : |v (A.widthR+B.widthR) - v A.widthR| ≤ u :=
      w () trivial _ _ a.widthR_nonneg a.bound b.widthR_nonneg y
    linarith only [x,(abs_le.mp (k.rank (a.mono rr))).1,(abs_le.mp ew).2]
  constructor
  · intro B g b y t A m a dj bf
    obtain ⟨_,_,_,_,s,t⟩|⟨rfl,j⟩ := t
    · exact one a b y dj bf t (.inl ⟨_,s⟩) (k.insert (a.mono rr) (b.mono rr) dj bf)
    · rw [Finset.union_empty,(h.furnished i).damage_iso (put_empty_iso j),zero_div]
      exact he.le
  · intro B n g b pos y t A m a dj bf
    obtain ⟨_,_,_,v,t⟩ := t
    exact one a b.toBox y dj bf v (.inr ⟨_,rfl,t⟩)
      (k.trim (a.mono rr) (b.mono rr) dj bf pos)

theorem Foundation.vacant (h : Foundation s p)
    {B : I → Tokens} {g : Coins M B}
    (a : Allowed s.U s.K s.F B)
    (w : Approaches s.U s.F (fun i => (B i).width) 0)
    (k : ∀ᶠ i in s.U.f, Mint M i _ (g i)) :
    Vacant s p g :=
  (h.calm.mint a w k).vacant

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
