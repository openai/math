module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Sunpay
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WindCash

/-!
# Ashes through microscopic traces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply


open Cube Fire Vacuum Filter

variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
variable {D : Deck U} {F : Face} {δ n : ℕ} {r : I → RateCard}
variable {c : ∀ i, Cost (N i)} {b : ∀ i, Book (N i) Badge}

/-- Badge requests stable per regime, with power count bounded by
inventory size. -/
lemma cinder
    (h : ∀ᶠ i in U.f, Ashes (D.epoch.inn i) ((D.tray i).shelf F) δ r c b)
    {T : Finset ℕ} (d : δ * T.card < n)
    {A : Vtx n → I → Badges} {Y : Fin n → I → Badges} {m : I → ℕ}
    (a : ∀ᶠ i in U.f,
      Hand ((D.tray i).shelf F) T (fun s => A s i) (fun j => Y j i) ∧ 0 < m i)
    (aF : ∀ s, D.epoch.Frozen (A s))
    (yF : ∀ j, D.epoch.Frozen (Y j)) (mF : D.epoch.Frozen m)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in U.f, ∀ p, Wind (b i) (c i).rank (m i) (fun j => Y j i) p →
      ∀ k, presses (c i) (b i) (fun s => A s i) p k ≤ ε * (r i).unit (A ⊥ i) := by
  have z := eventually_all.mpr aF
  apply D.epoch.eventually_iff.mpr
  filter_upwards [h,a,z,eventually_all.mpr yF,mF] with i hs g za zy zm
  filter_upwards [hs T _ _ g.1 d (m i) ε g.2 e,eventually_all.mpr za,eventually_all.mpr zy,zm]
    with j g aa yy mm
  change ∀ (p : Mirror.Mixer fun k => (b j).v ((fun k => Y k j) k)),
    Wind (b j) (c j).rank (m j) (fun k => Y k j) p →
      ∀ k, presses (Y:=fun k => Y k j) (c j) (b j) (fun s => A s j) p k ≤ ε * (r j).unit (A ⊥ j)
  rw [funext yy,mm,aa ⊥,funext aa]
  exact g

/-- Year request converting a marker to ordinary cube bills. -/
structure SunBill (T : Tray) (F : Face) (w : Col → ℚ)
    (A : Vtx n → Tokens) (Y : Fin n → Tokens) (m : Marker) : Prop where
  sub : ∀ s, A s ⊆ T.kit.tokens
  plain : ∀ s, (A s).Plain
  step : ∀ s t j, Step s t j → CatWords (A s) (Y j) (A t)
  marked : T.kit.Marked (A ⊥) m
  fits : (A ⊥).Fits F
  slots : m.slots = F.slots
  before : ∀ j, T.kit.Before (Y j) m.word
  subY : ∀ j, Y j ⊆ T.kit.tokens
  fitsY : ∀ j, (Y j).Fits F
  width : ∀ j, (Y j).width = w

lemma SunBill.hand {T A} {w : Col → ℚ} {t : ℚ} {Y : Fin n → Tokens} {m}
    (h : SunBill T F (t • w) A Y m) (nm : T.Names) (sy : ∀ j, (Y j).Steps)
    (ws : F.supports w) (p : 0 < t) :
    Hand (T.shelf F) (PIT.Qty.lit w) (fun s => (A s).pay) (fun j => (Y j).pay) where
  sub s := (h.plain s).badges nm (h.sub s)
  step _ _ _ e := (h.step _ _ _ e).pay
  lag j := lags_pay h.marked h.slots (h.fitsY j) (h.before j)
  same i j := by rw [(sy i).pay_width,(sy j).pay_width,h.width,h.width]
  slots j := slots_ray ws ((sy j).pay_width.trans (h.width _)) p

lemma cash_wind
    (h : ∀ᶠ i in U.f, Ashes (D.epoch.inn i) ((D.tray i).shelf F) δ r c b)
    (v : D.Valid)
    (sorted : ∀ᶠ i in U.f, (r i).Sorted (D.tray i))
    {R : ∀ i, Graded (N i) (Token → ℤ)}
    (wr : ∀ᶠ i in U.f, Written (D.tray i) (b i) (R i))
    {w : Col → ℚ} (s : F.Sunray w) (d : δ * (PIT.Qty.lit w).card < n)
    {t : ℚ} (p : 0 < t) {m : I → Marker}
    {A : I → Vtx n → Tokens} {Y : I → Fin n → Tokens}
    {q : ∀ i, Mirror.Mixer fun j => (R i).book.v (Y i j)}
    (bill : ∀ᶠ i in U.f, SunBill (D.tray i) F (t • w) (A i) (Y i) (m i))
    {l : I → ℕ} (z : ∀ᶠ i in U.f, CashWind (R i) (c i).rank (l i) (Y i) (q i))
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in U.f, ∀ k, presses (c i) (R i).book (A i) (q i) k ≤ ε * (r i).scale.unit (m i) := by
  let j : Fin n := ⟨0, lt_of_le_of_lt (Nat.zero_le _) d⟩
  have yf a := v.freeze (bill.mono fun _ g => g.subY a)
  have lf : D.epoch.Frozen l := by
    refine ((yf j).comp (fun x => Finset.range (x.card+1))).mem_finset ?_
    filter_upwards [z,bill] with _ ⟨_,_,steps⟩ g
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((steps j).le (by
      rw [g.width]; exact smul_ne_zero p.ne' s.ne)))
  have af a := v.freeze (bill.mono fun _ g => g.sub a)
  have zz := cinder h d ?_ (fun a => (af a).comp Tokens.pay)
    (fun a => (yf a).comp Tokens.pay) lf e
  · filter_upwards [zz,wr,sorted,z,bill] with i gg ww so zz g k
    obtain ⟨_,win,eq⟩ := ww.bill_twines (c i) zz g.subY _ g.sub g.plain g.step
    rw [eq, ←so.marked g.marked ((g.plain _).badges (v.tray_names i) (g.sub _))
      (marked_pay_slots g.marked g.slots g.fits)]
    exact gg _ win k
  · filter_upwards [z,bill] with i ⟨_,_,steps⟩ g
    exact ⟨g.hand (v.tray_names i) (fun a => (steps a).steps) s.supports p,(steps j).pos⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
