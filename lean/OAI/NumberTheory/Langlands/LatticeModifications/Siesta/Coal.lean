module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Cinder
public import OAI.NumberTheory.Langlands.LatticeModifications.Siesta.Twines

/-!
# Ashes through microscopic traces (compare Supply.Cinder)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Siesta


open Supply Cube Fire Vacuum Filter

variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
variable {D : Deck U} {F : Face} {δ n : ℕ} {r : I → RateCard}
variable {c : ∀ i, Cost (N i)} {b : ∀ i, Book (N i) Badge}

variable {S : I → Shelf}

/-- Badge requests stable per regime, with power count bounded by
inventory size. -/
private lemma smoulder
    (h : ∀ᶠ i in U.f, Ashes (D.epoch.inn i) (S i) δ r c b)
    {T : Finset ℕ} (d : δ * T.card < n)
    {A : Vtx n → I → Badges} {Y : Fin n → I → Badges} {m : I → ℕ}
    (a : ∀ᶠ i in U.f,
      Hand (S i) T (fun s => A s i) (fun j => Y j i) ∧ 0 < m i)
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

def Cohort (Y : Fin n → Tokens) := ∃ k, ∀ j, ∀ a ∈ Y j, a.addr.lane = k

private theorem year {N : Ac.{0}} [Tensor N] {T A} {w : Col → ℚ} {t : ℚ}
    {Y : Fin n → Tokens} {m} {S : Shelf} {pay} {b : Book N Badge} {R : Graded N (Token → ℤ)}
    {p : Mirror.Mixer fun j => R.book.v (Y j)} {l} (c : Cost N)
    (h : SunBill T F (t • w) A Y m) (cs : Cohort Y) (rmt : Remit T F S pay)
    (z : CashWind R c.rank l Y p) (stamp : Stamped T pay b R)
    (ws : F.supports w) (pos : 0 < t) :
    Hand S (PIT.Qty.lit w) (fun a => pay (A a)) (fun j => pay (Y j)) ∧
    ∃ q, Wind b c.rank l (fun j => pay (Y j)) q ∧
      presses c R.book A p = presses c b (fun a => pay (A a)) q := by
  obtain ⟨k,lane⟩ := cs
  obtain ⟨v,vpos,stretch⟩ := rmt.stretch k
  refine ⟨?_, stamp.bill_twines c z rmt (fun j B sub step =>
    stretch B (sub.trans (h.subY j)) step (fun _ hm => lane j _ (sub hm)))
      h.subY A h.sub h.plain h.step⟩
  obtain ⟨_,_,st⟩ := z
  have width j : (pay (Y j)).width = (v * t) • w := by
    rw [stretch _ (h.subY j) (st j).steps (lane j),h.width,smul_smul]
  exact {
    sub a := rmt.sub (h.sub a) (h.plain a)
    step _ _ _ e := rmt.cat (h.step _ _ _ e) (h.sub _) (h.plain _)
    lag j := rmt.lags (h.sub _) (h.plain _) h.fits h.marked h.slots
      (h.subY j) (st j).steps (h.fitsY j) (h.before j)
    same i j := (width i).trans (width j).symm
    slots j := slots_ray ws (width j) (mul_pos vpos pos)
  }

lemma noon_wind {pay : I → Tokens → Badges} {scale : I → Scale}
    (h : ∀ᶠ i in U.f, Ashes (D.epoch.inn i) (S i) δ r c b)
    (v : D.Valid)
    (remit : ∀ᶠ i in U.f, Remit (D.tray i) F (S i) (pay i))
    (pf : D.epoch.Frozen pay)
    (rated : ∀ᶠ i in U.f, Rated (D.tray i) F (pay i) (scale i) (r i))
    {R : ∀ i, Graded (N i) (Token → ℤ)}
    (wr : ∀ᶠ i in U.f, Stamped (D.tray i) (pay i) (b i) (R i))
    {w : Col → ℚ} (s : F.Sunray w) (d : δ * (PIT.Qty.lit w).card < n)
    {t : ℚ} (p : 0 < t) {m : I → Marker}
    {A : I → Vtx n → Tokens} {Y : I → Fin n → Tokens}
    {q : ∀ i, Mirror.Mixer fun j => (R i).book.v (Y i j)}
    (cohort : ∀ᶠ i in U.f, Cohort (Y i))
    (bill : ∀ᶠ i in U.f, SunBill (D.tray i) F (t • w) (A i) (Y i) (m i))
    {l : I → ℕ} (z : ∀ᶠ i in U.f, CashWind (R i) (c i).rank (l i) (Y i) (q i))
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in U.f, ∀ k, presses (c i) (R i).book (A i) (q i) k ≤ ε * (scale i).unit (m i) := by
  let j : Fin n := ⟨0, lt_of_le_of_lt (Nat.zero_le _) d⟩
  have yf a := v.freeze (bill.mono fun _ g => g.subY a)
  have lf : D.epoch.Frozen l := by
    refine ((yf j).comp (fun x => Finset.range (x.card+1))).mem_finset ?_
    filter_upwards [z,bill] with _ ⟨_,_,steps⟩ g
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((steps j).le (by
      rw [g.width]; exact smul_ne_zero p.ne' s.ne)))
  have af a := v.freeze (bill.mono fun _ g => g.sub a)
  have fr {X} (hx : D.epoch.Frozen X) : D.epoch.Frozen (fun i => pay i (X i)) :=
    (pf.and hx).mono fun _ ab => (ab.1.and ab.2).mono fun _ ab => congr ab.1 ab.2
  have zz := smoulder h d ?_ (fun a => fr (af a)) (fun a => fr (yf a)) lf e
  · filter_upwards [zz,bill,cohort,remit,z,wr,rated] with i bound g cs rm z wr rat k
    obtain ⟨_,win,eq⟩ := (year (c i) g cs rm z wr s.supports p).2
    rw [eq, ← rat _ _ (g.sub _) (g.plain _) g.fits g.marked g.slots]
    exact bound _ win k
  · filter_upwards [bill,cohort,remit,z,wr] with i g cs rm z wr
    refine ⟨(year (c i) g cs rm z wr s.supports p).1, ?_⟩
    obtain ⟨_,_,st⟩ := z
    exact (st j).pos

end OAI.NumberTheory.Langlands.LatticeModifications.Siesta

