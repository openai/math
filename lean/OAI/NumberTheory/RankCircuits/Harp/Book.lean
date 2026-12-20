/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Soft
public import OAI.NumberTheory.RankCircuits.Spectral.Stacks
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open EC Igneous Square NSA Growth

abbrev Book (E : Env) (I : Obj.{0}) := I ⟶ᵢ Line E

variable {E : Env} {I J N : Obj.{0}}

@[internal] def overlay (d : Book E I) (n : Book E J) : Book E (I ×ᵢ J) :=
  ★(Spectral.overlays d n)

theorem overlay_apply (d : Book E I) (n : Book E J) (p) :
    overlay d n p = d (ifst p) * n (isnd p) := by standardize; rfl

@[internal] def patchBook (c : ToneSpace E ⟶ᵢ I) : Book E (ToneSpace E) :=
  ★(Spectral.patches _ c)

theorem patchBook_apply (c : ToneSpace E ⟶ᵢ I) (x y) [Decidable (c y = c x)] :
    patchBook c x y = if c y = c x then 1 else 0 := by
  split <;> rename_i h <;> standardize with h <;> simp [Spectral.patches,h]

@[internal] def oneBook (u : Line E) : Book E (fixed Unit) := iconst _ u

theorem oneBook_apply (u : Line E) (i) : oneBook u i = u := by standardize; rfl

def CheapBook (u : Book E I) := ∀ i, Soft (u i)

theorem CheapBook.overlay {d : Book E I} {n : Book E J} (h : CheapBook d) (g : CheapBook n) :
    CheapBook (overlay d n) := by intro p; rw [overlay_apply]; exact (h _).mul (g _)

theorem Soft.oneBook {u : Line E} (h : Soft u) : CheapBook (oneBook u) := by
  intro i; rw [oneBook_apply]; exact h

theorem cheap_patchBook (c : ToneSpace E ⟶ᵢ I) : CheapBook (patchBook c) := by
  classical
  intro x y; rw [patchBook_apply]; split
  · rw [NF.weil_one]; trop
  · rw [NF.weil_zero]; trop

theorem toneSmall (E : Env) : heightS.Small (ToneSpace E) :=
  ⟨inferInstance, by trop⟩

/-- Height-scale-cardinality and cheap book. -/
structure Portable (d : Book E I) : Prop where
  small : heightS.Small I
  cheap : CheapBook d

theorem Portable.overlay {d : Book E I} {n : Book E J} (h : Portable d) (g : Portable n) :
    Portable (overlay d n) :=
  letI := h.small
  letI := g.small
  ⟨inferInstance, h.cheap.overlay g.cheap⟩

theorem portable_patchBook (c : ToneSpace E ⟶ᵢ I) : Portable (patchBook c) :=
  ⟨toneSmall _,cheap_patchBook _⟩

theorem portable_oneBook {u : Line E} (h : Soft u) : Portable (oneBook u) :=
  ⟨inferInstance,h.oneBook⟩

@[internal] def blend (d : Book E I) (c : I ⟶ᵢ (field E).K) : Line E :=
  ★(fun x => ∑ᶠ i, c i * d i x)

def Written (d : Book E I) (u : Line E) :=
  ∃ c, (∀ i, heightS.Mod (NF.weil (c i))) ∧ blend d c = u

theorem weil_bound {k : NF} (h : HFinite I) (u : I ⟶ᵢ k.K) (g : ∀ i, heightS.Mod (NF.weil (u i))) :
    ∃ t, heightS.Mod t ∧ ∀ i, NF.weil (u i) ≤ t := by
  by_cases ne : Nonempty I
  · obtain ⟨m, hm⟩ : ∃ m, ∀ i, NF.weil (u i) ≤ NF.weil (u m) := by
      standardize with h ne; exact Finite.exists_max (fun i => ht (u i))
    exact ⟨_,g m,hm⟩
  · exact ⟨0, by trop, fun i => (ne ⟨i⟩).elim⟩

theorem Portable.bound {d : Book E I} (h : Portable d) :
    ∃ t, heightS.Mod t ∧ ∀ i p, NF.weil (d i p) ≤ t := by
  have := h.small.finite
  let f : (I ×ᵢ ToneSpace E) ⟶ᵢ (field E).K := opack fun v => d (ifst v) (isnd v)
  have g (v) : heightS.Mod (NF.weil (f v)) := by
    rw [show f v = d (ifst v) (isnd v) by unfold f; standardize; rfl]
    exact h.cheap _ _
  obtain ⟨t,ht,hv⟩ := weil_bound inferInstance f g
  exact ⟨t,ht,fun i p => by
    rw [show d i p = f (ipair i p) by unfold f; standardize; rfl]
    exact hv _⟩

theorem Written.soft {d : Book E I} {u : Line E} (h : Written d u) (hd : Portable d) :
    Soft u := by
  obtain ⟨c,hc,rfl⟩ := h
  obtain ⟨s,hs,bs⟩ := weil_bound hd.small.finite c hc
  obtain ⟨t,ht,bt⟩ := hd.bound
  intro p
  have f := hd.small.finite
  have : NF.weil (blend d c p) ≤ hcard I * (s+t) + hcard I := by
    standardize with bs bt f
    let := Fintype.ofFinite I
    dsimp only
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
    refine (ht_sum_le ..).trans (add_le_add ?_ ?_)
    · exact (Finset.sum_le_sum (fun i _ => (ht_mul_le ..).trans
        (add_le_add (bs i) (bt i p)))).trans (by simp [mul_add])
    · rw [Finset.card_univ]
      exact Real.log_le_self (by positivity)
  trop [hd.small.mod]

@[internal] def Buys (a : Book E I) (d : Book E J) (n : Book E N) :=
  ★[j := job E](Spectral.ReadsWith j.incl a d n)

private theorem counted {a : Book E I} {d : Book E J} {n : Book E N}
    (fi : HFinite I) (fj : HFinite J) (fn : HFinite N)
    (h : Buys a d n) {H : ℝˢ} (hH : 1 ≤ H)
    (ha : ∀ i p, NF.weil (a i p) ≤ H)
    (hd : ∀ j p, NF.weil (d j p) ≤ H)
    (hn : ∀ l p, NF.weil (n l p) ≤ H)
    (hE : (hcard (ToneSpace E) : ℝˢ) ≤ H) :
    let bill := ((hcard J:ℝˢ) + hcard I * hcard N)^2 * (4*H)
    ∃ c, Ringing (blend d c) ∧ (∀ j, NF.weil (c j) ≤ bill) ∧
      ∀ i, ∃ e, blend n e = blend d c * a i ∧ ∀ l, NF.weil (e l) ≤ bill := by
  dsimp only
  standardize with fi fj fn h hH ha hd hn hE
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let := Fintype.ofFinite N
  simp only [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
  rw [Nat.card_eq_fintype_card] at hE
  obtain ⟨c,e,hc,he,bc,be⟩ := Spectral.ReadsWith.descend h hH
    ((Real.log_le_self (by positivity)).trans hE) ha hd hn
  exact ⟨c,hc,bc, fun i => ⟨e i,funext fun p => (he i p).symm,be i⟩⟩

theorem Buys.fund {a : Book E I} {d : Book E J} {n : Book E N}
    (h : Buys a d n) (ha : Portable a) (hd : Portable d) (hn : Portable n) :
    ∃ k, Ringing k ∧ Written d k ∧ ∀ i, Written n (k * a i) := by
  obtain ⟨A,hA,gA⟩ := ha.bound
  obtain ⟨D,hD,gD⟩ := hd.bound
  obtain ⟨B,hB,gB⟩ := hn.bound
  let H := max (max A D) (max B (hcard (ToneSpace E)))
  have pp : heightS.Mod H ∧ 1 ≤ H ∧ A ≤ H ∧ D ≤ H ∧ B ≤ H ∧
      (hcard (ToneSpace E) : ℝˢ) ≤ H := by unfold H; trop
  rcases pp with ⟨pm,po,pa,pd,pb,pE⟩
  have price : heightS.Mod (((hcard J:ℝˢ) + hcard I * hcard N)^2 * (4*H)) := by
    trop only [pm,ha.small.mod,hd.small.mod,hn.small.mod]
  obtain ⟨c,hc,bc,g⟩ := counted ha.small.finite hd.small.finite hn.small.finite h po
    (fun i p => (gA i p).trans pa) (fun i p => (gD i p).trans pd) (fun i p => (gB i p).trans pb) pE
  refine ⟨_,hc,⟨c,fun j => by trop only [price,bc j],rfl⟩,fun i => ?_⟩
  obtain ⟨e,eq,b⟩ := g i
  exact ⟨e,fun j => by trop only [price,b j],eq⟩

end OAI.NumberTheory.RankCircuits.Harp
