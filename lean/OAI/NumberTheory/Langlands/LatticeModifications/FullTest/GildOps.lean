module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Gild
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.Length.EGap
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ink
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-!
# Price transfer for foil arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I} {v : Viewer M}
variable {a b : Batch M.N} {f : MX M a b}

/-- Negligible length losses. -/
def Glistens (U : UFrame I) (v : Viewer M) {a b} (f : MX M a b) :=
  Tendsto (fun i => len _ (v.map f i).ker.obj) U.f (𝓝 0) ∧
  Tendsto (fun i => len _ (v.map f i).range.quot) U.f (𝓝 0)

lemma Foil.glistens [FoilLaw] (h : Foil s.U f)
    (d : Bare.Dock s v.lamp) {x m} (p : Twinkle s x m a) (q : Twinkle s x m b) :
    Glistens s.U v f := by
  have t : (f.tape v.mask).Neutral s v.lamp :=
    FoilLaw.neutral d.aboard p q (h.mono fun _ k => k _)
  have ν (i) (X : (v.lamp i).C) : (v.lamp i).ν X = len _ X := by
    rw [Lamp.ν,d.factor,one_mul,Lamp.deep,d.depth]
    simp
    simpa using (len _).sb_add_quot (⊥ : Sb X)
  simp only [Tape.Neutral, Thin, ν] at t
  exact t

variable {U : UFrame I}

lemma Glistens.diff (h : Glistens U v f) :
    Tendsto (fun i => len _ (v.obj a i) - len _ (v.obj b i)) U.f (𝓝 0) := by
  refine (show Tendsto (fun i => len _ (v.map f i).ker.obj - len _ (v.map f i).range.quot)
      _ (𝓝 0) by simpa only [sub_zero] using h.1.sub h.2).congr' (.of_forall fun i => ?_)
  dsimp only
  rw [← (len _).ker_add_rk (v.map f i), ← (len _).sb_add_quot (v.map f i).range]
  simp [Length.rk, sub_eq_add_neg, add_assoc]
  rfl

lemma Glistens.transfer (h : Glistens U v f) :
    (U.ranked _).ok (v.obj a) ↔ (U.ranked _).ok (v.obj b) := by
  rw [U.ranked_ok,U.ranked_ok]
  constructor <;> rintro ⟨c,hc⟩ <;> refine ⟨c+1, ?_⟩ <;>
    filter_upwards [hc,h.diff.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0)
      (by norm_num : (0:ℝ) < 1))] with i hi ⟨l,r⟩ <;> linarith only [hi,l,r]

variable [Serre.Available.{0}]

private lemma total {C : I → Ac.{0}} [∀ i, Abel (C i)] (P : ULPlan U C)
    {X Y : ∀ i, C i} (f : ∀ i, Mor (X i) (Y i)) (x : P.ok X) (y : P.ok Y)
    (ker : Tendsto (fun i => P.weight i (f i).ker.obj) U.f (𝓝 0))
    (quo : Tendsto (fun i => P.weight i (f i).range.quot) U.f (𝓝 0)) :
    (P.totalMap X Y f).IsIso := by
  rw [ULPlan.totalMap, dite_eq_left ⟨x,y⟩]
  refine (IsoA.hom_isIso _).seq (Mor.IsIso.seq ?_ (IsoA.inv_isIso _))
  rw [Mor.isIso_iff, Mor.monic_iff_ker, Mor.epic_iff_range,
    ← P.sub_ker, ← P.sub_range, ← le_bot_iff, ← top_le_iff,
    ← P.sub_bot (P.obj X x), ← P.sub_top (P.obj Y y), P.sub_le_iff, P.sub_le_iff]
  simp only [Length.eGap_bot, Length.eGap_top_left]
  exact ⟨ker,quo⟩

lemma Glistens.see {D : Type} {p q : Sheet M.N D} {f}
    (h : Glistens U v f) (k : (U.ranked _).ok (v.obj p.box)) :
    ((v.reader U).map p q f).IsIso := by
  have step {Z : I → ℝ} (z : Tendsto Z U.f (𝓝 0)) :
      Tendsto (fun i => ENNReal.ofReal (Z i)) U.f (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp z
  exact total _ (v.map f) k (h.transfer.mp k) (step h.1) (step h.2)

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

/-!
# Operations with foil arrows
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest


open PIT Supply Filter

variable {I : Type} {M : Machine I}

namespace GildUp
variable {i : I} {p q : Pkt (M.N i) Grade}
variable {g : Mat (M.R i) (M.bench i).A p q}

/-- Same criterion with a flexible choice of indexing type. -/
theorem ofInk {J : Type} {A B D : J → Tokens} {X}
    {a : Dial M i p A X} {b : Dial M i q B X}
    {v : ∀ j, EntryCoin M i (D j)}
    (n : ∀ j, 0 ≤ (D j).width) (m : ∀ j, Mint M i _ (v j)) (w : a.Ink b v g) :
    GildUp M i g :=
  ⟨_,_,_,_,_,_,_,fun _ => n _,fun _ => m _,w.reindex a.idx.symm⟩

def Slot (M : Machine I) (i : I) (p q : Pkt (M.N i) Grade) :=
  ∃ (J : Type) (A B D : J → Tokens) (X : J → M.N i)
    (_a : Dial M i p A X) (_b : Dial M i q B X),
    (∀ j, 0 ≤ (D j).width) ∧ ∀ j, deg (A j) + deg (D j) = deg (B j)

lemma find (s : Spigot.Supply (M.bench i).rank) {r} (h : (M.bench i).S.Bank r)
    (z : Slot M i p q) :
    ∃ g : Mat (M.R i) (M.bench i).A p q, GildUp M i g ∧ Hands M i r g := by
  obtain ⟨J,A,B,D,X,a,b,d,e⟩ := z
  choose v m t using fun j => mint_bank s h (D j)
  have w := a.ink_paint b v e
  exact ⟨_, ofInk d m w,w.supports t⟩

end GildUp

variable {U : UFrame I} {a b c : Batch M.N}

theorem Foil.find (s : ∀ i, Spigot.Supply (M.bench i).rank) {r : Region M}
    (h : ∀ᶠ i in U.f, (M.bench i).S.Bank (r i))
    (z : ∀ᶠ i in U.f, GildUp.Slot M i (a i) (b i)) :
    ∃ f : MX M a b, Foil U f ∧ f.Uses U r := by
  let g i := Classical.epsilon fun g : Mat (M.R i) (M.bench i).A (a i) (b i) =>
    GildUp M i g ∧ Hands M i (r i) g
  have t : ∀ᶠ i in U.f, GildUp M i (g i) ∧ Hands M i (r i) (g i) := by
    filter_upwards [h,z] with i hi zi
    exact Classical.epsilon_spec (GildUp.find (s i) hi zi)
  exact ⟨fun i _ => g i,t.mono (fun _ m _ => m.1),t.mono (fun _ m _ => m.2)⟩

variable {f : MX M a b}

/-- Combining two dials on batches with disjoint inventories. -/
private lemma pair {i : I} (h : Disjoint (a.use i) (b.use i))
    {J K A B X Y} (d : Dial M i (a i) A X) (e : Dial M i (b i) B Y) :
    ∃ C : J × K → Tokens, ∀ j k, deg (A j) + deg (B k) = deg (C (j,k)) :=
  ⟨fun jk => A jk.1 ∪ B jk.2, fun j k =>
    (deg_union (h.mono (by rw [← d.wd]; exact a.subset_use _ _)
      (by rw [← e.wd]; exact b.subset_use _ _))).symm⟩

lemma Foil.wl (h : Foil U f)
    (k : c.Clean U) (d : Fresh U c a) (e : Fresh U c b) :
    Foil U (f.wl c) := by
  filter_upwards [h,k,d,e] with i hi ki di ei j
  obtain ⟨_,_,_,_,s,t,_,n,m,w⟩ := hi j
  let u := Dial.basic (M := M) ki
  obtain ⟨_,z⟩ := pair di u s
  obtain ⟨_,y⟩ := pair ei u t
  exact GildUp.ofInk (fun _ => n _) (fun _ => m _) (w.wl u z y)

lemma Foil.wr (h : Foil U f)
    (k : c.Clean U) (d : Fresh U a c) (e : Fresh U b c) :
    Foil U (f.wr c) := by
  filter_upwards [h,k,d,e] with i hi ki di ei j
  obtain ⟨_,_,_,_,s,t,_,n,m,w⟩ := hi j
  let u := Dial.basic (M := M) ki
  obtain ⟨_,z⟩ := pair di s u
  obtain ⟨_,y⟩ := pair ei t u
  exact GildUp.ofInk (fun _ => n _) (fun _ => m _) (w.wr u z y)

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
