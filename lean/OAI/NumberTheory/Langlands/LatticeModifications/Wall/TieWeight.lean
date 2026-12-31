module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Forge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop.Detailed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.EnergyCrop

/-!
# Chunk prices on walls / II. Multiplicity of a tie

Paper 4, pressure saturation. Consider the row measure (pure
charge) at the whole sum of adjusted bid lines. Locally a single bid
has numerical dimension at most the multiplicity of the tie, namely
number of winners minus one. This costs no global generation: apply
a vertical support rule to the excess *divisors* of winning colors,
using only local numerical triviality (via etching) of each corresponding
adjusted individual cost.

Therefore charged rows have at least the critical number of ties.
Also the chunks without ties can be omitted in computing the charge,
so coupons need only keep tied chunks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Forge
open Insertion AG Farm Filter

variable {Z J C : Type*} [Fintype J] [Fintype C] [Nonempty C]
variable {R : Roster} {S : Shape R}
variable (F : Forge Z J C) (D : Till S Z) (L : J → D.Horizon) (i : D.Stage)

/-- Weight class, to take the pure power of. -/
def weight : D.H i :=
  (∑ j, L j) i - D.fc i (∑ j, F.bid j)

/-- The properties of a detailed Crop wrt the weight. -/
structure Counts (c : (D.farm i).Crop) : Prop where
  weak : F.weight D L i ∈ (D.farm i).special.gd.weak
  detect (r) : c.load (F.weight D L i) r ≠ 0 →
    c.dim ≤ ties ((F.grid (D.look i (c.row r))).close 0)
  trim (r) (s : Finset J) : tied ((F.grid (D.look i (c.row r))).close 0) ⊆ s →
    c.load (F.weight D L i) r =
      c.load ((∑ j ∈ s, L j) i - D.fc i (∑ j ∈ s, F.bid j)) r

variable {F D L i} {c : (D.farm i).Crop} {τ : ℝ}

lemma Counts.nonneg (cnt : F.Counts D L i c) (hc : c.Honest) (r) :
    0 ≤ c.load (F.weight D L i) r :=
  hc.load_nonneg (mild_of_weak cnt.weak _)

omit [Fintype J] [Fintype C] [Nonempty C] in
private lemma specificity (h : D.Good) (fi : D.Fine i) {f g : Z → ℝ} (rf : D.Resolved i f)
    (rg : D.Resolved i g) (le : f ≤ g)
    (y y' : D.Arc i) (e : y.center ⤳ y'.center) (a : g (D.look i y') = f (D.look i y')) :
    g (D.look i y) = f (D.look i y) := by
  have eff := (rg.sub rf).eff fi h.money_pos.le fun _ => sub_nonneg.mpr (le _)
  by_contra ne
  have intro : y.center ∈ VDivR.supp (D.fee i (g - f)) :=
    ((rg.sub rf).support_iff h fi eff y).mpr (sub_pos.mpr ((le _).lt_of_ne (Ne.symm ne)))
  have later : y'.center ∉ VDivR.supp (D.fee i (g - f)) := by
    rw [(rg.sub rf).support_iff h fi eff y',Pi.sub_apply,a,sub_self]
    exact lt_irrefl _
  exact later (e.mem_closed (eff.closed fi.good.toRegular) intro)
omit [Fintype J] in
private lemma cap (h : D.Good) (a : F.Good D L τ) (j : J) :
    ∀ᶠ i in D.filter, ∀ (c : (D.farm i).Crop) (hc : c.Detailed) (r : c.ι),
      (hc.toHonest.sheet 1).Cap r (L j i, D.fee i (F.bid j))
        (((F.grid (D.look i (c.row r))).close 0 j).card - 1) := by
  filter_upwards [h.fine,(a.bid h j).paid.ev,
      eventually_all.mpr fun k => (a.etch j k).paid.ev,
      eventually_all.mpr fun k => (a.etch j k).mild]
    with i fi bidRes costRes mild c hc r ls
  let y := c.row r
  let z := D.look i y
  let close := (F.grid z).close 0 j
  have ne : close.Nonempty := Grid.close_nonempty _ le_rfl j
  let M := D.farm i
  let d (k : C) := D.fee i (F.cost j k - F.bid j)
  let B := L j i - D.fc i (F.bid j)
  have diff (k) : B - M.cl (d k) = L j i - D.fc i (F.cost j k) := by
    change L j i - D.fc i _ - D.fc i (_ - _) = _
    rw [map_sub]; abel
  let tail := ls.map M.adjust
  rw [hc.toHonest.sheet_cup,List.map_append,List.map_replicate]
  change c.mass (List.replicate (close.card - 1 + 1) B ++ tail) r = 0
  rw [Nat.sub_add_cancel (Finset.card_pos.mpr ne)]
  let ds := close.toList.map d
  refine Eq.trans (b := c.mass (ds.map M.cl ++ tail) r) ?_ ?_
  · suffices ∀ ks : List C, (∀ k ∈ ks, k ∈ close) → List.Forall₂
        (fun b b' => Mild y (b - b') ∧ Mild y (b' - b))
        (List.replicate ks.length B ++ tail) (((ks.map d).map M.cl) ++ tail) by
      rw [← Finset.length_toList]
      exact hc.toHonest.mass_congr (this _ fun _ => Finset.mem_toList.mp)
    intro ks
    induction ks with
    | nil =>
      intro _
      change List.Forall₂ _ tail tail
      generalize tail = t
      induction t with
      | nil => exact .nil
      | cons hd _ ih =>
        refine .cons ?_ ih
        rw [sub_self]
        constructor <;> exact fun x _ => zero_mem _
    | cons k ks ih =>
      intro sub
      rw [List.length_cons,List.replicate_succ]
      refine .cons ?_ (ih fun _ m => sub _ (List.mem_cons_of_mem _ m))
      rw [← neg_sub B,diff]
      exact mild k y (Grid.close_mono _ a.nonneg _ (sub k (List.mem_cons_self ..)))
  · have eff (k) : VDivR.Eff (d k) :=
      ((costRes k).sub bidRes).eff fi h.money_pos.le fun _ => sub_nonneg.mpr (Grid.bid_le ..)
    refine hc.vertical (fun d hd => ?_) r (fun x e => ?_) tail
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hd
      exact eff k
    · by_cases hx : x ∈ M.param.sec.zeroSet
      · obtain ⟨y',rfl⟩ := fi.total x hx
        obtain ⟨k,w⟩ := (F.grid (D.look i y')).best j
        have wk : k ∈ close :=
          Grid.active.mpr (specificity h fi bidRes (costRes k)
            (fun _ => Grid.bid_le ..) y y' e w)
        refine ⟨d k,List.mem_map.mpr ⟨k,Finset.mem_toList.mpr wk,rfl⟩, fun hh => ?_⟩
        exact (lt_irrefl _) ((sub_pos.mp
          ((((costRes k).sub bidRes).support_iff h fi (eff k) y').mp hh)).trans_le w.le)
      · obtain ⟨k,hk⟩ := ne
        exact ⟨d k,List.mem_map.mpr ⟨k,Finset.mem_toList.mpr hk,rfl⟩,
          fun m => hx ((eff k).subset fi.good.toRegular m)⟩
omit [Fintype J] in
lemma Good.subgold (a : F.Good D L τ) (h : D.Good) (s : Finset J) :
    D.Gold (∑ j ∈ s, L j) (∑ j ∈ s, F.bid j) :=
  Till.gold_sum fun j _ => a.bid h j

lemma Good.counts (a : F.Good D L τ) (h : D.Good) :
    ∀ᶠ i in D.filter, ∀ c : (D.farm i).Crop, c.Detailed → F.Counts D L i c := by
  filter_upwards [(a.subgold h Finset.univ).global h, eventually_all.mpr (cap h a)]
    with i weak cap0 c hc
  let W := hc.toHonest.sheet 1
  let b (j) : (D.farm i).Cell := (L j i, D.fee i (F.bid j))
  have wt (s : Finset J) (r) :
      c.load ((∑ j ∈ s, L j) i - D.fc i (∑ j ∈ s, F.bid j)) r =
        W.charge (∑ j ∈ s, b j) r := by
    rw [hc.toHonest.sheet_charge,map_sum,map_sum,Finset.sum_apply,← Finset.sum_sub_distrib]
    rfl
  let t (r) := (F.grid (D.look i (c.row r))).close 0
  have cap' (r j) : W.Cap r (b j) ((t r j).card - 1) := cap0 j c hc r
  refine ⟨weak, ?_, ?_⟩
  · intro r
    rw [weight,wt]
    contrapose!
    intro lt
    exact (Worksheet.cap_sum fun j _ => cap' r j).charge_zero lt
  · intro r s hs
    rw [weight,wt,wt]
    refine Worksheet.charge_subsum (Finset.subset_univ _) fun j _ hj => ?_
    refine (cap' r j).mono ?_
    have not : ¬ 1 < (t r j).card := fun lt => hj (hs ((mem_tied j).mpr lt))
    omega

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Forge

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop.Detailed
open AG
variable {R : Roster} {S : Shape R} {O : Layer S}
variable {M : Farm O} {c : M.Crop} (hc : c.Detailed) {r : c.ι}
variable {a b : EPicR M.special.gd} {t : ℝ}
include hc

private lemma leadingLower (ha : Mild (c.row r) a) (ht : 0 ≤ t)
    {xs : List (EPicR M.special.gd)}
    (hm : ∀ b ∈ xs, Mild (c.row r) b)
    (dom : ∀ b ∈ xs, ∀ x, Space.ptMap M.spIncl x = (c.row r).center →
      b - t • a ∈ M.special.gd.weakAt x)
    (tail) (mild : ∀ b ∈ tail, Mild (c.row r) b) :
    t^xs.length * c.mass (List.replicate xs.length a ++ tail) r ≤
      c.mass (xs ++ tail) r := by
  induction xs generalizing tail with
  | nil => simp
  | cons b xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hm dom
    rw [List.length_cons,pow_succ',mul_assoc,List.replicate_succ,List.cons_append]
    rw [← hc.cup_perm List.perm_middle]
    refine (mul_le_mul_of_nonneg_left (ih hm.2 dom.2 _ (by simpa using And.intro ha mild)) ht).trans ?_
    rw [hc.cup_perm List.perm_middle,← hc.cup_smul]
    have local0 := hc.local_first (ls := xs ++ tail) dom.1
      (fun u m => (List.mem_append.mp m).elim (hm.2 u) (mild u))
    rw [sub_eq_add_neg,hc.cup_add,hc.toHonest.neg,← sub_eq_add_neg] at local0
    exact sub_nonneg.mp local0

lemma massLower (ha : Mild (c.row r) a) (ht : 0 ≤ t)
    {xs : List (EPicR M.special.gd)}
    (hm : ∀ b ∈ xs, Mild (c.row r) b)
    (dom : ∀ b ∈ xs, ∀ x, Space.ptMap M.spIncl x = (c.row r).center →
      b - t • a ∈ M.special.gd.weakAt x)
    (len : xs.length = c.dim) :
    t^c.dim * c.load a r ≤ c.mass xs r := by
  simpa only [len,List.append_nil,load] using leadingLower hc ha ht hm dom [] (by simp)

lemma loadLower (ha : Mild (c.row r) a) (ht : 0 ≤ t) (hb : Mild (c.row r) b)
    (dom : ∀ x, Space.ptMap M.spIncl x = (c.row r).center →
      b - t • a ∈ M.special.gd.weakAt x) :
    t^c.dim * c.load a r ≤ c.load b r :=
  hc.massLower ha ht (fun _ e => (List.mem_replicate.mp e).2.symm ▸ hb)
    (fun _ e => (List.mem_replicate.mp e).2.symm ▸ dom) List.length_replicate

lemma loadLE (ha : Mild (c.row r) a) (hb : Mild (c.row r) b)
    (dom : ∀ x, Space.ptMap M.spIncl x = (c.row r).center →
      b - a ∈ M.special.gd.weakAt x) :
    c.load a r ≤ c.load b r := by
  simpa only [one_pow, one_mul] using hc.loadLower ha zero_le_one hb (by rwa [one_smul])

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop.Detailed
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Forge.Coupon
open Insertion AG Farm Filter
variable {Z J C : Type*} [Fintype J] [Fintype C] [Nonempty C]
variable {R : Roster} {S : Shape R}
variable {F : Forge Z J C} {D : Till S Z} {L : J → D.Horizon} {τ : ℝ}
variable {q : F.Coupon} {M : D.Horizon}

/-- The charge can be reached with a matching apex. -/
lemma Budget.claim (g : q.Budget D L M) (a : F.Good D L τ) (h : D.Good) :
    ∀ᶠ i in D.filter, ∀ c : (D.farm i).Crop, c.Detailed →
      ∀ r, q.Eligible (D.look i (c.row r)) →
      c.load (F.weight D L i) r ≤ c.load (M i - D.fc i q.apex) r := by
  have rawG := q.raw_gold a h g.ped
  filter_upwards [a.counts h,h.fine,(a.subgold h q.keep).global h,g.ped.global h,
      g.apex.global h,g.apex.paid.ev,rawG.paid.ev]
    with i cnt fi kept ped apex ap rp c hc r elig
  rw [(cnt c hc).trim _ q.keep (g.no_ties elig.1)]
  apply hc.loadLE (mild_of_weak kept _) (mild_of_weak apex _)
  intro x e
  let y := D.fc i q.raw - D.fc i q.apex
  have hx : y ∈ (D.farm i).special.gd.weakAt x :=
    Till.conform h fi ap rp g.cap _ x e elig.2.1
  have e' : M i - D.fc i q.apex - ((∑ j ∈ q.keep, L j) i - D.fc i (∑ j ∈ q.keep, F.bid j)) =
      ((M - ∑ j ∈ q.keep, L j) i - D.fc i q.pedestal) + y := by
    unfold y
    rw [raw,map_add,Pi.sub_apply]
    abel
  rw [e']
  exact add_mem (GD.mem_weak_iff.mp ped _) hx

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Forge.Coupon
