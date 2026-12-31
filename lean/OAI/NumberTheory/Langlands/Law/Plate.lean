module

public import OAI.NumberTheory.Langlands.Law.InkAPI
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Tactic.LinearCombination

/-! # Reading a plate, and its kernel and image against cylinders -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Plate

open Ink
open scoped Ac

variable {H : Ac.{0}} [Abel H] [Measured H] {V W : H}

private theorem inject (L : Sb V) (T : Sb W) (f : Mor V W)
    (inj : ∀ x ∈ L, f x = 0 → x = 0)
    (send : ∀ x ∈ L, f x ∈ T) : rk L ≤ rk T := by
  have i : L ⊓ f.ker = ⊥ := le_bot_iff.mp (fun x h => inj x h.1 h.2)
  have l : f.push L ≤ T := Mor.push_le_iff.mpr send
  rw [Sb.rk_eq, ← (len H).sb_push_add f, i, Length.sb_bot, add_zero]
  exact (len H).sb_mono l

private structure Grid (p q r s : Mor V W) (f : Mor V V) (a g h : Mor W W) : Prop where
  jointly : ∀ x, p x = 0 → q x = 0 → r x = 0 → s x = 0 → x = 0
  p_eq : ∀ x, p (f x) = a (p x)
  q_eq : ∀ x, q (f x) = r x + g (s x)
  r_eq : ∀ x, r (f x) = q x
  s_eq : ∀ x, s (f x) = h (q x)

private theorem Grid.bounds {p q r s : Mor V W} {f : Mor V V} {a g h : Mor W W}
    (G : Grid p q r s f a g h) (L : Sb V) (T : Sb W)
    (lp : L ≤ p.pull T) (lq : L ≤ q.pull T) (lr : L ≤ r.pull T) (ls : L ≤ s.pull T) :
    rk (f.ker ⊓ L) ≤ rk (a.ker ⊓ T) + rk (T ⊓ g.pull T) ∧
    rk (f.range ⊓ L) ≤ rk (a.range ⊓ T) + (rk T + rk (T ⊓ h.pull T)) := by
  simp only [Sb.rk_eq, ← Length.sb_prod]
  constructor
  · apply inject _ _ (bip.lift p s)
    · rintro x ⟨ex : f x = 0,-⟩ z
      have xp : p x = 0 := by simpa [bip.lift_apply] using congrArg bip.fst.act z
      have xs : s x = 0 := by simpa [bip.lift_apply] using congrArg bip.snd.act z
      refine G.jointly x xp ?_ ?_ xs
      · rw [← G.r_eq, ex, Mor.map_zero]
      · simpa [ex, xs] using (G.q_eq x).symm
    · rintro x ⟨ex : f x = 0,hx⟩
      rw [bip.lift_apply, Sb.mem_prod, bip.fst_pair, bip.snd_pair]
      refine ⟨⟨?_,lp hx⟩,ls hx,?_⟩
      · show a (p x) = 0
        rw [← G.p_eq, ex, Mor.map_zero]
      · show g (s x) ∈ T
        rw [eq_neg_of_add_eq_zero_right (show r x + g (s x) = 0 by
          rw [← G.q_eq, ex, Mor.map_zero])]
        exact T.neg_mem (lr hx)
  · apply inject _ _ (bip.lift p (bip.lift q r))
    · rintro _ ⟨⟨x,rfl⟩,-⟩ z
      have xp := congrArg bip.fst.act z
      have xq := congrArg bip.fst.act (congrArg bip.snd.act z)
      have xr := congrArg bip.snd.act (congrArg bip.snd.act z)
      simp [bip.lift_apply] at xp xq xr
      apply G.jointly _ xp xq xr
      rw [G.s_eq, ← G.r_eq, xr, Mor.map_zero]
    · rintro _ ⟨⟨x,rfl⟩,hx⟩
      rw [bip.lift_apply, Sb.mem_prod, bip.fst_pair, bip.snd_pair,
          bip.lift_apply, Sb.mem_prod, bip.fst_pair, bip.snd_pair]
      refine ⟨⟨⟨p x,(G.p_eq x).symm⟩,lp hx⟩,lq hx,lr hx,?_⟩
      show h (r (f x)) ∈ T
      rw [G.r_eq, ← G.s_eq]
      exact ls hx

variable {A K : Ac.{0}} [Tensor A] [Tensor K]
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable (S : ActionA H K) (j : TFun A K) {Y : A}
  (a : Option ι → Mor (j Y) (j Y)) (t : κ) {X : H} (z : Dots ι κ → Mor X X)

abbrev panel := eval S.toBiAF z (plate j a t)

omit [Abel H] [Measured H] in
private theorem mz {U Z : K} (f : Mor X X) : S.map f (0 : Mor U Z) = 0 :=
  by simpa using S.map_add f (0 : Mor U Z) 0

omit [Abel H] [Measured H] in
private theorem proj (k : Mor (quad Y) Y) :
    panel S j a t z ≫ₐ S.map (aid X) (j.map k) =
    (S.map (aid X) (j.map bip.fst) ≫ₐ eval S.toBiAF (fun i => z (.inl i)) a ≫ₐ
       S.map (aid X) (j.map (bip.inl ≫ₐ k))) +
    (S.map (aid X) (j.map (dummy (ι := ι) Y t none ≫ₐ k)) +
     (S.map (z (.inr (t,true))) (j.map (dummy (ι := ι) Y t (some (.inr (t,true))) ≫ₐ k)) +
      S.map (z (.inr (t,false))) (j.map (dummy (ι := ι) Y t (some (.inr (t,false))) ≫ₐ k)))) := by
  unfold panel eval
  simp only [Mor.sum_seq, Mor.seq_sum, ← S.map_seq, plate, Mor.add_seq, S.map_add,
    Finset.sum_add_distrib]
  congr 1
  · simp [Fintype.sum_option, Dots, Fintype.sum_sum_type, padded, adjoin, mz]
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Finset.sum_eq_single t]

  · simp [dummy, adjoin, mz, ← j.map_seq, -AF.map_seq]
  · intro b _ n
    simp [dummy, mz, Ne.symm n]
  · simp

omit [Measured H] [Tensor A] in
private theorem joint (F : AF A H) {U V : A} (x : El (F (bip U V)))
    (p : F.map bip.fst x = 0) (q : F.map bip.snd x = 0) : x = 0 := by
  rw [← Mor.aid_apply x, ← F.map_aid, ← bip.total]
  rw [F.map_add, F.map_seq, F.map_seq]; simp [p,q]

abbrev inner := eval S.toBiAF (fun i => z (.inl i)) a

omit [Measured H] in
private theorem grid :
    Grid
      (S.map (aid X) (j.map bip.fst))
      (S.map (aid X) (j.map (bip.snd ≫ₐ bip.fst)))
      (S.map (aid X) (j.map (bip.snd ≫ₐ bip.snd ≫ₐ bip.fst)))
      (S.map (aid X) (j.map (bip.snd ≫ₐ bip.snd ≫ₐ bip.snd)))
      (panel S j a t z) (inner S j a z)
      (S.map (z (.inr (t,false))) (aid _)) (S.map (z (.inr (t,true))) (aid _)) := by
  constructor
  · let F := j.toAF.seq (S.left X)
    intro x p q r s
    apply joint F x p
    apply joint F
    · rw [← Mor.seq_apply, ← F.map_seq]; exact q
    apply joint F <;> rw [← Mor.seq_apply, ← F.map_seq, ← Mor.seq_apply, ← F.map_seq]
    · exact r
    · exact s
  all_goals
    intro x
    rw [← Mor.seq_apply, proj]
    simp [dummy, mz, Mor.add_seq, inner, ← Mor.seq_apply, ← S.map_seq]

abbrev cyl (Y : K) (L : Sb X) := (S.right Y).sub L

omit [Measured H] in
private theorem cyl_map (L : Sb X) {Y Z : K} (f : Mor Y Z) :
    cyl S Y L ≤ (S.map (aid X) f).pull (cyl S Z L) := by
  rintro _ ⟨x,rfl⟩
  refine ⟨S.map (aid _) f x,?_⟩
  change S.map L.incl (aid _) (S.map _ _ _) = S.map (aid X) f (S.map L.incl (aid _) x)
  simp [← Mor.seq_apply, ← S.map_seq]

variable [Abel K] [Measured K] (hm : S.IsMeasured)
include hm

theorem bounds (L : Sb X) :
    rk ((panel S j a t z).ker ⊓ cyl S (j (quad Y)) L) ≤
      rk ((inner S j a z).ker ⊓ cyl S (j Y) L) +
        len K (j Y) * rk (L ⊓ (z (.inr (t,false))).pull L) ∧
    rk ((panel S j a t z).range ⊓ cyl S (j (quad Y)) L) ≤
      rk ((inner S j a z).range ⊓ cyl S (j Y) L) +
        (len K (j Y) * rk L + len K (j Y) * rk (L ⊓ (z (.inr (t,true))).pull L)) := by
  simp only [Sb.rk_eq, ← (hm.right_scales (j Y)).sb_mul, (hm.right_exact (j Y)).sub_inf,
    (hm.right_exact (j Y)).sub_pull]
  exact (grid S j a t z).bounds _ _
    (cyl_map ..) (cyl_map ..) (cyl_map ..) (cyl_map ..)

variable [Abel A] [Measured A] (hj : j.toAF.Scales 1)
include hj

private theorem rank :
    (len H).rk (panel S j a t z) =
      (len H).rk (inner S j a z) + 2 * (len H X * len A Y) := by
  obtain ⟨l,r⟩ := bounds S j a t z hm ⊤
  simp [cyl, Sb.rk_eq, hj.len_eq] at l r
  rw [← Length.rk, ← Length.rk] at r
  have i := (len H).ker_add_rk (panel S j a t z)
  have k := (len H).ker_add_rk (inner S j a z)
  simp only [hm.len_mul, hj.len_eq, quad, Length.bip] at i k
  apply le_antisymm
  · linear_combination r
  · linear_combination l + k - i

def reassoc (X : H) (V C : A) : IsoA (S (S X (j V)) (j C)) (S X (j (V ⊗ₒ C))) :=
  (S.assoc ..).trans ((S.left X).iso (j.mul _ _))

omit [Abel A] [Abel H] [Abel K] [Measured A] [Measured H] [Measured K] hm hj in
theorem amp (s : Stamp Y) :
    (S.right (j s.C)).map (panel S j a t z) ≫ₐ (reassoc S j X ..).hom =
    (reassoc S j X ..).hom ≫ₐ (s.ink j a t).B S.toBiAF z := by
  unfold panel B eval
  rw [AF.map_sum, Mor.sum_seq, Mor.seq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change S.map (S.map _ _) (aid _) ≫ₐ (S.assoc ..).hom ≫ₐ S.map (aid X) _ =
    ((S.assoc ..).hom ≫ₐ S.map (aid X) _) ≫ₐ S.map _ ((j.mul _ _).inv ≫ₐ _)
  rw [← Mor.seq_assoc, S.assoc_nat]
  simp only [Mor.seq_assoc, ← S.map_seq, Mor.seq_aid, Mor.aid_seq, IsoA.hom_inv_seq]

theorem read {s : Stamp Y} {r : ℝ} (hs : s.Setting r) :
    (len H).rk ((s.ink j a t).B S.toBiAF z) -
        (len H).rk ((s.ink j a t).E S.toBiAF X) =
      (len H).rk (inner S j a z) - len H X * r := by
  change _ - (len H).rk ((S.left X).map (j.map s.e)) = _
  rw [← (len H).rk_epic_seq (reassoc S j X (quad Y) s.C).hom_epic, ← amp,
      Length.rk_seq_monic _ _ (IsoA.hom_monic _), (hm.right_scales _).rk_mul,
      hj.len_eq, hs.length, one_mul, rank S j a t z hm hj, (hm.left_scales _).rk_mul,
      hj.rk_eq, hs.rank]
  linear_combination

end OAI.NumberTheory.Langlands.Law.Plate

