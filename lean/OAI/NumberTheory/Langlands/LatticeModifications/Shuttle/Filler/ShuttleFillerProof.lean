module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler.Wisp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsDraft
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pier
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Split
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Loan
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ink
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StillJoin
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.FusingFuse
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-!
# Inserting packets held at tiny width

Factor via the auxiliary parameters of the target batch at empty word.
First a split map (either direction, wire-level control handles both halves)
comparing auxiliary sizes, then a block of mint insertions.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler

open PIT Supply Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
  {a b : PIT.Batch M.N} {i : I} {R : ℝ} {r : Region M}

/-! ## Wire level before and after changing auxiliaries -/

def plain (b : PIT.Batch M.N) : PIT.Batch M.N :=
  fun i => reroll (b i) (fun _ => ∅)

abbrev load (M : Machine I) (a : PIT.Batch M.N) (i : I) :=
  (M.bench i).rank (M.wire i (a i))

lemma load_mul (a b : PIT.Batch M.N) (h : ∀ k, ((b i).term k).g = 0) :
    load M (a.mul b) i = load M a i * weight M b i := by
  simp only [load,Machine.wire,rank_bipro,Machine.base,Atom.val,Bench.rank_tensor,
    weight,Finset.sum_mul_sum]
  change ∑ jk : (a i).idx × (b i).idx,
    (M.bench i).rank (((a i).term jk.1).aux ⊗ₒ ((b i).term jk.2).aux) *
    (M.bench i).rank ((M.R i).v (((a i).term jk.1).g + ((b i).term jk.2).g)) = _
  simp only [Fintype.sum_prod_type,h,add_zero,Bench.rank_tensor]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm ..

variable (hp : Aboard s p) (ctx : Context s b a)
include hp ctx

/-- Context total wire rank stays bounded: each word passes the rank
test and volume is bounded on the test box. -/
lemma bounded_load : ∃ C, ∀ᶠ i in s.U.f, load M a i ≤ C := by
  obtain ⟨vol,pos⟩ := hp.positive
  obtain ⟨R,m,u⟩ := ctx
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : Col → ℝ)) (b := fun _ => R) |>.image
    pos.continuous).bddAbove
  obtain ⟨_,_,_,checks⟩ := pos.checks R 1 1 zero_lt_one zero_lt_one
  refine ⟨R * (1+|C|), ?_⟩
  filter_upwards [u,checks] with i h ck
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.2.2 (by positivity))
  rw [load,Machine.wire,rank_bipro,weight,mul_assoc,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨X,e,t,-⟩ := h.1 j
  rw [Machine.base,Atom.val,Bench.rank_tensor,e]
  apply mul_le_mul_of_nonneg_left _ (Bench.rank_nonneg ..)
  rw [mul_comm ((s.s i).unit _), ← div_le_iff₀ ((s.s i).unit_pos _)]
  refine le_trans (sub_le_iff_le_add.mp (abs_le.mp (ck.rank t)).2) ?_
  gcongr
  exact le_trans (hC ⟨_,⟨t.widthR_nonneg,t.bound⟩,rfl⟩) (le_abs_self _)

/-- Changing auxiliaries to an asymptotically unit packet preserves level. -/
lemma level (h : Wispy s b) :
    Level s p (a.mul (origin M)) (a.mul (plain b)) := by
  have w := tendsto_bounded (bounded_load hp ctx)
    (.of_forall fun i => (M.bench i).rank_nonneg _)
  have u := tendsto_bounded hp.bound (.of_forall fun i => (hp.furnished i).unit_pos.le)
  have t := (u.mul (w.mul ((tendsto_const_nhds (x := 1)).sub h.wt)))
  rw [sub_self,mul_zero,mul_zero] at t
  refine t.congr' (.of_forall fun i => ?_)
  dsimp only [glow]
  rw [(hp.furnished i).toGood.ν_eval, (hp.furnished i).toGood.ν_eval, ← mul_sub]
  congr 1
  change _ = load M _ i - load M _ i
  rw [load_mul a (origin M) (fun _ => rfl),
    load_mul (i := i) a (plain b) (fun _ => deg_empty), mul_sub]
  have e : weight M (origin M) i = 1 := weight_unit M i
  rw [e]; rfl

omit hp ctx

/-! ## Both arrows, supported; insertion by diagonal minting -/

abbrev Wd (a : PIT.Batch M.N) (i : I) (j : (a i).idx) :=
  word ((a i).term j)

lemma wisp (h : Wispy s b) (hr : 0 < R) :
    ∀ᶠ i in s.U.f, ∀ j, deg (Wd b i j) = ((b i).term j).g ∧ Box s.F (s.K i) R (Wd b i j) :=
  (h.terms R hr).mono fun i t j => by
    obtain ⟨Y,e,k⟩ := t j
    rw [Wd,word_of e.symm]
    exact ⟨e.symm,k⟩

abbrev Arrow (a b : PIT.Batch M.N) (i : I) :=
  Mat (M.R i) (M.bench i).A (a i) (b i)

/-- Second arrow condition: insert the terms of b diagonally via minting. -/
def Tinge (b : PIT.Batch M.N) (i : I) (g : Arrow (plain b) b i) :=
  ∃ e : ∀ j, deg (Wd b i j) = ((b i).term j).g,
    ∃ v : ∀ j, EntryCoin M i (Wd b i j),
      (∀ j, Mint M i _ (v j)) ∧
      (rerollDial (b i) (fun _ => ∅)).Ink (Dial.basic e) v g

lemma firstArrow (b : PIT.Batch M.N)
    (hr : ∀ᶠ i in s.U.f, (M.bench i).S.Bank (r i)) :
    ∃ f : ∀ i, Arrow (origin M) (plain b) i,
      ∀ᶠ i in s.U.f, HalfIso M i (f i) ∧ Hands M i (r i) (f i) :=
  s.U.eventually_exists.mp (hr.mono fun _ bank =>
    Straight.compare bank (d := 0) (fun _ => rfl) (fun _ => deg_empty))

include hp in
lemma secondArrow (h : Wispy s b)
    (hr : ∀ᶠ i in s.U.f, (M.bench i).S.Bank (r i)) :
    ∃ g : ∀ i, Arrow (plain b) b i,
      ∀ᶠ i in s.U.f, Tinge b i (g i) ∧ Hands M i (r i) (g i) := by
  apply (s.U.eventually_exists (P := fun i g => Tinge b i g ∧ Hands M i (r i) g)).mp
  filter_upwards [hr,wisp h zero_lt_one] with i bank t
  choose v mints supp using fun j => mint_bank (hp.full i).supply bank (Wd b i j)
  have e := fun j => (t j).1
  have ink := (rerollDial (b i) (fun _ => ∅)).ink_paint (Dial.basic e) v
    (fun _ => by rw [deg_empty,zero_add])
  exact ⟨_,⟨e,v,mints,ink⟩,ink.supports supp⟩

/-! ## Damage after left whiskering -/

lemma mix_bound
    {J : Type} [Fintype J] {A B : J → Tokens} {X : J → M.N i}
    {α β : Pkt (M.N i) Grade} {f : Mat (M.R i) (M.bench i).A α β}
    {l : Dial M i α A X} {r : Dial M i β B X}
    {g : ∀ j, (M.bench i).Arr (M.V i (A j)) (M.V i (B j))}
    (d : l.Diagonal r f g)
    {p : Lamp (M.bench i)} (hp : p.Full)
    (h : ∀ j, p.damage (g j) ≤ R) :
    p.damage (M.fire i f) ≤ R * ∑ j, (M.bench i).rank (X j) := by
  have e : p.damage (M.fire i f) = ∑ j, p.damage (g j) * (M.bench i).rank (X j) := by
    -- As in Prismatic
    obtain ⟨q⟩ := hp.runs
    simp only [Lamp.damage,add_mul,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·)
      ((p.film.iso (d.arrow q).ker.obj_iso.some).symm.trans (hp.mix_ν ..))
      ((p.film.iso (d.arrow q).range.quot_iso.some).symm.trans (hp.mix_ν ..))
  rw [e,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (Bench.rank_nonneg ..)

include hp ctx in
/-- Quiet insertion uniformly at each matrix diagonal entry gives vanishing
 damage of the second arrow at context. -/
lemma damage_insert (h : Wispy s b) (g : ∀ i, Arrow (plain b) b i)
    (k : ∀ᶠ i in s.U.f, Tinge b i (g i)) :
    Tendsto (fun i => (p i).damage (M.fire i ((g i).wl (a i)))) s.U.f (𝓝 0) := by
  obtain ⟨R,m,c⟩ := ctx
  obtain ⟨S,hS⟩ := exists_gt (max R 0)
  have sg := (le_max_right ..).trans_lt hS
  have rs := (le_max_left ..).trans_lt hS
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let t := ε / (S*2)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨d,hd,quiet⟩ := hp.calm S t sg ht
  obtain ⟨_,_,q⟩ := quiet 1 zero_lt_one
  filter_upwards [c,k,q,wisp h (lt_min sg hd),h.wt.eventually (ge_mem_nhds one_lt_two)]
    with i H T Q Y w
  obtain ⟨terms,before,mass⟩ := H
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Lamp.damage_nonneg ..)]
  refine lt_of_le_of_lt (b := t * (s.s i).unit (m i) * weight M (a.mul b) i) ?_ ?_
  swap
  · rw [weight_mul,mul_assoc,← mul_assoc ((s.s i).unit _),mul_comm ((s.s i).unit _)]
    have mpos := mul_nonneg (weight_nonneg M a i) ((s.s i).unit_pos (m i)).le
    rw [← show t * (S * 2) = ε by exact div_mul_cancel₀ ε (by positivity)]
    exact mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left w mpos).trans_lt
      (mul_lt_mul_of_pos_right (mass.trans_lt rs) (by norm_num))) ht
  have left (j) : deg (Wd a i j) = ((a i).term j).g ∧
      TestWord s.F (s.K i) S (Wd a i j) (m i) ∧ Disjoint (Wd a i j) (b.use i) := by
    obtain ⟨X,e,tr,dj⟩ := terms j
    rw [Wd,word_of e.symm]
    exact ⟨e.symm,tr.mono rs.le,dj⟩
  have dj (j k) : Disjoint (Wd a i j) (Wd b i k) :=
    (left j).2.2.mono_right (b.subset_use i k)
  obtain ⟨_,v,mints,ink⟩ := T
  have prod := ink.wl (Dial.basic fun j => (left j).1)
    (S := fun jk => Wd a i jk.1) (T := fun jk => Wd a i jk.1 ∪ Wd b i jk.2)
    (fun _ _ => by rw [deg_empty,add_zero])
    (fun j k => (deg_union (dj j k)).symm)
  refine mix_bound prod.diagonal (hp.full i) ?_
  rintro ⟨j,k⟩
  exact (div_le_iff₀ ((s.s i).unit_pos _)).mp
    (Q.mild ((Y k).2.mono (min_le_left ..))
      (fun _ => ((Y k).2.bound _).trans (min_le_right ..)) (mints k)
      _ _ (left j).2.1 (dj j k)
      (before.mono (b.subset_use i k) (Finset.Subset.refl _)))

lemma hands_seq {x y z : Pkt (M.N i) Grade}
    {f : Mat (M.R i) (M.bench i).A x y} {g : Mat (M.R i) (M.bench i).A y z}
    {r : (M.bench i).S.Region} (hf : Hands M i r f) (hg : Hands M i r g) :
    Hands M i r (f.seq g) := by
  intro j l
  rw [Mat.seq_at]
  refine Finset.sum_induction (fun k => (f.at j k).seq (g.at k l))
    (fun e => (M.bench i).s.Supports r e.arr)
    (fun _ _ h k => h.add k) ((M.bench i).s.supports_zero ..) (fun k _ => ?_)
  exact (hf j k).seq (((hg k l).wr _).seq ((M.bench i).s.supports_passive ..))

/-- In fact no Balanced hypothesis is needed. -/
public theorem freely (hp : Aboard s p) (h : Wispy s b)
    (hr : ∀ᶠ i in s.U.f, (M.bench i).S.Bank (r i)) :
    ∃ u, Full s b p u ∧ Tape.Uses u s.U r := by
  obtain ⟨f,hf⟩ := firstArrow b hr
  obtain ⟨g,hg⟩ := secondArrow hp h hr
  refine ⟨fun i => (f i).seq (g i), ?_,
    (hf.and hg).mono fun _ e => hands_seq e.1.2 e.2.2⟩
  intro a ctx
  have hf₀ : Tape.Neutral s p (toll (plain b) a f) :=
    (level hp ctx h).split (fun i => (hp.full i).toGood)
      (hf.mono fun i k => k.1.wl (a i))
  have hf' : Tendsto (fun i => (p i).damage (M.fire i ((f i).wl (a i)))) s.U.f (𝓝 0) := by
    rw [← zero_add (0 : ℝ)]
    exact hf₀.1.add hf₀.2
  have lim := hf'.add (damage_insert hp ctx h g (hg.mono fun _ => And.left))
  rw [add_zero] at lim
  have est (i) :
      (p i).damage (M.fire i (((f i).seq (g i)).wl (a i))) ≤
      (p i).damage (M.fire i ((f i).wl (a i))) +
        (p i).damage (M.fire i ((g i).wl (a i))) := by
    rw [Mat.wl_seq,Machine.fire_seq]
    exact (hp.furnished i).damage_seq ..
  constructor <;> refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => Lamp.ν_nonneg ..) (fun i => le_trans ?_ (est i))
  · exact Lamp.ker_le_damage ..
  · exact Lamp.coker_le_damage ..

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler
