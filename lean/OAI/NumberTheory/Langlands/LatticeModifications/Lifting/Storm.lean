module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Rotor
public import OAI.NumberTheory.Langlands.BiproData.On.Basket
public import OAI.NumberTheory.Langlands.BiproData.On.BiproActor
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import Mathlib.Tactic.Linarith

/-!
# From energetic slope heat to scenes

We aggregate the geometric data across finitely many levels.
Inside a slab, to get exact transitions also in the backward
direction we use that no rank has been discarded on the forward
step; its kernel, a bundle of zero rank, vanishes.
The lag between successive pins is chosen to administer the
power-cost effacement estimate at the slab midpoint.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open ArithmeticIntersections Arith

variable {I : Type} [Fintype I]
variable {R : Arith} [Compatible R] {s : Stride R} {t : R.SlopeTilt}
    {T U : R.C}

open BiproData

section Pack

variable {T : I → R.C} (P : BiproData.On T U) (x : ∀ i, Sb (t.cut (T i)))

def pack : Sb (t.cut U) := (P.conduct t.cut).collect x

theorem pack_in (i) : (t.cut.map (P.incl i)).Sends (x i) (pack P x) :=
  Mor.sends_iff_pull.mpr (((P.conduct t.cut).pull_collect x i).ge)

theorem pack_out (i) : (t.cut.map (P.proj i)).Sends (pack P x) (x i) :=
  Mor.sends_iff_push.mpr (((P.conduct t.cut).push_collect x i).le)

theorem pack_le {u} : pack P x ≤ u ↔ ∀ i, (t.cut.map (P.incl i)).Sends (x i) u := by
  simp only [pack, On.collect_le,On.conduct_incl,Mor.sends_iff_pull]

theorem le_pack {u} : u ≤ pack P x ↔ ∀ i, (t.cut.map (P.proj i)).Sends u (x i) := by
  simp only [pack, On.le_collect,On.conduct_proj,Mor.sends_iff_push]

theorem pack_mono : Monotone (pack (t := t) P) := (P.conduct t.cut).collect_mono

theorem size_pack :
    t.length.sb (pack P x) = ∑ i, t.length.sb (x i) :=
  On.sb_collect ..

theorem rank_pack : R.rk (t.window (pack P x)) = ∑ i, R.rk (t.window (x i)) := by
  suffices h : Nonempty (On (fun i => t.window (x i)) (t.window (pack P x))) from
    (h.some.conduct R.η).length_eq (len R.G)
  refine ⟨On.ofSplitSum (fun i => t.track (pack_in P x i))
    (fun i => t.track (pack_out P x i)) ?_ ?_ ?_⟩
  · intro i
    refine t.ext_out (t.high _) ?_
    rw [Mor.seq_assoc,t.track_out,← Mor.seq_assoc,t.track_out,
      Mor.seq_assoc,P.diag,Mor.seq_aid,Mor.aid_seq]
  · intro i j h
    refine t.ext_out (t.high _) ?_
    rw [Mor.seq_assoc,t.track_out,← Mor.seq_assoc,t.track_out,
      Mor.seq_assoc,P.off h,Mor.seq_zero,Mor.zero_seq]
  · refine t.ext_out (t.high _) ?_
    rw [Mor.sum_seq, Mor.aid_seq]
    symm
    calc
      _ = t.out _ ≫ₐ aid _ := (Mor.seq_aid _).symm
      _ = _ := by
        rw [← P.total, Mor.seq_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        symm
        rw [Mor.seq_assoc,t.track_out,← Mor.seq_assoc,t.track_out,Mor.seq_assoc]

theorem pack_sends {f : Mor U U} {a : ∀ i, Mor (T i) (T i)}
    (e : ∀ i, P.incl i ≫ₐ f = a i ≫ₐ P.incl i)
    (y) (h : ∀ i, (t.cut.map (a i)).Sends (x i) (y i)) :
    (t.cut.map f).Sends (pack P x) (pack P y) := by
  rw [Mor.sends_iff_pull,pack_le]
  intro i
  rw [Mor.sends_iff_pull, ← Mor.seq_pull, ← Mor.sends_iff_pull,
    ← t.cut.map_seq,e,t.cut.map_seq]
  exact (h i).seq (pack_in _ _ _)

namespace Rotor
variable (q : Rotor t s U) (r : ∀ i, Rotor t s (T i))

theorem up_pack :
    q.heat.up (pack P x) = pack P (fun i => (r i).heat.up (x i)) :=
  le_antisymm
    ((le_pack ..).mpr fun i => (q.stable (r i) _).up (pack_out P x i))
    ((pack_le ..).mpr fun i => ((r i).stable q _).up (pack_in P x i))

theorem down_pack :
    q.heat.down (pack P x) = pack P (fun i => (r i).heat.down (x i)) :=
  le_antisymm
    ((le_pack ..).mpr fun i => (q.stable (r i) _).down (pack_out P x i))
    ((pack_le ..).mpr fun i => ((r i).stable q _).down (pack_in P x i))

variable {T : R.C}

theorem copies (P : On (fun _ : I => T) U) (r : Rotor t s T) :
    Rotor t s U where
  pos := r.pos
  eqv := r.eqv
  iso := by
    let Q := P.conduct s.B
    let f := Q.map P (fun _ => r.iso.iso.inv)
    have a (i) : Q.incl i ≫ₐ f = r.iso.iso.inv ≫ₐ P.incl i := Q.incl_map ..
    have b (i) : P.incl i ≫ₐ s.j U = r.iso.iso.hom ≫ₐ Q.incl i := (s.nat _).symm
    let e : IsoA U (s.B U) := ⟨s.j U,f,
      P.ext_out (fun i => by rw [← Mor.seq_assoc,b,Mor.seq_assoc,a,IsoA.hom_inv_seq,Mor.seq_aid]),
      Q.ext_out (fun i => by rw [← Mor.seq_assoc,a,Mor.seq_assoc,b,IsoA.inv_hom_seq,Mor.seq_aid])⟩
    exact e.hom_isIso

end Rotor
end Pack

variable {ι : Type}

/-- A tuple on a left amplification. -/
def Amplifies (x : ι → Mor T T) (y : ι → Mor U U) : Prop :=
  ∃ (a : R.C) (e : IsoA U (a ⊗ₒ T)),
    ∀ j, y j ≫ₐ e.hom = e.hom ≫ₐ (aid a ⊗ₐ x j)

namespace Amplifies

variable {V : R.C} {x : ι → Mor T T} {y : ι → Mor U U} {z : ι → Mor V V}

omit [Compatible R]
theorem trans (h : Amplifies x y) (k : Amplifies y z) : Amplifies x z := by
  obtain ⟨a,e,i⟩ := h
  obtain ⟨b,d,j⟩ := k
  refine ⟨_,(d.trans ((tLeft b).iso e)).trans (tAssoc b a T).symm,?_⟩
  intro s
  rw [IsoA.trans_hom,IsoA.trans_hom,AF.iso_hom,Mor.seq_assoc,
    ← Mor.seq_assoc, j,Mor.seq_assoc]
  erw [← Mor.seq_assoc (aid b ⊗ₐ _), ← tMap_seq,i,tMap_seq]
  simp only [IsoA.symm_hom,Mor.seq_assoc,tAssoc_inv_nat,tMap_aid]
  rfl

theorem refl (x : ι → Mor T T) : Amplifies x x :=
  ⟨_, (tLUnit T).symm, fun _ => tLUnit_inv_nat _⟩

theorem left (x : ι → Mor T T) (a : R.C) :
    Amplifies x (fun j => aid a ⊗ₐ x j) :=
  ⟨_, .refl _, fun _ => (Mor.seq_aid _).trans (Mor.aid_seq _).symm⟩

theorem right (x : ι → Mor T T) (a : R.C) :
    Amplifies x (fun j => x j ⊗ₐ aid a) :=
  ⟨_, tBraid T a, fun _ => tBraid_nat ..⟩

/-- Put copies of an amplification on a literal amplification. -/
theorem spread (h : Amplifies x y) (I : Type) [Finite I] :
    ∃ (b : R.C) (P : On (fun _ : I => U) (b ⊗ₒ T)),
      ∀ j i, P.incl i ≫ₐ (aid b ⊗ₐ x j) = y j ≫ₐ P.incl i := by
  obtain ⟨a,e,m⟩ := h
  let Q := On.canon (fun _ : I => a)
  refine ⟨_,(Q.conduct (tRight T)).identify (fun _ => e), ?_⟩
  intro j i
  change (e.hom ≫ₐ (Q.incl i ⊗ₐ aid T)) ≫ₐ _ = y j ≫ₐ e.hom ≫ₐ (Q.incl i ⊗ₐ aid T)
  rw [← Mor.seq_assoc (y j),m,Mor.seq_assoc,Mor.seq_assoc,← tMap_seq, ← tMap_seq]
  simp

theorem of_copies (P : On (fun _ : I => T) U)
    (h : ∀ j i, P.incl i ≫ₐ y j = x j ≫ₐ P.incl i) : Amplifies x y := by
  obtain ⟨b,Q,m⟩ := (refl x).spread I
  let e := P.iso.trans Q.iso.symm
  have d i : P.incl i ≫ₐ e.hom = Q.incl i := by
    rw [IsoA.trans_hom, ← Mor.seq_assoc,P.incl_iso_hom,IsoA.symm_hom,Q.incl_iso_inv]
  refine ⟨_,e,fun j => P.ext_out (fun i => ?_)⟩
  rw [← Mor.seq_assoc,h,Mor.seq_assoc,d, ← Mor.seq_assoc (P.incl i),d,m]

end Amplifies
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open Walk ArithmeticIntersections Arith Function

variable {R : Arith} [Compatible R] {s : Stride R} {t : R.SlopeTilt}
    {T U : R.C}

/-- Endomorphism cost bound. -/
def Charge {C : Ac} [Abel C] {X : C} (F : State (Sb X)) (a : Mor X X) (c : ℤ) : Prop :=
  ∀ i, a.Sends (F i) (F (i+c))

/-- Large-energy flag with power gates, for a single experiment. -/
structure Storm (m p : ℕ) (r : Rotor t s T) (e : IsoA T T)
    (F : State (Sb (t.cut T))) (c : ℤ) : Prop where
  linked : r.heat.Linked (shift t e)
  cost : 0 ≤ c
  slow : (c : ℝ) ≤ (p+1 : ℝ)^2
  positive : 0 < weight t T ⊤
  large : (2:ℝ)^p ≤ s.k
  initial : F.tr s.step ≤ c * weight t T ⊤
  power : ∀ j ≤ spanN m p + p, ∀ i, (shift t e)^[2^j] (F i) ≤ F (i+c)
  energy : (2:ℝ)^p ≤ Walk.energy (2 ^ spanN m p)
    (activity r.heat (weight t T) s.step F)

theorem Stride.Rise.reverse {u v : Sb (t.cut T)} (h : s.Rise u v)
    (l : R.rk (t.window u) = R.rk (t.window v)) :
    s.Fall v u := by
  obtain ⟨a,e,m,g,k⟩ := h
  have eq := R.rk_exact ⟨a.ker.incl_monic,a.exact_ker,m⟩
  rw [s.rk,l] at eq
  have := k.isBundle
  have z : IsZeroA a.ker.obj := R.rk_eq_zero_bundle.mp (by linarith only [eq])
  have q : IsZeroA a.range.quot := by
    apply a.range.proj_epic.cancel.mp
    rw [a.exact_range.epic_iff.mp m,Mor.zero_seq,Mor.zero_seq]
  refine ⟨a,e,a.exact_ker.monic_iff.mpr (z.eq_from _),
    g.iso (z.iso q), k.iso (z.iso q)⟩

theorem weight_bot (t : R.SlopeTilt) (T) : weight t T ⊥ = 0 := t.length.sb_bot _

set_option backward.isDefEq.respectTransparency.types false in
private theorem partial_sum {f : ℤ → ℝ} (h : HasFiniteSupport f)
    (l : ∀ i, 0 ≤ f i) (J : Finset ℤ) :
    ∑ i ∈ J, f i ≤ ∑ᶠ i, f i := by
  rw [finsum_eq_sum_of_support_subset _ (s := J ∪ h.toFinset)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ => l _)
  · simp [Set.subset_union_right]

open BiproData

namespace Rotor
variable (r : Rotor t s T) (G : State (Sb (t.cut T))) {J : Finset ℤ}
    (P : BiproData.On (fun _ : J => T) U)

/-- Stack finitely many levels. -/
def stack := pack P (fun i => G i)

theorem stack_mono : Monotone (fun G : State (Sb (t.cut T)) => stack G P) :=
  fun _ _ h => pack_mono P (fun _ => h _)

theorem stack_deficit {c : ℤ} (h : 0 ≤ c) :
    t.length.sb (stack G P) - t.length.sb (stack (G.shift (-c)) P) ≤
      c * weight t T ⊤ := by
  let H := G.shift (-c)
  let f i := weight t T (G i) - weight t T (H i)
  rw [stack,stack,size_pack,size_pack,← Finset.sum_sub_distrib]
  apply (show (∑ i ∈ J.attach, f i) ≤ _ from ?_)
  rw [Finset.sum_attach]
  have k : H ≤ G := (G.shift_mono (neg_nonpos.mpr h)).trans_eq G.shift_zero
  apply (partial_sum (G.finite_sub H _) (fun i =>
    sub_nonneg.mpr ((weight t T).monotone (k i))) J).trans
  rw [← State.tr_sub,State.tr_shift,weight_bot,Int.cast_neg]
  exact le_of_eq (by ring)

theorem stack_step :
    s.step (stack G P) = ∑ i ∈ J, s.step (G i) := by
  rw [Stride.step,stack,rank_pack,Finset.mul_sum]
  exact J.sum_attach (fun i => s.step (G i))

include r in
theorem stack_le : s.step (stack G P) ≤ G.tr s.step := by
  rw [stack_step,r.active.tr]
  exact partial_sum (G.finite _ r.active.bot r.active.top) (fun _ => r.active.nonneg _) _

end Rotor

namespace Rotor
variable (r : Rotor t s T) (G : State (Sb (t.cut T))) {J : Finset ℤ}
    (P : BiproData.On (fun _ : J => T) U)

def flag (z : Site) := r.heat.states.slab z.w z.i G

theorem flag_charge {a : Mor T T} {c}
    (h : Charge G (t.cut.map a) c) (z) :
    Charge (r.flag G z) (t.cut.map a) c := by
  intro i
  rw [flag,Heat.states_slab_apply,Heat.states_slab_apply]
  exact (r.stable r a).slab _ _ (h i)

theorem flag_shift (c) (z) : r.flag (G.shift c) z = (r.flag G z).shift c :=
  Heat.slab_shift ..

theorem flag_plus (z) : r.flag G z.plus = r.heat.states.up (r.flag G z) := by
  rcases z with ⟨w,i,h⟩
  rw [Site.plus,flag,flag]
  rcases h.lt_or_eq with h | h
  · rw [dite_eq_left h]
    exact Heat.slab_succ ..
  · subst i
    rw [dite_eq_right (lt_irrefl _)]
    exact (Heat.slab_a ..).trans (Heat.up_slab ..).symm

def pile (z) := stack (r.flag G z) P

theorem pile_step (h : support (fun i => s.step (G i)) ⊆ J) (z) :
    s.step (r.pile G P z) = (r.heat.states.run z.w G).tr s.step := by
  rw [pile,stack_step,← r.active.states.slab_v _ z.le, r.active.tr]
  refine (finsum_eq_sum_of_support_subset _ ?_).symm
  intro i hi
  apply h
  rw [mem_support] at *
  rw [flag,Heat.states_slab_apply,r.active.slab_v _ z.le] at hi
  exact ((lt_of_le_of_ne (r.active.nonneg _) (Ne.symm hi)).trans_le (r.active.run_le ..)).ne'

theorem pile_rise (z) : s.Rise (r.pile G P z) (r.pile G P z.plus) := by
  let q := r.copies P
  have e : r.pile G P z.plus = q.heat.up (r.pile G P z) := by
    rw [pile,r.flag_plus]
    exact (up_pack _ _ q (fun _ => r)).symm
  rw [e]
  exact q.rise _

theorem pile_fall (hk : 0 < s.k)
    (h : support (fun i => s.step (G i)) ⊆ J) (z) :
    s.Fall (r.pile G P z) (r.pile G P z.minus) := by
  rcases z with ⟨w,_|i,l⟩
  · rw [Site.minus,ite_eq_left rfl]
    let q := r.copies P
    have e : r.flag G (.atNode w.left) = r.heat.states.down (r.flag G ⟨w,0,l⟩) :=
      (Heat.slab_a ..).trans (Heat.down_base ..).symm
    have d : r.pile G P (.atNode w.left) = q.heat.down (r.pile G P ⟨w,0,l⟩) := by
      rw [pile,e]
      exact (down_pack _ _ q (fun _ => r)).symm
    rw [d]
    exact q.fall _
  · let z : Site := ⟨w,i,Nat.le_of_lt l⟩
    have e : z.plus = ⟨w,i+1,l⟩ := dite_eq_left (show i < w.depth from l)
    rw [Site.minus,ite_eq_right (Nat.succ_ne_zero _)]
    have k := r.pile_rise G P z
    rw [e] at k
    exact k.reverse (mul_left_cancel₀ hk.ne'
      ((r.pile_step G P h z).trans (r.pile_step G P h ⟨w,i+1,l⟩).symm))

end Rotor

namespace Storm
open Rotor
variable {m p : ℕ} {r : Rotor t s T} {e : IsoA T T}
    {F : State (Sb (t.cut T))} {c : ℤ} (h : Storm m p r e F c)

include h

def lag (_ : Storm m p r e F c) (n : ℕ) : ℤ :=
  (↑(min n p) : ℤ) * (((p : ℤ) + 1) * c)

theorem lag_zero : h.lag 0 = 0 := by simp [lag]

theorem lag_mono : Monotone h.lag := by
  intro i j l
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast min_le_min_right p l
  · exact mul_nonneg (by omega) h.cost

theorem lag_nonneg n : 0 ≤ h.lag n :=
  h.lag_zero ▸ h.lag_mono n.zero_le

theorem lag_succ {n} (l : n < p) :
    h.lag (n+1) = h.lag n + ((p : ℤ)+1) * c := by
  simp only [lag,min_eq_left l.le, min_eq_left (show n+1 ≤ p from l),
    Nat.cast_add,Nat.cast_one]
  ring

theorem lag_le n : (h.lag n : ℝ) ≤ Scene.budget p := by
  have a : 1 ≤ (p:ℝ)+1 := by simp
  have b := zero_le_one.trans a
  simp only [lag, Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_one]
  calc
    _ ≤ (p+1 : ℝ) * ((p+1 : ℝ) * (p+1 : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.slow b) (Nat.cast_nonneg _) |>.trans
        (mul_le_mul_of_nonneg_right (by norm_cast; omega) (by positivity))
    _ = (p+1 : ℝ)^4 := by ring
    _ ≤ _ := pow_le_pow_right₀ a (by decide)

theorem eight (l : 1 ≤ p) : 8 * (c : ℝ) ≤ Scene.budget p := by
  have a : 2 ≤ (p:ℝ)+1 := by exact_mod_cast (show 2 ≤ p + 1 by omega)
  calc
    _ ≤ 8 * (p+1 : ℝ)^2 := mul_le_mul_of_nonneg_left h.slow (by norm_num)
    _ ≤ _ := by
      rw [Scene.budget, show 5=3+2 from rfl,pow_add,show (8:ℝ) = 2^3 by norm_num]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) a 3) (sq_nonneg _)

theorem width : 1 ≤ s.k := (one_le_pow₀ (by norm_num)).trans h.large

def slice (n) := F.shift (-h.lag n)

def Covers (J : Finset ℤ) : Prop :=
  ∀ n, support (fun i => s.step (h.slice n i)) ⊆ J

theorem covers : ∃ J, h.Covers J := by
  have k (n) := (h.slice n).finite s.step r.active.bot r.active.top
  refine ⟨(Finset.range (p+1)).biUnion (fun n => (k n).toFinset),fun n i hi => ?_⟩
  refine Finset.mem_biUnion.mpr ⟨min n p,Finset.mem_range.mpr (by omega),
    (k _).mem_toFinset.mpr ?_⟩
  rw [show h.slice (min n p) = h.slice n by simp [slice,lag]]
  exact hi

variable {J : Finset ℤ}
    (P : BiproData.On (fun _ : J => T) U)

def scene (k : h.Covers J) : Scene t U where
  s := s
  hk := h.width
  iso := (r.copies P).iso
  q := (weight t T ⊤)⁻¹
  pos := inv_pos.mpr h.positive
  pin n := r.pile (h.slice n) P
  step n z := by
    apply stack_mono
    rw [slice,slice,r.flag_shift,r.flag_shift]
    exact State.shift_mono _ (neg_le_neg (h.lag_mono (Nat.le_succ n)))
  rise n := r.pile_rise _ _
  fall n := r.pile_fall _ _ (zero_lt_one.trans_le h.width) (k n)
  r w := (r.heat.states.run w F).tr s.step / s.k
  rank n z := by
    rw [eq_div_iff (ne_of_gt (zero_lt_one.trans_le h.width)),mul_comm]
    apply (r.pile_step _ _ (k n) z).trans
    rw [slice,Heat.run_shift,State.tr_shift,r.active.top,r.active.bot]
    ring

theorem velocity (k : h.Covers J) :
    (h.scene P k).v = activity r.heat (weight t T) s.step F := by
  funext w
  dsimp only [scene,Scene.v,activity]
  rw [mul_div_cancel₀ _ (zero_lt_one.trans_le h.width).ne',inv_mul_eq_div]

theorem pin (k : h.Covers J) (n z) :
    (h.scene P k).pin n z = stack ((r.flag F z).shift (-h.lag n)) P := by
  rw [← r.flag_shift]
  rfl

theorem pin_zero (k : h.Covers J) (z) :
    (h.scene P k).pin 0 z = stack (r.flag F z) P := by
  rw [pin,h.lag_zero, neg_zero,State.shift_zero]

theorem good (k : h.Covers J) (l : 1 ≤ p) : (h.scene P k).Good m p where
  energy := by rw [velocity]; exact h.energy
  upper w hw := by
    have a := h.linked.activity_bound r.active h.cost (F := F)
      (by rw [weight_bot,sub_zero]; exact h.initial)
      (fun j b => h.power j (b.trans (Nat.le_add_right ..))) w hw
    rw [weight_bot,sub_zero,← mul_assoc] at a
    rw [velocity,activity,mul_div_assoc',div_le_iff₀ h.positive]
    exact a.trans (mul_le_mul_of_nonneg_right (h.eight l) h.positive.le)
  large := h.large
  spend n z := by
    rw [pin_zero,pin]
    apply le_trans _ (h.lag_le n)
    change (weight t T ⊤)⁻¹ * _ ≤ _
    rw [inv_mul_eq_div,div_le_iff₀ h.positive]
    exact stack_deficit _ _ (h.lag_nonneg n)
  pinch n hn w hw hw' := by
    rw [pin,pin]
    obtain ⟨G,a,b,v⟩ := h.linked.efface r.active h.cost p h.power w hw hw'
    let d := -h.lag (n+1)
    refine ⟨stack (G.shift d) P, stack_mono _ (State.shift_le_shift a d),
      stack_mono _ ((State.shift_le_shift b d).trans_eq ?_),?_⟩
    · rw [State.shift_shift]
      have z : ((p : ℤ)+1)*c + d = -h.lag n := by
        unfold d
        rw [h.lag_succ hn]
        ring
      rw [z]
      rfl
    rw [weight_bot,sub_zero,← mul_assoc 8] at v
    change _ * ((weight t T ⊤)⁻¹ * s.step (stack (G.shift d) P)) ≤ _
    rw [inv_mul_eq_div,mul_div_assoc',div_le_iff₀ h.positive]
    have u := r.stack_le (G.shift d) P
    rw [State.tr_shift,r.active.top,r.active.bot,sub_zero,mul_zero,add_zero] at u
    exact ((mul_le_mul_of_nonneg_left u (by positivity)).trans v).trans
      (mul_le_mul_of_nonneg_right (h.eight l) h.positive.le)

theorem pays (k : h.Covers J) {x : Mor T T} {a : ℤ}
    (ha : 0 ≤ a) (g : Charge F (t.cut.map x) a) {y : Mor U U}
    (m : ∀ i, P.incl i ≫ₐ y = x ≫ₐ P.incl i) :
    (h.scene P k).Pays a y := by
  intro z
  rw [pin_zero]
  change (weight t T ⊤)⁻¹ * _ ≤ _
  rw [inv_mul_eq_div,div_le_iff₀ h.positive]
  apply le_trans _ (stack_deficit (r.flag F z) P ha)
  apply sub_le_sub_left
  refine t.length.sb_mono (le_inf (stack_mono _ ?_) (Mor.sends_iff_pull.mp ?_))
  · exact ((r.flag F z).shift_mono (neg_nonpos.mpr ha)).trans_eq (State.shift_zero _)
  · refine pack_sends P _ (a := fun _ => x) m _ (fun i => ?_)
    have b := r.flag_charge F g z (i-a)
    rw [sub_add_cancel] at b
    exact b

end Storm

variable {ι : Type}

/-- Availability of storm input on some amplification. -/
def Trial (t : R.SlopeTilt) (x : ι → Mor T T) (a : ℤ) (m p : ℕ) : Prop :=
  ∃ (U : R.C) (y : ι → Mor U U), Amplifies x y ∧
    ∃ (s : Stride R) (r : Rotor t s U) (e : IsoA U U), ∃ F c,
      Storm m p r e F c ∧ ∀ j, Charge F (t.cut.map (y j)) a

open Filter

theorem supply_of_trial {x : ι → Mor T T} {a : ℤ} (ha : 0 ≤ a) (m)
    (h : ∀ᶠ p in atTop, Trial t x a m p) : Supply t x := by
  refine ⟨m,a,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with p g hp
  obtain ⟨U,y,hy,s,r,e,F,c,u,v⟩ := g
  obtain ⟨J,k⟩ := u.covers
  obtain ⟨b,P,w⟩ := hy.spread J
  exact ⟨b,u.scene P k,u.good P k hp, fun j => u.pays P k ha (v j) (w j)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
