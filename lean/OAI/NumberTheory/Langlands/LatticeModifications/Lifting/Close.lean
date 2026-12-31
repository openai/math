module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Storm

/-!
# Word closing

Final input to storm: a bridge and gates.
We retain comparison by shift sandwiches throughout closing and ignition,
so need neither high-slope checks on the closed flag nor commutation
of gates with letters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open Combinatorics.Langlands

open scoped Ac

open Walk ArithmeticIntersections Arith

variable {ι : Type} {R : Arith} [Compatible R] {t : R.SlopeTilt}
  {s : Stride R} {T : R.C}

section words
variable {C : Ac} {X : C} (x : ι → Mor X X)

/-- Head applied last. -/
def word : {n : ℕ} → (Fin n → ι) → Mor X X
  | 0, _ => aid _
  | _+1, w => word (Fin.tail w) ≫ₐ x (w 0)

theorem word_cons {n} (j : ι) (w : Fin n → ι) :
    word x (Fin.cons j w) = word x w ≫ₐ x j := by
  rw [word,Fin.tail_cons,Fin.cons_zero]

theorem word_through {Y : C} (y : ι → Mor Y Y)
    {a : Mor X Y} (h : ∀ j, x j ≫ₐ a = a ≫ₐ y j)
    {n} (w : Fin n → ι) : word x w ≫ₐ a = a ≫ₐ word y w := by
  induction n with
  | zero => rw [word,word,Mor.seq_aid,Mor.aid_seq]
  | succ n ih =>
    rw [word,word,Mor.seq_assoc,h, ← Mor.seq_assoc,ih,Mor.seq_assoc]

theorem word_map {D : Ac} (F : AF C D) {n} (w : Fin n → ι) :
    word (fun j => F.map (x j)) w = F.map (word x w) := by
  induction n with
  | zero => exact (F.map_aid _).symm
  | succ n ih => rw [word,word,ih,F.map_seq]

variable [Abel C] [Finite ι]
/-- Close short words under letters, paying a linear penalty. -/
theorem close_word (F : State (Sb X)) {p : ℕ} (hp : 0 < p)
    {a : ℤ} (ha : 0 ≤ a)
    (h : ∀ n ≤ p, ∀ w : Fin n → ι, Charge F (word x w) (a*p)) :
    ∃ H : State (Sb X), F ≤ H ∧ H ≤ F.shift (a*p) ∧ ∀ j, Charge H (x j) a := by
  classical
  let := Fintype.ofFinite ι
  let part (i : ℤ) (n : ℕ) (w : Fin n → ι) :=
    (word x w).push (F (i-a*n))
  let u (i : ℤ) :=
    Finset.univ.sup (fun z : Σ n : Fin p, Fin n → ι => part i z.1 z.2)
  have le (i) (y) : u i ≤ y ↔ ∀ n < p, ∀ w, part i n w ≤ y := by
    simp [u, Sigma.forall, Fin.forall_iff]
  have lo i : F i ≤ u i := by
    simpa [part,word] using (le i _).mp le_rfl 0 hp Fin.elim0
  have hi i : u i ≤ F.shift (a*p) i := by
    refine (le i _).mpr (fun n hn w => (Mor.sends_iff_push.mp (h n hn.le w _)).trans ?_)
    exact F.mono (by linarith only [mul_nonneg ha (Int.natCast_nonneg n)])
  have mono : Monotone u := by
    intro i j l
    exact (le i _).mpr (fun n hn w =>
      (Mor.push_mono _ (F.mono (sub_le_sub_right l _))).trans ((le j _).mp le_rfl n hn w))
  let H : State (Sb X) := {
    toFun := u
    mono' := mono
    eventually_bot' := (F.shift (a*p)).eventually_bot.mono
      fun i e => bot_unique ((hi i).trans_eq e)
    eventually_top' := F.eventually_top.mono fun i e => top_unique (e.ge.trans (lo i))
  }
  refine ⟨H, lo, hi, fun j i => Mor.sends_iff_pull.mpr ((le i _).mpr (fun n hn w => ?_))⟩
  suffices all : ∀ i n, n ≤ p → ∀ w, part i n w ≤ u i by
    unfold part
    rw [← Mor.push_le_iff, ← Mor.seq_push, ← word_cons,
      show i-a*n = i+a-a*(↑(n+1 : ℕ) : ℤ) by push_cast; ring]
    exact all _ _ hn _
  intro k d l v
  rcases l.lt_or_eq with l | l
  · exact (le k _).mp le_rfl d l v
  · subst p
    exact (Mor.sends_iff_push.mp (h d le_rfl v (k-a*d))).trans
      (by rw [sub_add_cancel]; exact lo k)

end words

open Heat

/-- Energy signature on an ordinary flag. -/
def Surges {L : Type} [Lattice L] [BoundedOrder L]
    (m p : ℕ) (S : L ≃o L) (ρ : RankFn L) (F : State L) : Prop :=
  8 * (2:ℝ)^p ≤ energy (2 ^ spanN m p) (activity (ord S) ρ (boundary S ρ) F)

/-- Power and short-word gates. -/
structure Sparks (m p : ℕ) (r : Rotor t s T) (e : IsoA T T)
    (G : State (Sb (t.cut T))) (x : ι → Mor T T) (a : ℤ) : Prop where
  expands : r.Expands e
  high : ∀ i, SlopeGE s.k (t.window (G i))
  power : ∀ j ≤ spanN m p + p, ∀ i,
    (shift t e)^[2^j] (G i) ≤ G (i + a*p)
  words : ∀ n ≤ p, ∀ w : Fin n → ι, Charge G (t.cut.map (word x w)) (a*p)

/-- Admissible startup numbers for energy transfer. -/
def Pace (a : ℤ) (p : ℕ) : Prop :=
  0 ≤ a ∧ 0 < p ∧
  (↑(3 * (a*p)) : ℝ) ≤ (p+1:ℝ)^2 ∧
  4 + 2 * (↑(3 * (a*p)) : ℝ)^2 ≤ (2:ℝ)^p

namespace Sparks

variable {m p : ℕ} {r : Rotor t s T} {e : IsoA T T} {G : State (Sb (t.cut T))}
    {x : ι → Mor T T} {a : ℤ} (h : Sparks m p r e G x a)

include h

theorem scroll (ha : 0 ≤ a) {H} {d} (k : H ≤ G.shift d) :
    r.heat.states.up H ≤ G.shift (d + a*p) := by
  intro i
  have j := h.power 0 (Nat.zero_le _) (i+d)
  rw [pow_zero, Function.iterate_one] at j
  rw [State.shift_apply, ← add_assoc]
  apply (r.heat.up_mono (k i)).trans
  change r.up (G (i+d)) ≤ _
  rw [h.expands _ (h.high _)]
  exact sup_le (G.mono (le_add_of_nonneg_right (mul_nonneg ha (Int.natCast_nonneg _)))) j

theorem ignite [Finite ι] (hp : Pace a p)
    {L : Type} [Lattice L] [BoundedOrder L]
    {S : L ≃o L} {ρ : RankFn L} {F : State L} (surge : Surges m p S ρ F)
    {W ε} (low : W * ε ≤ 1)
    (b : Bridge S ρ F (shift t e) (weight t T) G s.k W ε)
    (big : (2:ℝ)^p ≤ s.k) :
    ∃ I c, Storm m p r e I c ∧ ∀ j, Charge I (t.cut.map (x j)) a := by
  obtain ⟨ha,p₀,pace,small⟩ := hp
  obtain ⟨H,l,u,cost⟩ := close_word (fun j => t.cut.map (x j)) G p₀ ha
    (fun n k w => by rw [word_map]; exact h.words n k w)
  let I := r.heat.states.up H
  have lo : G ≤ I := l.trans (r.heat.states.le_up _)
  have hi : I ≤ G.shift (a*p + a*p) := h.scroll ha u
  let c := 3 * (a*p)
  have hc : 0 ≤ c := by unfold c; positivity
  have add : c = a*p + a*p + a*p := by unfold c; ring
  have high : r.heat.states.up I ≤ G.shift c := add.symm ▸ h.scroll ha hi
  have low' : r.heat.states.up G ≤ I.shift c :=
    (r.heat.states.up_mono l).trans (fun i => I.mono (le_add_of_nonneg_right hc))
  have ini : I.tr s.step ≤ c * weight t T ⊤ := by
    apply (r.active.states.le_up H).trans
    change I.tr _ - H.tr _ ≤ _
    rw [sub_le_iff_le_add', ← sub_zero (weight t T ⊤), ← b.bot', ← State.tr_shift]
    exact State.tr_mono (weight t T).monotone
      (((r.heat.states.le_up _).trans high).trans (State.shift_le_shift l _))
  refine ⟨I,c, ⟨h.expands.linked,hc,pace,b.pos,big,ini,?_,?_⟩, fun j i =>
    (r.stable r _).up (cost j i)⟩
  · intro j k i
    rw [add, ← add_assoc i]
    exact ((shift t e).monotone.iterate _ (hi i)).trans ((h.power j k _).trans (lo _))
  · have tr := surge.trans (b.transfer r.active h.expands.linked high low' _)
    have v := pow_le_pow_left₀ (div_nonneg (r.active.states.nonneg I) b.pos.le)
      ((div_le_iff₀ b.pos).mpr ini) 2
    change (I.tr s.step / weight t T ⊤)^2 ≤ _ at v
    linarith only [tr,v,low,small]

end Sparks

open Filter Function

theorem eventually_pace {a : ℤ} (h : 0 ≤ a) : ∀ᶠ p in atTop, Pace a p := by
  have v (k : ℕ) (C : ℝ) :
      ∀ᶠ p : ℕ in atTop, C * (p : ℝ)^k ≤ (2:ℝ)^p := by
    have t := (tendsto_pow_const_div_const_pow_of_one_lt k
      (by norm_num : (1:ℝ) < 2)).const_mul C
    rw [mul_zero] at t
    filter_upwards [t.eventually (ge_mem_nhds zero_lt_one)] with p hp
    rw [mul_div_assoc', div_le_iff₀ (by positivity),one_mul] at hp
    exact hp
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3*(a : ℝ))),
    v 0 8, v 2 (4*(3*(a:ℝ))^2)] with p hp g u v
  refine ⟨h,hp,?_,?_⟩ <;> push_cast
  · have pn := Nat.cast_nonneg (α := ℝ) p
    linarith only [mul_le_mul_of_nonneg_right g pn,pn]
  · linarith only [u,v]

/-- Pole width and lag budget. -/
def boom (p : ℕ) : ℕ := 256^p

def lag (p : ℕ) : ℤ := 4^p

theorem boom_pos (p) : 0 < boom p := pow_pos (by decide) p

theorem lag_one (p) : 1 ≤ lag p := one_le_pow₀ (by decide)

theorem boom_big (p) : (2:ℝ)^p ≤ boom p := by
  unfold boom
  exact_mod_cast Nat.pow_le_pow_left (by decide : 2 ≤ 256) p

private theorem slack {p} (hp : 0 < p)
    {k b : ℝ} (hk : k = boom p) (hb : b = lag p) :
    ((k+b)*b/k) * (b*b/k) ≤ 1 := by
  have e : k = b^4 := by
    rw [hk,hb,boom,lag]
    push_cast
    rw [pow_right_comm]
    norm_num
  have g : 2 ≤ b := by
    rw [hb,lag]
    push_cast
    exact (show (2:ℝ) ≤ 4 by norm_num).trans (le_self_pow₀ (by norm_num) hp.ne')
  have b₀ : 0 < b := (by norm_num : (0:ℝ) < 2).trans_le g
  have k₀ : 0 < k := by rw [e]; positivity
  have j : b ≤ k := by rw [e]; exact le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans g) (by decide)
  rw [div_mul_div_comm,div_le_iff₀ (by positivity), one_mul]
  calc
    _ = (k+b)*b^3 := by ring
    _ ≤ (k*b)*b^3 := mul_le_mul_of_nonneg_right
      ((show k+b ≤ k*2 by linarith only [j]).trans (mul_le_mul_of_nonneg_left g k₀.le))
      (by positivity)
    _ = _ := by rw [e]; ring

def band {L : Type} [PartialOrder L] [BoundedOrder L]
    (F : State L) (ρ : L → ℝ) (b i : ℤ) := ρ (F i) - ρ (F (i-b))

theorem band_rule {L : Type} [PartialOrder L] [BoundedOrder L]
    (F : State L) (ρ : L → ℝ) (b : ℤ) (c : ℝ) (e : ρ ⊥ = 0) :
    HasFiniteSupport (fun i => c * band F ρ b i) ∧
    (∑ᶠ i, c * band F ρ b i) = c * (b * ρ ⊤) := by
  have m (i) : band F ρ b i = ρ (F i) - ρ (F.shift (-b) i) := by
    rw [band,State.shift_apply,sub_eq_add_neg i]
  simp_rw [m]
  constructor
  · exact (F.finite_sub (F.shift (-b)) ρ).subset (fun i h => right_ne_zero_of_mul h)
  · rw [← mul_finsum,← State.tr_sub, State.tr_shift,e,Int.cast_neg]
    ring

theorem Sparks.burst {m p} [Finite ι] {r : Rotor t s T} {e : IsoA T T} {G}
    {x : ι → Mor T T} {a} (h : Sparks m p r e G x a) (hp : Pace a p) (eq : s.k = boom p)
    {L : Type} [Lattice L] [BoundedOrder L]
    {S : L ≃o L} {ρ : RankFn L} {F : State L} (surge : Surges m p S ρ F)
    (pos : 0 < ρ ⊤) (bot : ρ ⊥ = 0) (pres : ∀ u, ρ (S u) = ρ u)
    (top : s.k * ρ ⊤ = weight t T ⊤)
    (D : State L)
    (windows : ∀ i, Window (fun w => s.k * ρ ((ord S).run w (F i)))
      (fun w => weight t T ((ord (shift t e)).run w (G i)))
      ((s.k + lag p) * band D ρ (lag p) i) (lag p * band D ρ (lag p) i)) :
    ∃ I c, Storm m p r e I c ∧ ∀ j, Charge I (t.cut.map (x j)) a := by
  have big := (boom_big p).trans_eq eq.symm
  have k := (pow_pos (by norm_num) p).trans_le big
  refine h.ignite hp surge (slack hp.2.1 eq rfl) ?_ big
  have l c :
      (∑ᶠ i, c * band D ρ (lag p) i) ≤ (c * lag p / s.k) * weight t T ⊤ := by
    rw [(band_rule D ρ _ c bot).2,← top, ← mul_assoc _ s.k,
      div_mul_cancel₀ _ k.ne',mul_assoc]
  exact ⟨k,bot, weight_bot _ _,top,(mul_pos k pos).trans_eq top,pres,
    fun _ => t.length.sb_push_monic (t.cut.iso e).hom_monic _,
    ⟨_,_, (band_rule D ρ _ _ bot).1,(band_rule D ρ _ _ bot).1,l _,l _,windows⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
