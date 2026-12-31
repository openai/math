module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Meter
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Grid
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Projects
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Density
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic

/-!
# Radial projection layers
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip
open ArithmeticIntersections Packet Filter Fwd Delta
open scoped Topology
variable {L : ℝ} {t : Terrain} {f : Fixture L} {q : Probe L}
  {v : Venue f} {D : Desk t}

section Grid
variable {K : Type} [CompleteLattice K] [Ranked K] [CutOK K] {g : K → ℝ}
open Finset

def take (g : K → ℝ) (t : ℝ) := opt g ⊥ ⊤ t

/-- Left-grid bounds for the optimizer constrained to the interval below `x`. -/
lemma grid (h : Gain g) (le : ∀ z, g z ≤ rk z) (x : K) {n : ℕ} (hn : 0 < n) :
    let a := (∑ j ∈ range n, rk (opt g ⊥ x ((j : ℝ) / n))) / n
    g x ≤ a ∧ a ≤ g x + rk x / n := by
  have nz : (n : ℝ) ≠ 0 := by positivity
  let t (j : ℕ) := (j : ℝ) / n
  let z (j) := opt g ⊥ x (t j)
  let p (j) := net g (t j) (z j)
  have m (i j) : net g (t i) (z j) ≤ p i := h.net_le_opt (h.opt_mem bot_le (t j)) _
  have d (i) : t (i+1) = t i + 1 / n := by simp [t,add_div]
  have e : z 0 = x := by simp only [z,t,Nat.cast_zero,zero_div,h.opt_zero]
  have a : p 0 = g x := by simp only [p,e,net,t,Nat.cast_zero,zero_div,zero_mul,sub_zero]
  have b : p n = 0 := by
    refine le_antisymm ?_ (h.net_opt_nonneg x _)
    unfold p net
    rw [show t n = 1 from div_self nz, one_mul]
    exact sub_nonpos.mpr (le _)
  let r j := p j + rk (z j) / n
  dsimp only
  rw [Finset.sum_div]
  constructor
  · rw [show g x = p 0 - p n by rw [a,b,sub_zero], ← sum_range_sub' p n]
    apply sum_le_sum
    intro j _
    change _ ≤ rk (z j) / n
    have k := m (j+1) j
    dsimp only [p,net] at k ⊢
    linear_combination k + rk (z j) * d j
  · have e0 : g x + rk x / n = r 0 := by unfold r; rw [e,a]
    have nn : 0 ≤ r n := by
      unfold r; rw [b,zero_add]; exact div_nonneg (rk_nonneg _) (by positivity)
    rw [e0]
    refine le_trans ?_ (sub_le_self _ nn)
    rw [← sum_range_sub' r n]
    apply sum_le_sum
    intro j _
    change rk (z j) / n ≤ _
    have k := m j (j+1)
    dsimp only [r,p,net] at k ⊢
    linear_combination k - rk (z (j+1)) * d j

lemma take_grid (h : Gain g) (le : ∀ z, g z ≤ rk z) (x : K) {n : ℕ} (hn : 0 < n) :
    g x ≤ (∑ j ∈ range n, rk (x ⊓ take g ((j : ℝ) / n))) / n := by
  refine (grid h le x hn).1.trans (div_le_div_of_nonneg_right (sum_le_sum fun _ _ =>
    rk_mono (le_inf (h.opt_mem bot_le _).2 ?_)) (by positivity))
  exact h.opt_mono bot_le bot_le le_rfl le_top le_rfl

lemma two (h : Gain g) {x y : K} (d : IsCompl x y) (s : Delta.Split g x y) (r : ℝ) :
    let z := take g r
    x ⊓ z = opt g ⊥ x r ∧ z ⊓ x ⊔ z ⊓ y = z := by
  have k {a b} (d : IsCompl a b) (s : Delta.Split g a b) :
      take g r ⊓ a = opt g ⊥ a r := by
    have e := h.opt_sup_inf d.disjoint s bot_le bot_le r
    rwa [d.sup_eq_top, bot_sup_eq] at e
  dsimp only
  rw [inf_comm x, k d s, k d.symm s.symm]
  have e := h.opt_sup d.disjoint s bot_le bot_le r
  rw [d.sup_eq_top, bot_sup_eq] at e
  exact ⟨rfl,e.symm⟩
end Grid

lemma opt_push {R : Arith} [LengthComplete R.G] {A C : R.Bundle}
    {g : A.Cut → ℝ} {g' : C.Cut → ℝ} (h : Gain g) (h' : Gain g') {f : Mor A.gen C.gen}
    {x : A.Cut} (m : f.MonicOn x) (s : ∀ y ≤ x, g y = g' (f.push y)) (r : ℝ) :
    f.push (opt g ⊥ x r) = opt g' ⊥ (f.push x) r := by
  let z := opt g ⊥ x r
  obtain ⟨y,b,e⟩ := f.lift_sub (h'.opt_mem (bot_le (a := f.push x)) r).2
  have zx : z ≤ x := (h.opt_mem bot_le _).2
  have n {y} (b : y ≤ x) : net g r y = net g' r (f.push y) := by
    unfold net; rw [s y b,(m.mono b).rk_push]
  apply le_antisymm
  · refine h'.le_opt ⟨bot_le,f.push_mono zx⟩ ?_
    rw [← e, ← n b, ← n zx]
    exact h.net_le_opt ⟨bot_le,b⟩ r
  · rw [← e]
    refine f.push_mono (h.le_opt ⟨bot_le,b⟩ ?_)
    rw [n zx, n b, e]
    exact h'.net_le_opt ⟨bot_le,f.push_mono zx⟩ r

structure Track (b : Broadcast v D) (q : Probe L) : Prop where
  fast : Swift t q
  theory : q.Theory v.B.P t.good

namespace Track
variable {b : Broadcast v D} (h : Track b q) {w u : ℝ}

abbrev slot (b : Broadcast v D) (w : ℝ) := b.T.slotScalar w

variable [ETape.SlotValidAPI]
omit [ETape.SlotValidAPI] in
lemma unary (b : Broadcast v D) : (b.T.array Mat.one).Valid := b.valid

lemma valid (b : Broadcast v D) (hw : 0 < w) : (slot b w).Valid v.B.P t.good :=
  ETape.SlotValidAPI.valid b.valid hw _

abbrev bill (a : Note D) (w) : (b.T.T w).Cut → ℝ := tax b h.fast a.1 w
def slice (a : Note D) (w) : (b.T.T w).Cut := take (h.bill a w) a.2

variable [ConcertAPI] (a : Note D) {X Y : Box L}

lemma gain (hw : 0 < w) : Gain (h.bill a w) :=
  RoundTrip.gain b h.fast (unary b) h.theory hw a.1

lemma pair (hw : 0 < w) (s : Partners w X Y) :
    let r := h.slice a w
    let S := (slot b w).slot
    S X ⊓ r = opt (h.bill a w) ⊥ (S X) a.2 ∧ r ⊓ S X ⊔ r ⊓ S Y = r := by
  refine two (h.gain a hw) ((valid b hw).partners_isCompl s) ?_ _
  exact (laws b h.fast (a := Mat.one) b.valid h.theory hw).split
    (efficient b h.fast (unary b) hw a.1) s

lemma split (hw : 0 < w) : (slot b w).Split (h.slice a w) :=
  fun _ _ s => (h.pair a hw s).2

lemma meet (k : X.mass < w) :
    (slot b w).slot X ⊓ h.slice a w =
      opt (h.bill a w) ⊥ ((slot b w).slot X) a.2 := by
  obtain ⟨Y,s⟩ := exists_partner k
  exact (h.pair a (X.mass_pos.trans k) s).1

lemma projects (p) (k : X.mass < u) (le : u ≤ w) :
    (b.T.radTG p u w).push (h.slice a w ⊓ (slot b w).slot X) =
      h.slice a u ⊓ (slot b u).slot X := by
  have l := k.trans_le le
  have hu := X.mass_pos.trans k
  have hw := hu.trans_le le
  have pr := b.valid.slotScalar_projects p hu.le le
  have m := pr.monicOn (valid b hw) (valid b hu) k.le
  have e := pr.push k.le
  rw [inf_comm, h.meet a l, inf_comm, h.meet a k, ← e]
  refine opt_push (h.gain a hw) (h.gain a hu) m ?_ a.2
  have tr := h.theory.projects (valid b hw).neutral (valid b hu).neutral pr.integral
    (pr.epic (valid b hu)) (x := query b h.fast a.1 w) (x' := query b h.fast a.1 u)
    (Eventually.of_forall fun i => stamp_projects b (unary b) p _ hu le a.1) m.rk_push
  refine fun y hy => tr ?_ hy
  rw [e]
  exact (tax_slot b h.fast (unary b) h.theory l a.1).trans
    (tax_slot b h.fast (unary b) h.theory k a.1).symm

def fraction (a : Note D) (w) := rk (h.slice a w) / w

lemma rank_meet (k : X.mass < w) :
    rk (h.slice a w ⊓ (slot b w).slot X) = X.mass * h.fraction a w :=
  (h.split a (X.mass_pos.trans k)).density (valid b (X.mass_pos.trans k)) k.le

lemma consistent (hu : 0 < u) (le : u ≤ w) : h.fraction a w = h.fraction a u := by
  obtain ⟨_,Z,_,_,_,_,e,-⟩ := exists_doubled b.valid.pos (half_pos hu)
  have k : Z.mass < u := e.trans_lt (half_lt_self hu)
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  have m := (b.valid.slotScalar_projects p hu.le le).monicOn
    (valid b (hu.trans_le le)) (valid b hu) k.le
  apply mul_left_cancel₀ Z.mass_pos.ne'
  rw [← h.rank_meet a k, ← h.projects a p k le,
    (m.mono inf_le_right).rk_push, h.rank_meet a (k.trans_le le)]

lemma rate (hw : 0 < w) : h.fraction a w = h.fraction a 1 := by
  rcases le_total 1 w with l | l
  · exact h.consistent a one_pos l
  · exact (h.consistent a hw l).symm

lemma step (p : Nat.Primes) (hw : 0 < w) (half : w/2 < u) (le : u ≤ w) :
    (b.T.radTG p u w).push (h.slice a w) ≤ h.slice a u := by
  obtain ⟨_,X,Y,d,_,_,x,y,_⟩ := exists_doubled b.valid.pos (half_pos hw)
  have s : Partners w X Y := ⟨d,by rw [x,y,add_halves]⟩
  rw [← (h.pair a hw s).2, Mor.push_sup,
    h.projects a p (x.trans_lt half) le, h.projects a p (y.trans_lt half) le]
  exact sup_le inf_le_left inf_le_left

lemma descend (p : Nat.Primes) (hu : 0 < u) (le : u ≤ w) :
    (b.T.radTG p u w).push (h.slice a w) ≤ h.slice a u := by
  obtain ⟨n,k⟩ : ∃ n : ℕ, w < n * (u/2) := by
    obtain ⟨n,k⟩ := exists_nat_gt (w / (u/2))
    exact ⟨n,(div_lt_iff₀ (half_pos hu)).mp k⟩
  induction n generalizing w with
  | zero => push_cast at k; linarith
  | succ n ih =>
    have hw := hu.trans_le le
    rcases lt_or_ge (w/2) u with s|s
    · exact h.step a p hw s le
    let r := w - u/2
    have ur : u ≤ r := by dsimp [r]; linarith
    have lt : w/2 < r := by dsimp [r]; linarith
    have rw' : r ≤ w := by dsimp [r]; linarith
    have tr : (b.T.radTG p r w).seq (b.T.radTG p u r) = b.T.radTG p u w := by
      unfold ETape.radTG
      rw [Arith.Bundle.map_seq_map, b.valid.radT_trans p hu.le ur rw']
    rw [← tr, Mor.seq_push]
    refine ((b.T.radTG p u r).push_mono (h.step a p hw lt rw')).trans (ih ur ?_)
    dsimp [r]; push_cast at k; linarith

omit [ETape.SlotValidAPI] [ConcertAPI] in
lemma rank_zero (x : (b.T.T 0).Cut) : rk x = 0 := by
  have r : rk (⊤ : (b.T.T 0).Cut) = 0 := by
    rw [Sb.rk_top]
    exact (b.valid.rank le_rfl).trans (mul_zero _)
  exact le_antisymm ((rk_mono le_top).trans r.le) (rk_nonneg _)

def ghost : Ghost b.T where
  piece := h.slice a
  size := h.fraction a 1
  rank {w} hw := by
    rcases hw.eq_or_lt with rfl|l
    · rw [rank_zero,mul_zero]
    · rw [← h.rate a l, fraction, div_mul_cancel₀ _ l.ne']
  slot X {w} k := by
    rw [mul_comm, ← h.rate a (X.mass_pos.trans k), ← h.rank_meet a k]
    symm
    change rk (h.slice a w ⊓ (b.T.evG X w).range) = _
    rw [← Mor.push_pull]
    exact (len _).sb_push_monic (b.valid.evG_monic k) _
  rad p {u w} hu le := by
    rcases hu.eq_or_lt with rfl|l
    · have e : h.slice a 0 = ⊤ := eq_of_le_of_rk_ge le_top (by rw [rank_zero,rank_zero])
      rw [e]; exact le_top
    · exact h.descend a p l le

lemma hear (B : t.Frame L) (x : D.F.Single) :
    listen b.full (h.ghost a) x B =
      rk (stamp b B (dial B) x ⊓ h.slice a (dial B)) / B.val.mass := by
  change rk (b.showAt.glyph x B (dial B) ⊓ (b.T.evG B _).pull (h.slice a _)) / _ = _
  congr 1
  let ev := b.T.evG B (dial B)
  change _ = rk (ev.push _ ⊓ _)
  erw [← Mor.push_inf_pull]
  exact ((len _).sb_push_monic (b.valid.evG_monic (lt_dial B)) _).symm

lemma echo (X : t.Frame L) (s : Session b h.fast X) :
    Echo (D := D) (fun x a => listen b.full (h.ghost a) x X)
      q.innerU (-X.val.band.hi) (-X.val.band.lo) := by
  obtain ⟨p,l,e⟩ := s
  have hw := dial_pos X
  refine ⟨p,⟨?_,?_⟩,l⟩
  · intro x y n hn
    obtain ⟨r,c,k⟩ := payment b h.fast (unary b) h.theory (lt_dial X) x y
    rw [tendsto_nhds_unique c (e x y)] at k
    simp only [h.hear]
    rw [← Finset.sum_div, div_right_comm, le_div_iff₀ X.val.mass_pos]
    exact k.trans (take_grid (h.gain (y,0) hw)
      (tax_le b h.fast (unary b) h.theory hw y) _ hn)
  · intro y n hn
    let z := (slot b (dial X)).slot X
    have r : rk z = X.val.mass := ((valid b hw).slot_rank (lt_dial X).le).trans
      (by rw [slot, ETape.slotScalar_mult, b.unit, one_mul])
    have k : h.bill (y,0) (dial X) z = X.val.mass * rk y :=
      tax_slot b h.fast (unary b) h.theory (lt_dial X) y
    have top : stamp b X (dial X) (⊤ : D.F.Single) = z := stamp_top b X
    have m (t) : z ⊓ h.slice (y,t) (dial X) = opt (h.bill (y,0) (dial X)) ⊥ z t :=
      h.meet (y,t) (lt_dial X)
    have e' (t) : listen b.full (h.ghost (y,t)) (⊤ : D.F.Single) X =
        rk (opt (h.bill (y,0) (dial X)) ⊥ z t) / X.val.mass := by
      rw [h.hear, top, ← m]
      rfl
    simp only [e']
    rw [← Finset.sum_div, div_right_comm, div_le_iff₀ X.val.mass_pos]
    refine (grid (h.gain (y,0) hw) (tax_le b h.fast (unary b) h.theory hw y) z hn).2.trans ?_
    rw [r,k]
    exact le_of_eq (by ring)

end Track

public theorem chorus [ConcertAPI] [ETape.SlotValidAPI]
    (s : League f t)
    (run : ∀ p : s.Stop, ∃ (q : Probe L) (qv : Swift t q),
      q.Theory p.v.B.P t.good ∧ ∀ X, Session p.b qv X) : Chorus s := by
  intro p
  obtain ⟨q,qv,theory,done⟩ := run p
  have h : Track p.b q := ⟨qv,theory⟩
  exact ⟨h.ghost,q.innerU,qv.large,fun B => h.echo B (done B)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip
