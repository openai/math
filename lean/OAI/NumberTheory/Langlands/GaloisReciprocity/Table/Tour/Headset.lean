module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Install
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Send
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Sync

/-!
# Strong pair compatibility and optimality
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open _root_.Topology
open Filter hiding map_top map_bot map_inf map_sup

variable {t : Terrain} {R : Type} [CommRing R] {Q : Quest t R} {W : Campus t}

namespace Tour

variable (a : Tour W)

abbrev Session := a.play.Matches

variable (m : a.Session)

/-- Low and high strong readings. -/
def pair : Pair a.S m.ambient where
  lo := m.low.comp a.play.sf
  hi := m.high.comp a.play.sf
  rank_lo _ := (Shard.rank_beam _ _).trans (Shard.rank_beam _ _)
  rank_hi _ := (Shard.rank_beam _ _).trans (Shard.rank_beam _ _)

lemma sends_low (x) : m.Sends (fun p => a.read p 0 x) ((a.pair m).lo x) :=
  m.low_sf x

lemma sends_high (x) : m.Sends (fun p => a.read p 1 x) ((a.pair m).hi x) :=
  m.high_sf x

lemma flat_pair {x} (h : a.Flat x) : (a.pair m).Flat x := by
  obtain ⟨y,rfl⟩ := h
  exact m.iso ⟨y,(a.play.sf_hs y).symm⟩

variable {a} {s : Song Q} {x y : Label a.S s.A}

lemma cross {A : Type} {r u : Label a.S A}
    (h : ∀ p, (a.ear p 1 r).Comm (a.ear p 0 u)) :
    (r.push (a.pair m).hi).Comm (u.push (a.pair m).lo) := by
  intro c b
  refine (Event.split_yes _ ((u.push _).ev c)).mpr ?_
  have v := a.sends_low m (u.cell c)
  exact ((((v.sup (a.sends_high m (r.cell bᶜ))).inf (a.sends_high m (r.cell b))).sup v).inf
    (a.sends_low m (u.cell cᶜ))).vanish (fun p =>
      (Event.split_yes _ ((a.ear p 0 u).ev c)).mp (h p c b))

lemma Track.diagonal (h : a.Track s x) : (a.pair m).Diagonal x :=
  cross m (fun p => (h.comm p 1).symm)

/-- Two labels commuting also across pitches. -/
structure Mixed {A : Type} (a : Tour W) (x y : Label a.S A) : Prop where
  here : x.Comm y
  forward (p j) : (a.ear p 0 x).Comm (a.ear p j y)
  reverse (p j) : (a.ear p 0 y).Comm (a.ear p j x)

lemma Mixed.compatible (g : a.Mixed x y) (hx : a.Track s x) (hy : a.Track s y) :
    (a.pair m).Compatible s.k x y where
  here := g.here
  there := cross m fun p => (g.reverse p 1).symm
  back := cross m fun p => (g.forward p 1).symm
  entry {b c d e} n := by
    by_contra ne
    refine n (((a.sends_low m _).inf (a.sends_high m _)).vanish (fun p => ?_))
    rw [map_inf,map_inf,inf_inf_inf_comm]
    by_contra nz
    obtain ⟨i,k,l⟩ := ((hx.play p 1 b d (ne_bot_of_le_ne_bot nz inf_le_left)).and
      (hy.play p 1 c e (ne_bot_of_le_ne_bot nz inf_le_right))).exists
    exact ne (k.symm.trans l)

variable (a)

/-- Gain before passing to limit. -/
def prize {D : Desk t} (q : D.Pair) (x : D.S.Single) (p : ℝ) (y : D.S.Single) : ℝ :=
  rk (q.low (D.sf x) ⊓ q.high (D.sf y)) - p * rk y

lemma prize_max {D : Desk t} {q : D.Pair} (g : q.StrongOptimal) (x p) :
    ∃ z, ∀ y, prize q x p y ≤ prize q x p (D.hs z) := by
  obtain ⟨z,h⟩ := g x p
  refine ⟨z,fun y => ?_⟩
  have l := h (D.sf y)
  rw [D.sf.rk_app] at l
  rw [prize,prize,D.hs.rk_app]
  exact l

lemma prize_tend (x y : (i : ℕ) → (a.d i).S.Single) (p) :
    Tendsto (fun i => prize (m.q i) (x i) p (y i)) late
      (𝓝 ((a.pair m).gain (ordinary.see x) p (ordinary.see y))) :=
  Shard.mass_tendsto _ |>.sub ((Shard.mass_tendsto y).const_mul p)

def Best : Prop := ∀ i, (m.q i).StrongOptimal

variable {a m}

lemma Best.win (h : a.Best m) (x p) :
    ∃ y, a.Flat y ∧ (a.pair m).Wins x p y := by
  obtain ⟨u,rfl⟩ := ordinary.exists_rep x
  choose z g using fun i => prize_max (h i) (u i) p
  refine ⟨a.hs (ordinary.see z),⟨_,rfl⟩,fun w => ?_⟩
  obtain ⟨v,rfl⟩ := ordinary.exists_rep w
  exact le_of_tendsto_of_tendsto (a.prize_tend m u v p)
    (a.prize_tend m u (fun i => (a.d i).hs (z i)) p)
    (Eventually.of_forall fun i => g i (v i))

lemma Best.optimal (h : a.Best m) : (a.pair m).Optimal := by
  intro x p
  obtain ⟨y,f,w⟩ := h.win x p
  exact ⟨y,a.flat_pair m f,w⟩

lemma Best.flat (h : a.Best m) {x} (f : (a.pair m).Flat x) : a.Flat x := by
  obtain ⟨y,l,g⟩ := h.win x (1/2)
  have e : x = y := le_antisymm
    (g.cross (Pair.wins_one.mpr f.ge) (by norm_num))
    ((Pair.wins_zero.mpr f.le).cross g (by norm_num))
  rwa [e]

lemma rank_pos {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {x : L} (h : x ≠ ⊥) : 0 < rk x :=
  rk_bot.symm.trans_lt (Ranked.rk_strictMono (bot_lt_iff_ne_bot.mpr h))

private lemma full_criterion {L M A : Type}
    [CompleteLattice L] [Ranked L] [CompleteLattice M] [Ranked M] [RankCC L]
    (p : Pair L M) (x : Label L A) (k : p.Optimal) (d : p.Diagonal x)
    (hit : ∀ b y, y ≠ ⊥ → p.Flat y → x.Splits y → y ⊓ x.atom b ≠ ⊥) :
    p.Full x := by
  refine ⟨d,fun b => ?_⟩
  let y := p.core (x.cell {b}ᶜ)
  have c : IsCompl (p.hull (x.atom b)) y := k.hull_isCompl (d.good {b})
  by_contra ne
  have n : y ≠ ⊥ := by
    intro e
    apply ne
    simpa only [e,sup_bot_eq] using c.sup_eq_top
  exact hit b y n (k.core_flat _) (fun t => k.splits_core (d {b}ᶜ t))
    (c.disjoint.symm.mono_right (k.le_hull _)).eq_bot

lemma Best.full [Finite R] (h : a.Best m) (g : s.Sharp W) (hx : a.Track s x) :
    (a.pair m).Full x := by
  refine full_criterion _ _ h.optimal (hx.diagonal m) fun b y n f sp z => ?_
  obtain ⟨a',x',h',e⟩ := hx.restrict g.world n (h.flat f) sp
  have p := mul_pos (rank_pos n) (rank_pos (g.atom h' b))
  rw [← e,z,rk_bot] at p
  exact lt_irrefl _ p

end Tour

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
