module

public import OAI.NumberTheory.Transcendence.Drive.Scale
public import OAI.NumberTheory.Transcendence.Shared.AGL.Tile

/-!
# The affine-frame deck

Store full affine frames mod `N`, a multiple of the observable modulus `n`.
Locations are measured with tiles furnished by the unitriangular tiling lemma.
We choose a dyadic family so widths fit simultaneously in the modulus at
all scales, while keeping polynomial bounds.

`Deploy` means we can execute a particular subroutine on such decks with
arbitrary precision reserve, under some scale and tile requirements; for
example, we will deploy path moves this way. If arbitrary translations can
be deployed, the vertex is ready.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive
namespace Affine

open Matrix

variable {K : IntermediateField ℚ ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {n N A p c d m : ℕ}

/-- Moves unitriangular in linear part, with bounded entries. -/
structure Short (b : ι → ℕ) (L : ℕ) (g : AGL ι ℤ) : Prop where
  upper : g ∈ AGL.upper b ℤ
  lin (i j) : (g.lin.val i j).natAbs ≤ L
  offset (i) : (g.offset i).natAbs ≤ L

lemma Short.mono {b : ι → ℕ} {g : AGL ι ℤ} {L L' : ℕ}
    (h : Short b L g) (hle : L ≤ L') : Short b L' g :=
  ⟨h.upper, fun i j => (h.lin i j).trans hle, fun i => (h.offset i).trans hle⟩

/-- Tiles on frames. -/
abbrev Tiles (ι : Type) [DecidableEq ι] [Fintype ι] (N : ℕ) :=
  ℕ → AGL ι (ZMod N) → AGL ι ℤ

def step (N : ℕ) : AGL ι ℤ →* Equiv.Perm (AGL ι (ZMod N)) :=
  (MulAction.toPermHom _ _).comp (AGL.map (Int.castRingHom (ZMod N)))

def gal (N : ℕ) [NeZero N] (x : Vertex K ι) :
    GK K →* Equiv.Perm (AGL ι (ZMod N)) :=
  (MulAction.toPermHom _ _).comp (AGL.linear.comp (x.galMod N))

def StableTile (b : ι → ℕ) (L : ℕ) (t : AGL ι (ZMod N) → AGL ι ℤ)
    (h : AGL ι (ZMod N)) : Prop :=
  ∀ g, Short b L g → t (step N g h) = g * t h

/-- Tile stability needed, for all scales. -/
def Stable (b : ι → ℕ) (p A c : ℕ) (t : Tiles ι N) : Prop :=
  ∀ {B : ℕ}, 2 ≤ B → B ≤ A →
    Rare (2*p*B) fun h => ¬StableTile b (B^c) (t B) h

lemma Stable.mono [NeZero N] {b : ι → ℕ} {t : Tiles ι N} {c' : ℕ}
    (ht : Stable b p A c t) (hle : c' ≤ c) : Stable b p A c' t := by
  intro B hB hBA
  exact (ht hB hBA).mono fun _ hn hs => hn fun g hg =>
    hs g (hg.mono (Nat.pow_le_pow_right (by omega) hle))

open AGL.Tiling in
lemma stable_exists (b : ι → ℕ) (p c : ℕ) :
    ∃ r : ℕ, ∀ {n A : ℕ}, 2 ≤ n → 2 ≤ A →
      ∃ N : ℕ, 2 ≤ N ∧ n ∣ N ∧ N ≤ n * A^r ∧
      ∃ t : Tiles ι N, Stable b p A c t ∧
        ∀ {B : ℕ}, 2 ≤ B → B ≤ A → ∀ h z, ((t B h).coord z).natAbs ≤ B^r := by
  let C := max c (2*p+1)
  let e := exponent (Fintype.card ι) C
  let f := coordExponent (Fintype.card ι) C
  let r := max (2*e) (2*f)
  let power (Z : ℕ) := 2 ^ (Nat.log 2 Z + 1)
  have bound {Z : ℕ} (hZ : 2 ≤ Z) : power Z ≤ Z^2 := by
    unfold power
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) hZ
  refine ⟨r, ?_⟩
  intro n A hn hA
  let N := n * (power A)^e
  have hN : 2 ≤ N := hn.trans (Nat.le_mul_of_pos_right _ (by unfold power; positivity))
  have : NeZero N := ⟨by omega⟩
  refine ⟨N, hN, dvd_mul_right .., Nat.mul_le_mul_left _
    (exp_expand (by omega) (bound hA) (le_max_left ..)), ?_⟩
  have build (B : ℕ) (hB : 2 ≤ B) (hBA : B ≤ A) :
      ∃ t : AGL ι (ZMod N) → AGL ι ℤ,
        Rare (2*p*B) (fun h => ¬StableTile b (B^c) t h) ∧
        ∀ h z, ((t h).coord z).natAbs ≤ B^r := by
    have hp : B ≤ power B := (Nat.lt_pow_succ_log_self (by decide) B).le
    have hd : (power B)^e ∣ N := by
      have he : power B ∣ power A := pow_dvd_pow _ (Nat.succ_le_succ (Nat.log_mono_right hBA))
      exact (pow_dvd_pow_of_dvd he e).trans (dvd_mul_left ..)
    obtain ⟨T, m, hm, ht⟩ := turnkey b C (hB.trans hp) hd
    refine ⟨T.tile, ?_, fun h z => (ht h z).trans
      (exp_expand (by omega) (bound hB) (le_max_right ..))⟩
    have hw (a : ℕ) (ha : a ≤ C) : B^a ≤ power B ^ C :=
      (Nat.pow_le_pow_right (by omega : 0 < B) ha).trans (Nat.pow_le_pow_left hp _)
    refine (hm.rare.weaken ((two_pow_expand (2*p) hB).trans (hw _ (le_max_right ..)))).mono ?_
    intro h hn hi
    refine hn fun g hg => ?_
    have hg' := hg.mono (hw _ (le_max_left ..))
    exact (T.step hg.upper (hm.cost_le g hg.upper hg'.lin (by simpa using hg'.offset))
      (T.interior_mono (Nat.one_le_pow _ _ (by omega)) hi)).1
  choose! t ht ht' using build
  exact ⟨t, fun {_} => ht _, fun {_} => ht' _⟩

/-- Deck data. -/
structure Plan (K : IntermediateField ℚ ℂ) (ι : Type) [DecidableEq ι] [Fintype ι]
    (n N : ℕ) where
  base : Vertex K ι
  dvd : n ∣ N
  tiles : Tiles ι N
  threshold : ℕ

namespace Plan

variable [NeZero N] (F : Plan K ι n N)

/-- The frame deck. -/
@[implicit_reducible] def deck : Deck K ι n where
  H := AGL ι (ZMod N)
  decEq := Classical.typeDecidableEq _
  frame := AGL.map (ZMod.castHom F.dvd (ZMod n))
  gal := gal N F.base
  move u := step N (AGL.shift u)
  threshold := F.threshold
  tile := F.tiles

def station (x : Vertex K ι) : Station F.deck where
  P := x.P
  gal := gal N x

def cmd : AGL ι ℤ →* Cmd F.deck :=
  (MonoidHom.id _).prod (step N)

lemma frame_step (g : AGL ι ℤ) (h : AGL ι (ZMod N)) :
    F.deck.frame (step N g h) = AGL.map (Int.castRingHom _) g * F.deck.frame h := by
  let φ := ZMod.castHom F.dvd (ZMod n)
  change AGL.map φ (AGL.map (Int.castRingHom (ZMod N)) g * h) = _
  rw [map_mul, AGL.map_map,
    show φ.comp _ = Int.castRingHom (ZMod n) from Subsingleton.elim _ _]
  rfl

lemma good [NeZero n] (hcard : N ^ Fintype.card (AGL.Coord ι) ≤ (n*A)^c)
    (ht : ∀ {B : ℕ}, 2 ≤ B → B ≤ A → ∀ h z, ((F.tiles B h).coord z).natAbs ≤ B^c) :
    F.deck.Good F.base c A where
  card := AGL.card_le.trans (by rwa [ZMod.card])
  small := ht
  frame_gal := by
    intro σ h
    let φ := ZMod.castHom F.dvd (ZMod n)
    have hm : GeneralLinearGroup.map φ (F.base.galMod N σ) = F.base.galMod n σ := by
      change GeneralLinearGroup.map (φ.comp (ZHat.mod N)) (F.base.gal σ) = _
      rw [ZHat.eq_mod _ (φ.comp (ZHat.mod N))]
      rfl
    change AGL.map φ (AGL.linear (F.base.galMod N σ) * (show AGL ι (ZMod N) from h)) = _
    rw [map_mul, AGL.map_linear, hm]
    rfl
  frame_move := by
    intro u h
    change F.deck.frame (step N (AGL.shift u) h) = _
    rw [frame_step, AGL.map_shift]
    rfl
  move_add := by
    intro u v
    change step N (AGL.shift (u + v)) = _
    rw [AGL.shift_add, map_mul]
    rfl

end Plan

/-- A family of commands, indexed by the requested translation. -/
abbrev Move (ι : Type) [DecidableEq ι] [Fintype ι] := (ι → ℤ) → AGL ι ℤ

/-- We can deploy a family of moves.

* `l` is the fee, which can affect how large a reserve `p` we will need.
* `c` is the constant for scale and tile requirements, depending on reserve.
* `t` is an additional threshold, needed only for qualitative results.

This form makes it easy to combine subroutines; in particular the constants
for any fixed finite list of moves can always be handled simultaneously.
-/
def Deploy (b : ι → ℕ) (Q : Prop) (y x : Vertex K ι) (w : Move ι) : Prop :=
  ∃ l : ℕ, ∀ p : ℕ, 1 ≤ p → ∃ c : ℕ, 2 ≤ c ∧
   ∀ {N A : ℕ} [NeZero N], 2 ≤ N → 2 ≤ A → ∃ t : ℕ, (Q → t = 0) ∧
    ∀ {J : Type} [DecidableEq J] [Fintype J] {ρ : AGL ι ℂ →* Matrix J J ℂ}
        {d m : ℕ} {H : ℝ},
      Scale N d A c m → t ≤ m → SmallRep d ρ → budget N d A c m ≤ H →
      ∀ {n : ℕ} (F : Plan K ι n N), Stable b p A c F.tiles →
      ∀ e : Engine F.base F.deck ρ p A m H,
        e.Run l (F.station y) (F.station x) (fun a => F.cmd (w a.1))

variable {b : ι → ℕ} {Q : Prop} {x y z : Vertex K ι}

lemma scale_mono (s : Scale N d A c m) {r : ℕ} (hr : 2 ≤ r) (hle : r ≤ c) :
    Scale N d A r m :=
  ⟨s.n_ge, s.d_ge, s.a_ge, hr, (Nat.pow_le_pow_right s.one hle).trans s.m_ge⟩

lemma budget_mono (s : Scale N d A c m) {r : ℕ} (hle : r ≤ c) :
    budget N d A r m ≤ budget N d A c m := by
  have := s.log
  unfold budget
  gcongr

lemma Deploy.one : Deploy b Q x x (fun _ => 1) := by
  refine ⟨0, fun p _ => ⟨2, le_rfl, ?_⟩⟩
  intro N A _ _ _
  refine ⟨0, fun _ => rfl, ?_⟩
  intro J _ _ ρ d m H _ _ _ _ n F _ e
  simpa only [map_one] using e.idle (F.station x)

lemma Deploy.mul {w v : Move ι}
    (hw : Deploy b Q z y w) (hv : Deploy b Q y x v) :
    Deploy b Q z x (fun a => w a * v a) := by
  obtain ⟨l, hl⟩ := hw
  obtain ⟨r, hr⟩ := hv
  refine ⟨l+r+1, fun p hp => ?_⟩
  obtain ⟨c, hc, h⟩ := hl p hp
  obtain ⟨c', hc', h'⟩ := hr p hp
  have he := le_max_left c c'
  have he' := le_max_right c c'
  refine ⟨_, hc.trans he, ?_⟩
  intro N A _ hN hA
  obtain ⟨t, ht, hw⟩ := h hN hA
  obtain ⟨t', ht', hv⟩ := h' hN hA
  refine ⟨max t t', (fun hQ => by rw [ht hQ, ht' hQ, max_self]), ?_⟩
  intro J _ _ ρ d m H s hm hρ hH n F hs e
  simp_rw [map_mul]
  exact Engine.Run.mul
    (hw (scale_mono s hc he) ((le_max_left ..).trans hm) hρ
      ((budget_mono s he).trans hH) F (hs.mono he) e)
    (hv (scale_mono s hc' he') ((le_max_right ..).trans hm) hρ
      ((budget_mono s he').trans hH) F (hs.mono he') e)

/-- All translations deployable implies readiness. -/
lemma Deploy.ready (h : Deploy b Q x x (fun a => AGL.shift a)) :
    x.Ready Q := by
  obtain ⟨l, hl⟩ := h
  apply ready_of_runs l
  intro p hp
  obtain ⟨c, hc, h⟩ := hl p hp
  obtain ⟨r, hr⟩ := stable_exists b p c
  let C := max ((r+1)*c) ((r+1)*Fintype.card (AGL.Coord ι))
  have hc' : (r+1)*c ≤ C := le_max_left ..
  have h2 : 2 ≤ C :=
    hc.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos r)).trans hc')
  have hr' : r ≤ C :=
    (Nat.le_succ r).trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < c)).trans hc')
  refine ⟨C, h2, ?_⟩
  intro n A _ hn hA
  obtain ⟨N, hN, hd, hle, T, hT, htile⟩ := hr hn hA
  have : NeZero N := ⟨by omega⟩
  obtain ⟨t, ht, hw⟩ := h hN hA
  let F : Plan K ι n N := ⟨x, hd, T, t⟩
  have hb : A ≤ n*A := Nat.le_mul_of_pos_left _ (by omega)
  have hpow (d : ℕ) (hd : 1 ≤ d) : N*d*A ≤ (n*d*A)^(r+1) := calc
    _ ≤ n*A^r*d*A := by gcongr 2
    _ = n*d*A*A^r := by ring
    _ ≤ _ := by
      rw [pow_succ']
      gcongr
      exact Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨F.deck, F.good ?_ ?_, ht, ?_⟩
  · have h1 : N ≤ (n*A)^(r+1) := by
      have h' := hpow 1 le_rfl
      rw [mul_one, mul_one] at h'
      exact (Nat.le_mul_of_pos_right _ (by omega : 0 < A)).trans h'
    exact exp_expand (by omega) h1 (le_max_right ..)
  · intro B hB hBA h z
    exact (htile hB hBA h z).trans (Nat.pow_le_pow_right (by omega) hr')
  · intro J _ _ ρ d m s hm hρ e
    have hd := s.d_ge
    have hy := hpow d (by omega)
    have s' : Scale N d A c m :=
      ⟨hN, hd, hA, hc, s.expand hy hc'⟩
    exact hw s' hm hρ (s.pay (by positivity) (by exact_mod_cast hy) hc') F hT e

end Affine
end OAI.NumberTheory.Transcendence.Drive
