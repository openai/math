module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Disc
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.TableAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Setlist
public import OAI.NumberTheory.Langlands.GaloisReciprocity.StationAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Finale.Transport
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.FirstSong
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.LastSong
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Launch
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Deliver
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Finite table extraction seam
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
open Table Function Set _root_.Filter

variable {t : Terrain} {R : Type} [CommRing R] {r : ℕ}
  {c : Nat.Primes → ℤ → R} {W : Campus t}

/-- A setlist is perfect here if its label is uniform and its rows are distinct. -/
structure Perfect (s : Setlist c r W) : Prop where
  uniform (x y) : rk (s.x.atom x) = rk (s.x.atom y)
  inj : Injective s.k

/-- A disc matching a setlist and prescriptions. -/
structure Needle (s : Setlist c r W) (d : Disc R) : Prop where
  match_pair : ∃ a : d.F.G ≃ s.A, ∀ x y, s.k (a x) (a y) = d.pair x y
  even : d.Even
  small : d.Small r t.N
  unram (v : FinPlace ℚ) : v.p ∈ t.good → d.Unram v
  sound (v : FinPlace ℚ) : v.p ∈ t.good → d.sound v = c v.p

/-- Under the same hypotheses as `TableAPI.table`, a perfect setlist
(with theater). -/
def Press : Prop :=
  ∀ {R : Type} [CommRing R] [Finite R] [Nontrivial R] {t : Terrain} {r : ℕ}
    {c : Nat.Primes → ℤ → R},
    (∀ p ∈ t.good, ∀ j, c p (j+t.N) = c p j) →
    (∀ p ∈ t.good, ∀ j, c p (-j) = c p j) →
    (∃ d, ∀ p ∈ t.good, c p 0 = d) →
    Loadable t r c →
    ∃ (W : Campus t), W.World ∧ (∃ L, 2*t.L ≤ L ∧ W.Theater L) ∧
      ∃ s : Setlist c r W, Perfect s

/-- From any such perfect setlist, a matching disc. -/
def Spin : Prop :=
  ∀ {R : Type} [CommRing R] [Finite R] {t : Terrain} {r : ℕ}
    {c : Nat.Primes → ℤ → R} {W : Campus t},
    (∃ L, 2*t.L ≤ L ∧ W.Theater L) →
    ∀ (s : Setlist c r W), Perfect s → ∃ d, Needle s d

/-- A disc as in `Spin` yields in particular the interpolation conclusion
used on the way to reciprocity. -/
theorem needle_lift [Finite R] {s : Setlist c r W} {d : Disc R}
    (h : Needle s d) : TableLift t.good r c := by
  refine ⟨_, d.play_mul, d.locally, ?_, ?_, ?_, ?_⟩
  · intro v hv σ n e
    rw [d.record (h.unram v hv) _ _ e, h.sound v hv]
  · intro v hv
    exact (d.unram_iff v).mp (h.unram v hv)
  · change Finite (rows d.play)
    have : 0 < Nat.card (rows d.play) := by rw [d.card_play]; exact Nat.card_pos
    exact Nat.finite_of_card_ne_zero this.ne'
  · change Nat.card (rows d.play) ≤ _
    rw [d.card_play]
    exact h.small.bound

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl

/-!
# From sharp song to table; orbit to disc
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
open Table Function Set _root_.Filter

variable {t : Terrain} {R : Type} [CommRing R] {W : Campus t}

private theorem press_of_sharp [Finite R] {Q : Quest t R} {s : Song Q} (g : s.Sharp W) :
    ∃ z : Setlist Q.c Q.r W, Perfect z := by
  have := g.nonempty
  obtain ⟨D,x,sat,l,h⟩ := g.chosen
  obtain ⟨v,p,a⟩ := sat.horizon
  let z : Setlist Q.c Q.r W :=
    { A := s.A, k := s.k, symm := s.symm, small := s.small,
      D := D, x := x, loud := l, probe := v, large := p,
      sync := g.sync h
      pos := by
        intro b
        rw [← record_rank D x]
        exact Tour.rank_pos (g.atom h b)
      iid := by
        intro b d f hf u v hw s
        obtain ⟨q,op,Q⟩ := a u v hw s
        rw [← g.record_iid h op]
        exact Q _ f hf }
  refine ⟨z, ?_, g.inj⟩
  intro b d
  change rk (x.atom b) = rk (x.atom d)
  rw [← record_rank D, ← record_rank D _ d]
  exact g.uniform (h.tone b) (h.tone d)

theorem via_song [StationAPI] : Press := by
  intro R _ _ _ t r c period even diag load
  have := service
  let q : Quest t R :=
    ⟨c,r,period,even,diag,
     fun W => W.World ∧ ∃ L, 2*t.L ≤ L ∧ W.Theater L,
     fun _ h => h.1,fun m => by
       obtain ⟨k,b,h⟩ := load m
       obtain ⟨W,L,w,l,r,d⟩ := launch h
       exact ⟨k,b,W,⟨w,L,l,r⟩,d⟩⟩
  obtain ⟨W,g,s,h⟩ := q.song
  exact ⟨W,g.1,g.2,press_of_sharp h⟩

variable {r : ℕ} {c : Nat.Primes → ℤ → R} (s : Setlist c r W)

/-- Witness for an action filling the label set, reading correctly on Frobenius;
we only need properties of the orbit map. -/
structure Fills (b : AbsGal ℚ → s.A) : Prop where
  surj : Surjective b
  lc : IsLocallyConstant b
  mul (x y) : s.k (b 1) (b (x*y)) = s.k (b x⁻¹) (b y)
  reads (v : FinPlace ℚ) (hv : v.p ∈ t.good) (σ : AbsGal v.Comp) (n : ℤ)
    (hn : (AbsGal.degree _ σ).toAdd = n) (g) :
    s.k (b 1) (b (g * v.loc.galMap σ * g⁻¹)) = c v.p n ∧
      (n = 0 ∨ n = t.N → b (g * v.loc.galMap σ * g⁻¹) = b 1)

variable [PNT.FrobeniusDensity]

omit [CommRing R] in
private theorem exp_extend (d : Disc R)
    (h : ∀ v : FinPlace ℚ, v.p ∈ t.good →
      (d.F.proj (v.loc.galMap (AbsGal.aFrob _))) ^ t.N = 1) (x) :
    x ^ t.N = (1 : d.F.G) := by
  have hg : {v : FinPlace ℚ | v.p ∈ t.good} ∈ degreeOne ℚ :=
    degreeOne_le_cofinite (FinPlace.ratEquiv.injective.tendsto_cofinite t.good_cofinite)
  obtain ⟨y,rfl⟩ := d.F.surjective_proj x
  change y ∈ d.F.proj ⁻¹' {x | x ^ t.N = 1}
  refine closure_minimal ?_ ((isClosed_discrete _).preimage d.F.continuous_proj)
    (PNT.FrobeniusDensity.dense_arithmetic hg y)
  rintro _ ⟨v,hv,g,rfl⟩
  change _ ^ t.N = 1
  simp [conj_pow, h v hv]

theorem of_fills {b : AbsGal ℚ → s.A} (h : Fills s b) (inj : Injective s.k) :
    ∃ d, Needle s d := by
  let f := s.k (b 1) ∘ b
  have lc : IsLocallyConstant f := h.lc.comp _
  have cyc := Finale.cyclic t.good_cofinite f lc
    (fun _ hv _ _ hn g => (h.reads _ hv _ _ hn g).1)
  obtain ⟨d, ed⟩ := pressing f lc cyc
  have ev : d.Even := by
    rw [d.even_iff, ed]
    intro x
    simpa [f] using (h.mul x⁻¹ 1).trans (s.symm _ _)
  have e (x y) : d.F.proj x = d.F.proj y ↔ b x = b y := by
    rw [d.proj_eq, ed]
    simp only [f, comp_apply, h.mul]
    refine ⟨fun p => inj (funext fun z => ?_), fun p _ => congrArg _ p⟩
    obtain ⟨w,rfl⟩ := h.surj z
    rw [s.symm, s.symm (b y)]
    simpa using p w⁻¹
  choose r' hr using d.F.surjective_proj
  have hr' (x) : b (r' (d.F.proj x)) = b x := (e _ _).mp (hr _)
  let a : d.F.G ≃ s.A := Equiv.ofBijective (b ∘ r') ⟨
    fun x y p => by rw [← hr x, ← hr y, e]; exact p,
    fun z => by obtain ⟨x,rfl⟩ := h.surj z; exact ⟨_, hr' x⟩⟩
  have pair (x y) : d.pair x y = s.k (a x) (a y) := by
    obtain ⟨x,rfl⟩ := d.F.surjective_proj x
    obtain ⟨y,rfl⟩ := d.F.surjective_proj y
    change _ = s.k (b (r' _)) (b (r' _))
    rw [hr', hr', Disc.pair, ← map_inv, ← map_mul, ← Disc.play, ed]
    simp [f, h.mul]
  have dec (v) hv σ n hn : _ := h.reads v hv σ n hn 1
  simp only [one_mul, inv_one, mul_one] at dec
  refine ⟨d, ⟨a, fun x y => (pair x y).symm⟩, ev, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← d.pair_rows, ← card_via _ _ a a.surjective a a.surjective pair]
    exact s.small
  · refine exp_extend d fun v hv => ?_
    rw [← map_pow, ← map_pow, ← map_one d.F.proj, e]
    exact (dec _ hv _ t.N (by simp)).2 (.inr rfl)
  · intro v hv σ hs
    rw [← map_one d.F.proj, e]
    exact (dec _ hv _ 0 (by simp [hs])).2 (.inl rfl)
  · intro v hv
    funext n
    rw [Disc.sound, ← map_zpow, ed]
    exact (dec _ hv _ _ (by simp)).1

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
