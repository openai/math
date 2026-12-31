module

public import OAI.NumberTheory.Langlands.Route
public import OAI.Combinatorics.Langlands.GapSup
public import OAI.NumberTheory.Langlands.RankedInterval

/-!
# Accounting units of the upper estimate

At stage `i`, only remaining axes distinguish labels; each contributes
a K-factor in mass units. `dust` denotes a negligible error (even
relative to the exponentially small ranks); `fee` denotes a
per-leaf error affordable in the budget.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper

open Finset Real

section
variable (g n : ℕ)

def dust := tailBase g n * exp (-((B n : ℝ)^2))

def fee := tailBase g n / T g n * √(tolerance n)

def rest (g i : ℕ) : Finset (Ax g) := {j | i ≤ j.val}

/-- Leaves indexing all needed spikes at stage i. -/
abbrev Leaf (i : ℕ) := ((j : rest g i) → Lab g n j.val) × Win g n

def count (i : ℕ) : ℝ := Fintype.card (Leaf g n i)

theorem count_nn (i : ℕ) : 0 ≤ count g n i := Nat.cast_nonneg _

end

variable {g n : ℕ}

def amount (p : Cfg g n) (i : ℕ) :=
  pScan g n 0 * ∏ j ∈ rest g i, p.K j

theorem amount_root (p : Cfg g n) : amount p 0 = p.mass := by simp [amount,rest,Cfg.mass]

theorem amount_end (p : Cfg g n) : amount p (g+1) = pScan g n 0 := by
  have eq : rest g (g+1) = ∅ := by ext j; simp [rest]; have := j.isLt; omega
  simp [amount,eq]

theorem amount_step (p : Cfg g n) (i : Ax g) :
    amount p i.val = p.K i * amount p (i.val+1) := by
  have eq : rest g i.val = insert i (rest g (i.val+1)) := by
    ext j; simp [rest,Fin.ext_iff]; omega
  rw [amount,eq,prod_insert (by simp [rest]),mul_left_comm,amount]

theorem high_mono : Monotone (high g n) := by
  intro z y h
  unfold high
  gcongr

theorem high_shift {p : Cfg g n} (hc : 0 < p.c) (i : Ax g) (a b : ℝ) :
    p.v i * (high g n b - high g n a) = (b-a) / p.K i := by
  unfold high Cfg.K
  have t := T_pos g n
  have v := p.v_pos hc i
  field_simp
  ring

variable {i : ℕ}

def label (r : Leaf g n i) : Labels g n := fun j =>
  if h : j ∈ rest g i then r.1 ⟨j,h⟩ else default

variable {L S : Type} [CompleteLattice L] [CompleteLattice S] [Ranked L]
  (H : Score L → Score S) {p : Cfg g n} {x : Tray g n L}

/-- Spike level. -/
def level (g n : ℕ) (H : Score L → Score S) (Y : Score L) (z : ℝ) :=
  (H Y).ge (high g n z)

omit [Ranked L] in
theorem in_region (x : Tray g n L) (l s z) :
    level g n H (x.proxy l s) z ≤ x.region H z := le_iSup₂_of_le l s le_rfl

omit [Ranked L] in
theorem anti_region (x : Tray g n L) : Antitone (x.region H) :=
  fun _ _ h => iSup_mono (fun _ => iSup_mono (fun _ => Score.ge_antitone _ (high_mono h)))

omit [Ranked L] in
theorem pool_sup
    (f : Labels g n → Win g n → Score L)
    (dep : ∀ l l' : Labels g n, (∀ j : Ax g, i ≤ j.val → l j = l' j) → f l = f l')
    (z : ℝ) :
    pool g n H f z = univ.sup
      (fun r : Leaf g n i => level g n H (f (label r) r.2) z) := by
  apply le_antisymm
  · refine iSup₂_le (fun l s => ?_)
    let r : Leaf g n i := (fun j => l j, s)
    have eq : f (label r) = f l :=
      dep _ _ (fun j hj => dite_eq_left (by simpa [rest]))
    rw [← eq]
    exact le_sup_of_le (mem_univ r) le_rfl
  · exact Finset.sup_le (fun r _ => le_iSup₂_of_le (label r) r.2 le_rfl)

theorem region_sup (ok : x.OK p i) (z : ℝ) :
    x.region H z = univ.sup
      (fun r : Leaf g n i => level g n H (x.proxy (label r) r.2) z) :=
  pool_sup H _ (fun l l' h => (ok.depends l l' h).2) z

theorem exact_sup (ok : x.OK p i) (z : ℝ) :
    x.exact H z = univ.sup
      (fun r : Leaf g n i => level g n H (x.spike (label r) r.2) z) :=
  pool_sup H _ (fun l l' h => (ok.depends l l' h).1) z

end OAI.NumberTheory.Langlands.Search.Upper
end
end

/-!
## Estimate interfaces for the upper bound

The estimates are pointwise and uniform at good parameters (`sharp`,
`clear`), with the latter conditions obtained eventually in the setup.
None depend on any routing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper

open Finset Filter

variable {g n : ℕ}

structure Sharp (p : Cfg g n) (η : ℝ) : Prop where
  c : 0 < p.c
  t_pos : 0 < tolerance n
  tiny : tolerance n ≤ 1/10
  tiny' : tolerance n ≤ η
  v (i) : p.v i ≤ 1
  steep (i) : 1 ≤ p.K i * tolerance n
  pos (i) : 0 < amount p i
  cheap : tailBase g n ^ 2 ≤ dust g n
  cheap_many : (T g n : ℝ) * tailBase g n ^ 2 ≤ dust g n
  cheap_scaled : tailBase g n ^ 2 * p.Λ ≤ dust g n
  small : dust g n ≤ fee g n
  tiny_dust (i) : p.K i * dust g n ≤ fee g n
  afford (i) : (count g n i + 1) * fee g n ≤ η * amount p i

theorem Sharp.dust_nn {p : Cfg g n} {η} (sh : Sharp p η) :
    0 ≤ dust g n := (sq_nonneg _).trans sh.cheap

theorem Sharp.fee_nn {p : Cfg g n} {η} (sh : Sharp p η) :
    0 ≤ fee g n := sh.dust_nn.trans sh.small

variable {L S : Type} [CompleteLattice L] [Ranked L]
  [CompleteLattice S] [Ranked S]

/-- Estimates for one spike Y with its proxy Y'. -/
structure LeafView (p : Cfg g n) (z δ : ℝ) (H : Score L → Score S)
    (Y Y' : Score L) : Prop where
  close : rdist (level g n H Y z) (level g n H Y' z) ≤ fee g n
  small : tolerance n * rk (level g n H Y' z) ≤ fee g n
  budget {h : S → EReal} {M : ℝ} (pos : 0 < M)
      (up : Budgeted H h p.Λ Y' (p.m * M * (1 + tolerance n))) :
    h (level g n H Y' z) ≤ ↑(M * (rk (level g n H Y' z) + fee g n))
  down :
    gap (level g n H Y' z) (level g n H Y (z-δ)) ≤ dust g n
  near {f} (hf : Near p f Y) :
    gap (level g n H f (z+δ)) (level g n H Y' z) ≤ dust g n
  low {f} (hf : Score.InRange f 0 1) :
    gap (level g n H Y' z) ((H f).ge (predict p f Y - tolerance n)) ≤ dust g n
  /-- Proxy levels of a reserve miss this spike level as well. -/
  reserve (R : Finset (Score L)) (sz : #R ≤ T g n) (grid : gridTogether Y R)
      (F : R → Score L)
      (range : ∀ i : R, i.val.InRange 0 1)
      (lo : ∀ i : R, predict p i.val Y ≤ tolerance n)
      (proxy : ∀ i : R, Proxy g n i.val (F i)) :
    rk ((univ.sup (fun i => (H (F i)).ge (3*tolerance n))) ⊓ level g n H Y' z) ≤ dust g n

/-- Whole-region controls on a fixed range [a,b], with slack δ>0. -/
structure RegionView [CutOK S] (g n : ℕ) (δ a b : ℝ) (H : Score L → Score S)
    (u : S) : Prop where
  order {f k : Score L} (hf : f.InRange a b) (hk : k.InRange a b)
      (split : Split f) (h : f ≤ k) (t : ℝ) :
    gap (u ⊓ (H f).ge t) ((H k).ge (t-δ)) ≤ dust g n
  lo {f : Score L} (hf : f.InRange a b) :
    gap u ((H f).ge (a-δ)) ≤ dust g n
  lower_tail {f : Score L} (hf : f.InRange a b) :
    (∫ y, max (a-y) 0 ^ 2 ∂((H f).slice (bot_le : ⊥ ≤ u)).law) ≤
      δ * rk u + dust g n
  upper_tail {f : Score L} (hf : f.InRange a b) (split : Split f) :
    (∫ y, max (y-b) 0 ^ 2 ∂((H f).slice (bot_le : ⊥ ≤ u)).law) ≤
      δ * rk u + dust g n

structure Clear (p : Cfg g n) (z δ : ℝ) (H : Score L → Score S) : Prop where
  bound : high g n z ∈ Set.Icc 0 1
  leaf {Y Y'} : IsSpike p Y → Proxy g n Y Y' → LeafView p z δ H Y Y'
  blur {f f' : Score L} (hf : f.InRange 0 1) (close : Proxy g n f f')
      {a b : ℝ} (h : a + tolerance n ≤ b) :
    gap ((H f).ge b) ((H f').ge a) ≤ dust g n ∧
      gap ((H f').ge b) ((H f).ge a) ≤ dust g n

/-- Estimates available eventually. -/
class Estimates : Prop where
  sharp {I : Type} (d : Setup I) {η : ℝ} (h : 0 < η) :
    ∀ᶠ w in d.W.f, Sharp (d.cfg w) η
  band {I : Type} (d : Setup I) :
    ∃ k : ℕ, ∀ᶠ w in d.W.f,
      2 * tailBase d.g (d.n w.2) ≤ (d.cfg w).mass ∧
      2 * (d.cfg w).mass ≤ (N (d.n w.2) : ℝ)^k * tailBase d.g (d.n w.2)
  clear {I : Type} (d : Setup I) (z : ℝ) {δ : ℝ} (hp : 0 < δ) :
    ∀ᶠ w in d.W.f,
      ∀ {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
        [CompleteLattice S] [Ranked S] [CutOK S] (H : Score L → Score S),
        IsGLift (d.cfg w).Λ H → Clear (d.cfg w) z δ H
  region {I : Type} (d : Setup I) (z a b : ℝ) {δ : ℝ} (hp : 0 < δ) :
    ∀ᶠ w in d.W.f,
      ∀ {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
        [CompleteLattice S] [Ranked S] [CutOK S] (H : Score L → Score S),
        IsGLift (d.cfg w).Λ H →
        ∀ i x, Tray.OK (d.cfg w) i x → RegionView d.g (d.n w.2) δ a b H (x.region H z)

end OAI.NumberTheory.Langlands.Search.Upper
