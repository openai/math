module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Uniform

/-!
A single amplified level and its spectral witness.
-/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {a : Anchor p}
variable {wheel : Kq p →* End ℤ_[p] H} {tr : GQ → End ℤ_[p] H}
variable {M : Submodule ℤ_[p] H}

variable {S R U : Finset Primes} {thin : Option Primes}
variable {V : Finset Primes → Submodule ℤ_[p] H}
variable {loss : Primes → ℕ → ℕ} {n h : ℕ} {Q : Finset Primes}

/-- A high-entropy module at one stage. `B` a bound for the socle;
`L` an entropy target; `r` dimension minus one. `t` nilpotence cost. -/
structure Garden (tr : GQ → End ℤ_[p] H) (s : Finset (Packet a)) (X : Submodule ℤ_[p] H)
    (B L r t : ℕ) : Prop where
  fin : Finite X
  held : Holds tr X
  support : ∀ x ∈ X, Supported tr s x
  tiny : Tiny (X ⊓ gray a tr : Submodule ℤ_[p] H) B
  big : p.val ^ (L * (t+1)^r) < Nat.card X
  nil : ∀ l : List (Script p), t ≤ l.length →
    (∀ f ∈ l, muted a f) → ∀ x ∈ X, play tr l.prod x = 0

namespace Season
variable (π : Season a S R wheel tr V loss n Q)

abbrev ops := gust wheel π.J

def level (U : Finset Primes) : Option Primes → Submodule ℤ_[p] H
  | none => π.W U
  | some q => π.T q U

theorem facts (hu : U ⊆ R) (ht : ∀ q, thin = some q → q ∈ U) :
    Layer a S R wheel tr n π.J U thin (π.level U thin) ∧ π.level U thin ≤ π.W U := by
  cases thin with
  | none => exact ⟨π.main hu, le_rfl⟩
  | some q => exact ⟨π.thin hu (ht q rfl), π.sub hu (ht q rfl)⟩

/-- `δ` visible at this station by a vector of depth d; interpolation must
work on any larger sample. -/
def On (U : Finset Primes) (thin : Option Primes) (δ : Packet a → QL p) (d : ℕ) : Prop :=
  ∀ s : Finset (Packet a),
    ∃ f, (∀ Z ∈ s, page Z f = δ Z) ∧
      ∃ x ∈ π.level U thin, Cool π.ops d x ∧ play tr f x ≠ 0

private theorem depth_choice (h d C L : ℕ) :
    ∃ T k, T = d + (h+4) * k ∧
      (L * (C*T + 1)^(h+2)) * T < k^(h+4) := by
  let a := d+(h+4)
  let b := C*a+1
  let k := L * b^(h+2) * a + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  let T := d + (h+4) * k
  have ha : T ≤ a * k := by
    dsimp only [a]; rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hk) _
  have hb : C*T + 1 ≤ b*k := by
    dsimp only [b]
    rw [add_mul, mul_assoc, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ha) hk
  refine ⟨T, k, rfl, lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)) ha) ?_⟩
  calc
    _ = (L * b^(h+2) * a) * k^(h+3) := by rw [mul_pow, pow_succ k (h+2)]; ac_rfl
    _ < k * k^(h+3) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hk _)
    _ = _ := (pow_succ' ..).symm

/-- Uniform choice of depth gives high entropy and a small crown when visible. -/
theorem harvest [Gear] (sp : Spring a S R wheel tr V)
    (hu : U ⊆ R) (ht : ∀ q, thin = some q → q ∈ U)
    {b : End ℤ_[p] H} {c F G : ℕ} (pr : Primer a wheel tr (V U) b c F G)
    (h d L : ℕ) :
    ∃ T, ∀ ⦃n Q⦄ (π : Season a S R wheel tr V loss n Q)
      (δ : Packet a → QL p),
      T ≤ n → Q.card = h → (∀ q ∈ Q, a.bar.Ur q) → π.On U thin δ d →
      ∃ t s X,
        Garden tr s X (Control.coreBill G h) L (h + 2) t ∧
        (∀ Z ∈ s, Allowed S R Q U thin Z ∧ δ Z ≠ 0) ∧
        X ≤ (π.level U thin ⊓ chill π.ops T) ⊓ b.ker := by
  classical
  let C := Control.headBill F h
  obtain ⟨T, k, hT, hk⟩ := depth_choice h d C L
  refine ⟨T, ?_⟩
  intro n Q π δ hn size ur on
  let M := π.level U thin
  obtain ⟨lay, sub⟩ := π.facts hu ht
  have head : Tiny (M ⊓ chill π.ops 1 : Submodule ℤ_[p] H) C := by
    dsimp only [C]
    rw [← size]
    exact ((π.control hu).head pr).of_le (inf_le_inf_right _ sub)
  have hD : Holds π.ops M := holds_gust lay.holds_wheel lay.holds_diam
  let Mt := M ⊓ chill π.ops T
  have fin : Finite Mt := Tiny.finite_depth hD head.1 T
  -- Joint spectral witness, then amplify a marker.
  let := Fintype.ofFinite Mt
  choose samples ok supports using fun x : Mt => lay.spectral x.val x.property.1
  let s := Finset.univ.biUnion samples
  have sup (x) (hx : x ∈ Mt) : Supported tr s x :=
    (supports ⟨x, hx⟩).mono (fun _ h => Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, h⟩)
  obtain ⟨f, hf, x, hx, cd, hne⟩ := on s
  have comm (g i) : Commute (tr g) (π.ops i) :=
    commute_gust (fun k => (sp.wheel_tr k g).symm) (fun j => (π.comm_tr j g).symm) i
  have cf (i) : Commute (play tr f) (π.ops i) :=
    (comm_play (fun g => (comm g i).symm) f).symm
  have amp := Gear.amplify a.three_le sp.spin π.diamonds hD lay.sail cf hx cd hne k
  rw [Fintype.card_coe, size, ← hT] at amp
  let Y := Mt.map (play tr f)
  have mth : Holds tr Mt :=
    fun g _ hx => ⟨lay.holds_tr g hx.1, (mem_chill.mp hx.2).map (comm g)⟩
  have ys : Y ≤ Mt := Submodule.map_le_iff_le_comap.mpr (holds_play mth f)
  let X := Y ⊓ b.ker
  have xs : X ≤ Mt := inf_le_left.trans ys
  have fx : Finite X := ((Tiny.of_fin fin).of_le xs).1
  have roll : Rolls π.ops b := pr.roll.rolls.gusts
  -- Divide out one dimension. Uniform finite-stage growth.
  have big : p.val ^ (L * (C*T+1)^(h+2)) < Nat.card X := by
    have by_ (y) (hy : y ∈ Y) : b y ∈ Y := by
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨_, roll.holds (hD.inf holds_chill) hz, DFunLike.congr_fun (roll.commutes cf).eq z⟩
    have sizeY := (Tiny.of_fin fx).slope b by_ (fun _ hy hb => ⟨hy, hb⟩)
      (fun _ _ hc => roll.down hc) T
    obtain ⟨ss, hss, mem⟩ := amp hn
    have hss' : (ss : Set H) ⊆ (Y ⊓ chill π.ops T : Submodule ℤ_[p] H) := by
      intro y hy
      obtain ⟨z, hz, hc, rfl⟩ := mem y hy
      exact ⟨⟨z, ⟨hz, hc⟩, rfl⟩, hc.map cf⟩
    have sb : Tiny ss (Nat.card X ^ T) := sizeY.pull (Set.inclusion hss') (Set.inclusion_injective _)
    have sble := sb.2
    rw [Nat.card_eq_finsetCard] at sble
    by_contra! hbad
    have := hss.trans (sble.trans (Nat.pow_le_pow_left hbad T))
    rw [← pow_mul] at this
    exact (pow_lt_pow_right₀ p.property.one_lt hk).not_ge this
  refine ⟨C*T, s.filter (fun Z => δ Z ≠ 0), X, ⟨fx, ?_, ?_, ?_, big, ?_⟩, ?_,
    fun _ hz => ⟨xs hz, hz.2⟩⟩
  · intro g z hz
    refine ⟨?_, Control.carry pr (fun k => (sp.wheel_tr k g).symm) hz.2⟩
    obtain ⟨w, hw, rfl⟩ := hz.1
    exact ⟨_, mth g hw, DFunLike.congr_fun (comm_play (sp.pair g) f).eq.symm w⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := hz.1
    exact (sup w hw).mask f fun Z hZ hv => Finset.mem_filter.mpr ⟨hZ, hf Z hZ ▸ hv⟩
  · rw [← size]
    exact ((π.control hu).core pr π.diamonds π.comm_tr
      (π.main hu).holds_diam ur).of_le (fun _ hz => ⟨sub (xs hz.1).1, hz.2, hz.1.2⟩)
  · intro l len hm z hz
    refine play_kill head.1 head.2 hD lay.holds_tr (fun i g => (comm g i).symm)
      ?_ T (xs hz).1 (xs hz).2 l len hm
    intro w hw
    obtain ⟨s, _, h⟩ := lay.spectral w hw
    exact ⟨s, h⟩
  · intro Z hz
    obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hz
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hs
    exact ⟨ok x Z hx, hd⟩

end Season
end
end OAI.NumberTheory.RankCircuits.XL.Patch
