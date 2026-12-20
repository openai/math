module
public import OAI.NumberTheory.RankCircuits.XL.Auto.SymH

/-! Finite localization preserving good predicates. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

namespace Purify

variable {p : Primes} (t : Primes → ℤ_[p])
variable {L : Level} {ι : Type} {q : Primes}

local notation "X" => Symb (Divs p)

def cut (q : Primes) (n : ℕ) (x : X) : X := x - (deviation p t q ^ n) x

def D (q : Primes) : Module.End ℤ_[p] X := deviation p t q

theorem Dcomm (q r : Primes) : Commute (D t q) (D t r) := by
  refine LinearMap.ext fun x => ?_
  change D t q (D t r x) = D t r (D t q x)
  simp only [D, deviation_apply, Hec_sub, Hec_smul, smul_sub]
  rw [Hec_comm, smul_comm (t q) (t r)]
  abel

theorem nil_cut (q r : Primes) (x : X) (n : ℕ) (hx : nilAt p t r x) :
    nilAt p t r (cut t q n x) := by
  obtain ⟨m,h⟩ := hx
  refine ⟨m, ?_⟩
  change (D t r ^ m) (x - (D t q ^ n) x) = _
  change (D t r ^ m) x = 0 at h
  rw [map_sub, ← Module.End.mul_apply, ((Dcomm t r q).pow_pow m n).eq, Module.End.mul_apply,
    h, map_zero, sub_self]

theorem finite_localize (good : (ι → X) → Prop) (hg : ∃ x, good x)
    (hf : {x | good x}.Finite)
    (hc : ∀ᶠ q in cofinite, ∀ x, good x → ∀ n, 0 < n → good (fun i => cut t q n (x i))) :
    ∃ x, good x ∧ ∀ i, Localized p t (x i) := by
  obtain ⟨x,hx,mx⟩ := hf.exists_maximalFor (fun x => {q | ∀ i, nilAt p t q (x i)}) _ hg
  refine ⟨x,hx, fun i => ?_⟩
  filter_upwards [hc] with q hq
  let seq (n : ℕ) : {x // good x} := ⟨_, hq x hx (n+1) (Nat.succ_pos _)⟩
  have : Finite {x // good x} := hf
  obtain ⟨a,b,hab,e⟩ : ∃ a b, a < b ∧ seq a = seq b := by
    obtain ⟨a,b,h,e⟩ := Finite.exists_ne_map_eq_of_infinite seq
    rcases h.lt_or_gt with h|h
    · exact ⟨_,_,h,e⟩
    · exact ⟨_,_,h,e.symm⟩
  specialize mx (hq x hx (b-a) (Nat.sub_pos_of_lt hab))
    (fun r h j => nil_cut t q r (x j) _ (h j))
  refine mx (a := q) (fun j => ⟨a+1, ?_⟩) i
  have e' : cut t q (a+1) (x j) = cut t q (b+1) (x j) := congrFun (congrArg Subtype.val e) j
  rw [cut, cut, sub_right_inj] at e'
  change (deviation p t q ^ (a+1)) (cut t q (b-a) (x j)) = _
  rw [cut, map_sub, ← Module.End.mul_apply, ← pow_add, show a+1+(b-a)=b+1 by omega, e', sub_self]

/-- Finiteness input. -/
def Small (p : Primes) (L : Level) : Prop :=
  (∀ x : Symb (Divs p), Fixed L x → ∃ n : ℕ, p.val^n • x = 0) ∧
    ∀ n : ℕ, Set.Finite {x : Symb (Divs p) | Fixed L x ∧ p.val^n • x = 0}

theorem localize [Finite ι] (hs : Small p L) (good : (ι → X) → Prop) (hg : ∃ x, good x)
    (hl : ∀ x, good x → ∀ i, Fixed L (x i))
    (hc : ∀ᶠ q in cofinite, ∀ x, good x → ∀ n, 0 < n → good (fun i => cut t q n (x i))) :
    ∃ x, good x ∧ ∀ i, Localized p t (x i) := by
  obtain ⟨x,hx⟩ := hg
  choose m hm using fun i => hs.1 _ (hl _ hx i)
  suffices ∃ x, (good x ∧ ∀ i, p.val ^ m i • x i = 0) ∧ ∀ i, Localized p t (x i) from
    this.imp fun _ h => ⟨h.1.1,h.2⟩
  refine finite_localize t (fun x => good x ∧ _) ⟨x,hx,hm⟩ ?_ ?_
  · exact (Set.Finite.pi (fun i => hs.2 (m i))).subset fun x h i _ => ⟨hl x h.1 i, h.2 i⟩
  · filter_upwards [hc] with q h y hy n hn
    refine ⟨h y hy.1 n hn, fun i => ?_⟩
    dsimp [cut]
    rw [smul_sub, ← map_nsmul, hy.2, map_zero, sub_self]

end Purify
end OAI.NumberTheory.RankCircuits.XL.Classic
