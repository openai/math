module

public import OAI.NumberTheory.RankCircuits.Frost.Ceiling
public import OAI.NumberTheory.RankCircuits.Frost.Shard
public import OAI.NumberTheory.RankCircuits.Rectangle.Capacity

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open DeskTheory
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β A B : Type}

open Real Square NumberField Module
open Flow (Deck)

variable {L : Type} {k : Kit K}

abbrev Rod (K : Type) [Field K] [NumberField K] (L : Type) := L → 𝓞 K

def Fits (k : Kit K) (w : ℝ) (a : Rod K L) : Prop :=
  ∀ i, |(k.coord L a i : ℝ)| ≤ exp w

def Bounds (k : Kit K) (u v : ℝ) (a : Rod K L × Rod K L) : Prop :=
  Fits k u a.1 ∧ Fits k v a.2

variable {u v d : ℝ}

lemma fits_sum {J : Type} [Fintype J] (hd : Fintype.card J ≤ exp d)
    {a : J → Rod K L} (h : ∀ j, Fits k u (a j)) :
    Fits k (u+d) (∑ j, a j) := by
  intro i
  rw [_root_.map_sum, Finset.sum_apply, Int.cast_sum, add_comm, exp_add]
  calc
    _ ≤ ∑ _j : J, exp u := (Finset.abs_sum_le_sum_abs ..).trans
      (Finset.sum_le_sum fun j _ => h j i)
    _ = Fintype.card J * exp u := by simp
    _ ≤ _ := by gcongr

variable [Fintype L] [Grading P]

local notation "D" => (finrank ℚ K : ℝ)
local notation "C" => (D * Nat.card L)

lemma trim_cap {f : α → Rod K L} (h : Trim k u f) (hu : 0 ≤ u) (x : Desk P α) :
    x.H f ≤ C * (u+2) := by
  have hs : Tin.Small (k.coord L).toAddMonoidHom (exp u) (Deck.mk x.ctx 0 f) := by
    intro a m
    obtain ⟨_,rfl⟩ := m
    apply h
  have t := hs.ent_le hu (k.coord L).injective
  rw [Deck.ent_mk] at t
  apply t.trans_eq
  simp [Arch, Embeddings.card,mul_comm]

def cap (n : ℕ) (s : Stamp) (b u v over : ℝ) :=
  u+2 + (max 0 (v - n * (s.t*s.ell)) + slush n b 1 v over)

variable [PrismAPI] [IsGalois ℚ K] [Harvest P] {n : ℕ} {s : Stamp}
  {a : Gal(K/ℚ) → Matrix L L K} {b : ℝ}

lemma cap_inj (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : s.t ≤ b) (x : Desk P α)
    {f : α → Rod K L × Rod K L} (inj : Function.Injective f)
    (bound : ∀ i, Bounds k u v (f i)) (tag : (dyeMask P n s a).check x f) :
    x.e ≤ C * cap n s b u v k.surcharge := by
  let r := x.reveal (Prod.fst ∘ f)
  have tag' := (dyeMask P n s a).carry tag (r.kernel.carry.comp f)
  have tagged := (dyeMask_vanish (v := Prod.snd ∘ f) r.kernel.vanish).mp tag'
  have l : r.k.e ≤ r.k.H (Prod.snd ∘ f) := by
    rw [← r.k.H_inj inj, ← zero_add (r.k.H (Prod.snd ∘ f)), ← r.kernel.trivial]
    exact r.k.ctx.ent_pair_le _ _
  rw [cap,mul_add,show x.e = x.H (Prod.fst ∘ f) + r.k.e by rw [r.kernel.e]; ring]
  refine add_le_add (trim_cap (k := k) (fun i => (bound i).1) hu x) (l.trans ?_)
  simpa using ceiling (k := k) (f := Prod.snd ∘ f) (fun _ : Unit => s) n r.k
    (fun _ _ ne => (ne rfl).elim) (fun _ => hb) hv (fun i => (bound i).2) (fun _ => tagged)

lemma masked_cap (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : s.t ≤ b) (x : Desk P α)
    {f : α → Rod K L × Rod K L} (bound : ∀ i, Bounds k u v (f i))
    (tag : (dyeMask P n s a).check x f) :
    x.H f ≤ C * cap n s b u v k.surcharge := by
  obtain ⟨y,h⟩ := Grading.image x f
  rw [← h.e]
  apply cap_inj hu hv hb _ Subtype.val_injective _ ((dyeMask ..).carry tag h.carry)
  rintro ⟨_,i,rfl⟩
  exact bound i

lemma coat (hu : 0 ≤ u+d) (hv : 0 ≤ v+d) (hb : s.t ≤ b)
    {M : ℕ} (hd : (M : ℝ) + 1 ≤ exp d) :
    Envelope (dyeMask P n s a) (Bounds k u v) M
      (C * cap n s b (u+d) (v+d) k.surcharge) := by
  intro J _ h α x f tag bound
  refine masked_cap hu hv hb x ?_ ((dyeMask ..).sum _ _ tag)
  intro i
  rw [Finset.sum_apply]
  have hj : Fintype.card J ≤ exp d := le_trans (by exact_mod_cast h) hd
  constructor
  · rw [Prod.fst_sum]
    exact fits_sum hj (fun j => (bound j i).1)
  · rw [Prod.snd_sum]
    exact fits_sum hj (fun j => (bound j i).2)

end OAI.NumberTheory.RankCircuits.Frost
