module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.More

/-!
# Count filtration of the binary tensor algebra
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS.T

open CharTwo

variable {k : Type*} [Field k]
local notation "ℬ" => T k Bool
local notation "a" => X k false
local notation "b" => X k true
variable {P Q : T k Bool} {r q : ℕ}

def ca (w : List Bool) := w.count false
def cb (w : List Bool) := w.count true

@[simp] lemma ca_nil : ca [] = 0 := rfl
@[simp] lemma cb_nil : cb [] = 0 := rfl
@[simp] lemma ca_a (w) : ca (false::w) = ca w + 1 := by simp [ca]
@[simp] lemma ca_b (w) : ca (true::w) = ca w := by simp [ca]
@[simp] lemma cb_a (w) : cb (false::w) = cb w := by simp [cb]
@[simp] lemma cb_b (w) : cb (true::w) = cb w + 1 := by simp [cb]
@[simp] lemma ca_append (u v) : ca (u++v) = ca u + ca v := List.count_append
@[simp] lemma cb_append (u v) : cb (u++v) = cb u + cb v := List.count_append

lemma length_eq_counts (w) : w.length = ca w + cb w := by
  induction w with
  | nil => simp
  | cons i => cases i <;> simp [*] <;> omega

lemma cb_pure {w} (h : ca w = 0) : w = List.replicate (cb w) true := by
  induction w with
  | nil => rfl
  | cons i _ ih =>
    cases i <;> simp at h
    simpa [List.replicate_succ] using ih h

lemma ca_pure {w} (h : cb w = 0) : w = List.replicate (ca w) false := by
  induction w with
  | nil => rfl
  | cons i _ ih =>
    cases i <;> simp at h
    simpa [List.replicate_succ] using ih h

abbrev Count (r : ℕ) (P : ℬ) := On (fun w => ca w = r) P

abbrev Counts (r q : ℕ) (P : ℬ) := On (fun w => ca w = r ∧ cb w = q) P

lemma On.left {p p' : List Bool → Prop} (h : On p P) (i)
    (hp : ∀ w, p w → p' (i::w)) : On p' (X k i * P) :=
  On.mul (p := (· = [i])) (On.letter rfl) h (by rintro _ w rfl; exact hp w)

lemma On.right {p p' : List Bool → Prop} (h : On p P) (i)
    (hp : ∀ w, p w → p' (w ++ [i])) : On p' (P * X k i) :=
  On.mul (q := (· = [i])) h (On.letter rfl) (by rintro w _ hw rfl; exact hp w hw)

lemma Count.leftA (h : Count r P) : Count (r+1) (a * P) :=
  h.left _ (by simp)

lemma Count.leftB (h : Count r P) : Count r (b * P) :=
  h.left _ (by simp)

lemma Counts.ca' (h : Counts r q P) : Count r P := h.mono (fun _ => And.left)

def top (r : ℕ) : ℬ →ₗ[k] ℬ := part (fun w => ca w = r)

@[simp] lemma coeff_top (r) (P : ℬ) (w) :
    top r P w = if ca w = r then P w else 0 := coeff_part ..

lemma IsLie.top_degree (h : IsLie P) (r) : IsLie (top r P) :=
  h.project _ (fun _ _ e => by simp [ca, e.count_eq])

/-- Tracking the leading part for a given upper bound on the
a-count. -/
structure Tracks (r : ℕ) (P Q : ℬ) : Prop where
  count : Count r Q
  below : On (fun w => ca w < r) (P-Q)

namespace Tracks

lemma refl (h : Count r P) : Tracks r P P :=
  ⟨h, by rw [sub_self]; exact On.zero⟩

lemma low (h : On (fun w => ca w < r) P) : Tracks r P 0 :=
  ⟨On.zero, by simpa⟩

lemma bound (h : Tracks r P Q) : On (fun w => ca w ≤ r) P := by
  rw [← sub_add_cancel P Q]
  exact (h.below.mono (fun _ => le_of_lt)).add (h.count.mono (fun _ => le_of_eq))

lemma up (h : Tracks r P Q) (hlt : r < q) : Tracks q P 0 :=
  low (h.bound.mono (fun _ g => g.trans_lt hlt))

lemma project (h : Tracks r P Q) : top r P = Q := by
  rw [← sub_add_cancel P Q, map_add, top, h.count.part_eq,
    h.below.part_zero (fun _ => ne_of_lt), zero_add]

lemma of_bound (h : On (fun w => ca w ≤ r) P) :
    Tracks r P (top r P) :=
  ⟨on_part _ _, (((h.sub (h.part_on _)).and (on_sub_part _ _)).mono
    (fun _ g => lt_of_le_of_ne g.1 g.2))⟩

lemma lie (h : Tracks r P Q) (g : IsLie P) : IsLie Q := by
  rw [← h.project]
  exact g.top_degree _

lemma add {P' Q' : ℬ} (h : Tracks r P Q) (g : Tracks r P' Q') :
    Tracks r (P + P') (Q + Q') :=
  ⟨h.count.add g.count, by rw [add_sub_add_comm]; exact h.below.add g.below⟩

lemma smul (h : Tracks r P Q) (c : k) : Tracks r (c • P) (c • Q) :=
  ⟨h.count.smul _, by rw [← smul_sub]; exact h.below.smul _⟩

lemma word (w) : Tracks (ca w) (W k w) (W k w) := refl (On.word rfl)

lemma one : Tracks 0 (1 : ℬ) 1 := word []

lemma leftA (h : Tracks r P Q) : Tracks (r+1) (a*P) (a*Q) :=
  ⟨h.count.leftA, by rw [← mul_sub]; exact h.below.left _ (by simp)⟩

lemma leftB (h : Tracks r P Q) : Tracks r (b*P) (b*Q) :=
  ⟨h.count.leftB, by rw [← mul_sub]; exact h.below.left _ (by simp)⟩

lemma transform (h : Tracks r P Q) (f g : ℬ →ₗ[k] ℬ) (j : ℕ)
    (hx : ∀ w, Tracks (ca w + j) (f (W k w)) (g (W k w))) :
    Tracks (r+j) (f P) (g Q) := by
  rw [← h.project]
  have hp := h.bound
  clear h
  induction hp using On.induct with
  | word w hw =>
    rw [top, part_W]
    rcases hw.eq_or_lt with e|e
    · rw [ite_eq_left e, ← e]; exact hx w
    · rw [ite_eq_right e.ne,map_zero]
      exact (hx w).up (by omega)
  | zero => simp only [map_zero]; exact refl On.zero
  | add _ _ _ _ i j => simp only [map_add]; exact i.add j
  | smul _ _ _ i => simp only [map_smul]; exact i.smul _

end Tracks

/-! ## The two translations -/

def rho : ℬ →ₐ[k] ℬ := shift false
def sigma : ℬ →ₐ[k] ℬ := shift true

@[simp] lemma rho_a : rho a = a + 1 := by simp [rho]
@[simp] lemma rho_b : rho b = b := by simp [rho]
@[simp] lemma sigma_a : sigma a = a := by simp [sigma]
@[simp] lemma sigma_b : sigma b = b + 1 := by simp [sigma]

lemma rho_sigma (P : ℬ) : rho (sigma P) = sigma (rho P) :=
  agree_AB (rho.comp sigma) (sigma.comp rho) (by simp) (by simp) P

@[simp] lemma sigma_sigma [CharP k 2] (P : ℬ) : sigma (sigma P) = P :=
  agree_AB (sigma.comp sigma) (AlgHom.id _ _) (by simp) (by simp) P

lemma Count.sigma_map (h : Count r P) : Count r (sigma P) := by
  refine h.image sigma.toLinearMap (fun w hw => ?_)
  subst r
  clear h
  change Count _ (sigma _)
  induction w with
  | nil => rw [W_nil,map_one]; exact On.one rfl
  | cons i w ih =>
    rw [W_cons,map_mul]
    cases i
    · rw [sigma_a,ca_a]; exact ih.leftA
    · rw [sigma_b,add_mul,one_mul,ca_b]; exact ih.leftB.add ih

lemma Tracks.shear (h : Tracks r P Q) :
    Tracks r (assign (a+b) (b+1) P) (sigma Q) := by
  refine h.transform (assign (a+b) (b+1)).toLinearMap sigma.toLinearMap 0 (fun w => ?_)
  change Tracks (ca w) (assign _ _ _) (sigma _)
  induction w with
  | nil => rw [W_nil,map_one,map_one]; exact Tracks.one
  | cons i w ih =>
    rw [W_cons,map_mul,map_mul]
    cases i
    · rw [ca_a, assign_A,sigma_a,add_mul]
      simpa using ih.leftA.add (ih.leftB.up (by omega))
    · rw [ca_b,assign_B,sigma_b,add_mul,add_mul,one_mul,one_mul]
      exact ih.leftB.add ih

lemma commutes_top (f : ℬ →ₗ[k] ℬ) (hf : ∀ r P, Count r P → Count r (f P))
    (r P) : top r (f P) = f (top r P) := by
  induction P using induct with
  | word w =>
    unfold top
    have h := hf (ca w) _ (On.word (w := w) rfl)
    rw [part_W]
    split
    · subst r; exact h.part_eq
    · rw [map_zero]
      exact h.part_zero (by intros; grind)
  | _ => simp [*]

lemma split_first (P : ℬ) :
    P [] • 1 + a * res false P + b * res true P = P := by
  ext w
  rcases w with _ | ⟨(_|_),w⟩ <;> simp

lemma mono_word {w} (h : On (· = w) P) : ∃ c : k, P = c • W k w := by
  use P w
  ext v
  by_cases e : w = v
  · simp [e]
  · simp [e,h.off (Ne.symm e)]

lemma Counts.onlyA (h : Counts r 0 P) : ∃ c : k, P = c • a^r := by
  rw [← W_replicate]
  exact mono_word (h.mono (by rintro w ⟨rfl,e⟩; exact ca_pure e))

lemma Counts.onlyB (h : Counts 0 q P) : ∃ c : k, P = c • b^q := by
  rw [← W_replicate]
  exact mono_word (h.mono (by rintro w ⟨e,rfl⟩; exact cb_pure e))

end OAI.NumberTheory.Transcendence.MixedTate.EDS.T
