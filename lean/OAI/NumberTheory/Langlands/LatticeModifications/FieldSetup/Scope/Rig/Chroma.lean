module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Octave
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chart

/-!
# Tuning coordinates around chromatic (full turning) tags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Tori LatticeModifications.Escape Bands _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)
open Classical
open TurnPlan

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (a : l.Rig)

/-- The limit tags at which turns will be chosen. -/
structure Chroma where
  z : S.Timbre p
  β : StringTag p
  τ : unitBall (K₀ p)
  lit : (a.cue z).Lit a.active β
  τnorm : ‖τ‖ = (p.val : ℝ)⁻¹
  βeq : β.α = p.val - WittVector.teichmuller p τ
  big : S.Strong p

/-- Axis basis conversion on the whole chart including the auxiliary directions. -/
def tinct {A : Type} [CommRing A] (φ : WI p →+* A) (x : a.Key → A) : a.Key → A :=
  a.keying (fun i => l.gear (φ.comp (noteK p)) (fun k => x (.inl ⟨i,k⟩))) (a.aux x)

variable {A B : Type} [CommRing A] [CommRing B] (φ : WI p →+* A)

lemma leg_tinct (x i) : a.leg (a.tinct φ x) i =
    l.gear (φ.comp (noteK p)) (fun k => x (.inl ⟨i,k⟩)) := rfl

lemma aux_tinct (x j) : a.aux (a.tinct φ x) j = a.aux x j := rfl

lemma map_tinct (f : A →+* B) (x) :
    f ∘ a.tinct φ x = a.tinct (f.comp φ) (f ∘ x) := by
  funext k
  match k with
  | .inl ⟨i,r,e⟩ =>
    exact congrFun (congrFun (l.map_gear (φ.comp (noteK p)) f
      (fun k => x (.inl ⟨i,k⟩))) r) e
  | .inr _ => rfl

lemma tinct_add (x y) : a.tinct φ (x+y) = a.tinct φ x + a.tinct φ y := by
  funext k
  match k with
  | .inl ⟨i,r,e⟩ =>
    exact congrFun (congrFun (l.gear_add (φ.comp (noteK p))
      (fun k => x (.inl ⟨i,k⟩)) (fun k => y (.inl ⟨i,k⟩))) r) e
  | .inr _ => rfl

lemma tinct_zero : a.tinct φ 0 = 0 := by simpa using a.tinct_add φ 0 0

variable {a}

lemma tinct_mem {x : a.Key → A} {I : Ideal A} (h : ∀ k, x k ∈ I) :
    ∀ k, a.tinct φ x k ∈ I
  | .inl ⟨i,r,e⟩ =>
    l.gear_mem (φ.comp (noteK p)) I (fun k : Cog S i => h (.inl ⟨i,k⟩)) r e
  | .inr j => h (.inr j)

lemma tinct_congr {x y : a.Key → A} {I : Ideal A} (h : ∀ k, x k - y k ∈ I) :
    ∀ k, a.tinct φ x k - a.tinct φ y k ∈ I
  | .inl ⟨i,r,e⟩ =>
    l.gear_congr (φ.comp (noteK p)) I (fun k => h (.inl ⟨i,k⟩)) r e
  | .inr j => h (.inr j)

lemma tinct_onto {x : a.Key → A} {I : Ideal A} (h : ∀ k, x k ∈ I) :
    ∃ y, a.tinct φ y = x ∧ ∀ k, y k ∈ I := by
  choose y e g using fun i => l.gear_onto (φ.comp (noteK p)) (a.leg x i)
  refine ⟨a.keying (fun i r s => y i (r,s)) (a.aux x),?_,?_⟩
  · funext k
    match k with
    | .inl ⟨i,r,s⟩ => exact congrFun (congrFun (e i) r) s
    | .inr _ => rfl
  · rintro (⟨i,k⟩|j)
    · exact g i I (fun r s => h (.inl ⟨i,r,s⟩)) k
    · exact h (.inr j)

variable (a)

/-- Permitted auxiliary translations, integer parameters in p units. -/
abbrev Bend := a.Reed → ℤ

def bent (b : a.Bend) : Stave S.aux ℤ :=
  fun j => (a.astep j).upper fun r => p.val * b ⟨j,r⟩

lemma bent_zero : a.bent 0 = 1 := by
  funext j
  simp only [bent,Pi.zero_apply,mul_zero]
  exact (a.astep j).upper_zero

abbrev paint := a.tinct (RingHom.id (WI p))

def color (z) (b : a.Bend) (x : a.Key → WI p) : a.String z :=
  a.seed z (a.bent b) (a.paint x)

lemma color_zero (z b) : a.color z b 0 = a.cm (a.bent b) z := by
  rw [color,paint,tinct_zero,seed_zero]

variable {a} {z z' : S.Timbre p} {x y : a.Key → WI p} {t : ℝ}

lemma Soft.paint (hx : a.Soft x) : a.Soft (a.paint x) := by
  obtain ⟨_,h,g⟩ := hx
  exact ⟨_,h,tinct_mem _ g⟩

lemma Soft.color (hx : a.Soft x) (hz : TagSynch t z z') (b) :
    Synch t (a.color z b x) (a.color z' b x) :=
  hx.paint.synch _ hz

lemma Soft.like (hx : a.Soft x) (ht : 0 < t) (h : ∀ k, x k - y k ∈ iDep p t) (z b) :
    Synch t (a.color z b x) (a.color z b y) :=
  (seed_synch hx.paint ht _).mpr ⟨_,tinct_congr _ h,rfl⟩

lemma Soft.fill {b} {v : a.String z} (hx : a.Soft x) (ht : 0 < t)
    (h : Synch t (a.color z b x) v) :
    ∃ y : a.Key → WI p, (∀ k, y k ∈ iDep p t) ∧ a.color z b (x+y) = v := by
  obtain ⟨w,g,rfl⟩ := (seed_synch hx.paint ht _).mp h
  have gw : ∀ k, (w-a.paint x) k ∈ iDep p t := by
    intro k; rw [Pi.sub_apply, ← neg_sub]; exact neg_mem (g _)
  obtain ⟨y,e,hy⟩ := tinct_onto (RingHom.id _) gw
  exact ⟨y,hy,by rw [Rig.color,Rig.paint,tinct_add,e]; simp [Rig.paint]⟩

def spot (i : a.Key) (x : WI p) : a.Key → WI p := fun k => if k = i then x else 0

lemma soft_spot (i : a.Key) {x} (ht : 0 < t) (hx : x ∈ iDep p t) : a.Soft (spot i x) :=
  ⟨_,ht,fun k => by rw [spot]; split; exact hx; exact zero_mem _⟩

abbrev safe (p : Nat.Primes) (t : ℝ) := iDep p (t/p.val)

lemma safe_le (p : Nat.Primes) (ht : 0 < t) : iDep p t ≤ safe p t :=
  Tags.integralDepth_antitone (div_le_self ht.le (by exact_mod_cast p.prop.one_lt.le))

lemma safe_pos (p : Nat.Primes) (ht : 0 < t) : 0 < t / p.val :=
  div_pos ht (by exact_mod_cast p.prop.pos)

namespace Chroma

structure Ghost (c : a.Chroma) (t : ℝ) (i : a.Key) (x : WI p) : Prop where
  small : x ∈ safe p t
  relay {r : WI p} (hr : r ∈ safe p t) (b) :
    ∃ b', ∃ j : l.J, j ∈ J.unit _ _ _ _ ∧
      Synch t ((a.cue c.z).shift j (a.color c.z b (spot i r)))
        (a.color c.z b' (spot i (r+x)))

lemma Ghost.zero (c : a.Chroma) (t i) : c.Ghost t i 0 :=
  ⟨zero_mem _, fun _ b => ⟨b,1,one_mem _,by rw [Quake.shift_one,add_zero]; exact .refl ..⟩⟩

variable {c : a.Chroma} {i : a.Key} {r s : WI p}

lemma Ghost.add (hr : c.Ghost t i r) (hs : c.Ghost t i s) : c.Ghost t i (r+s) := by
  refine ⟨add_mem hr.small hs.small,?_⟩
  intro q hq b
  obtain ⟨b',j,hj,e⟩ := hr.relay hq b
  obtain ⟨b'',k,hk,f⟩ := hs.relay (add_mem hq hr.small) b'
  refine ⟨b'',k*j,mul_mem hk hj,?_⟩
  rw [Quake.shift_mul,← add_assoc]
  exact (((a.cue c.z).synch_shift k).mpr e).trans f

lemma Ghost.mul_nat (hr : c.Ghost t i r) (n : ℕ) : c.Ghost t i (n*r) := by
  induction n with
  | zero => simpa using Ghost.zero c t i
  | succ n h => rw [Nat.cast_succ,add_mul,one_mul]; exact h.add hr

lemma Ghost.past (hr : c.Ghost t i r) (ht : 0 < t) (hz : TagSynch t z c.z)
    (hx : x i ∈ safe p t) (h : ∀ k ≠ i, x k ∈ iDep p t) (b) :
    ∃ b', ∃ j : l.J, j ∈ J.unit _ _ _ _ ∧
      Synch t ((a.cue z).shift j (a.color z b x)) (a.color z b' (spot i (x i + r))) := by
  obtain ⟨b',j,hj,e⟩ := hr.relay hx b
  have hspot := soft_spot i (safe_pos p ht) hx
  have h0 : Synch t (a.color z b x) (a.color c.z b (spot i (x i))) := by
    refine (hspot.like ht ?_ z b).symm.trans (hspot.color hz b)
    intro k
    by_cases hk : k = i
    · simp [spot,hk]
    · rw [spot,ite_eq_right hk,zero_sub]; exact neg_mem (h k hk)
  have h1 : Synch t ((a.cue z).shift j (a.color z b x))
      ((a.cue c.z).shift j (a.color c.z b (spot i (x i)))) :=
    (l.field.linkBox_shift j).mpr h0
  exact ⟨b',j,hj,(h1.trans e).trans
    (((soft_spot i (safe_pos p ht) (add_mem hx hr.small)).color hz b').symm)⟩

end Chroma
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig
