module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Slip

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch Iw

abbrev shoal (q : Primes) (L : Level) := L.set q (flag q 1)

namespace Bay
variable {p : Primes} (b : Bay p) (q : Primes)

def drop : Bool → End ℤ_[p] b.H
  | false => LowerL q 1 ℤ_[p]
  | true => LowerL q 1 ℤ_[p] * roll p b.H (Wq q 1)

lemma drop_false (x) : b.drop q false x = Lower q 1 x := rfl
lemma drop_true (x) : b.drop q true x = Lower q 1 (Wq q 1 • x) := rfl

lemma drop_tr (i) (f : GQ) : Commute (b.drop q i) (b.tr f) := by
  have h : Commute (b.tr f) (LowerL q 1 ℤ_[p]) :=
    LinearMap.ext (map_Lower _ _ _ (b.tr_ga f))
  cases i
  · exact h.symm
  · exact h.symm.mul_left (b.roll_tr _ f)

lemma drop_away (i) {a : GA} (ha : evG q a = 1) (x) :
    b.drop q i (a • x) = a • b.drop q i x := by
  cases i
  · exact Lower_shift q 1 ha _
  · have : Commute (Wq q 1) a :=
      (commute_hereG _ (by rw [ha]; exact Commute.one_left _)).symm
    rw [drop_true, drop_true, ← mul_smul, this.eq, mul_smul, Lower_shift _ _ ha]

variable {q}

lemma drop_wheel (ne : q ≠ p) (i) (u) : Commute (b.drop q i) (b.wheel u) :=
  LinearMap.ext (b.drop_away _ _ (evG_hereK_ne ne u))

lemma drop_sph {x : b.H} (h : Stable q (flag q 1) x) (i) :
    Sph q (b.drop q i x) := by
  cases i
  · exact h.sph_lower_one
  · exact h.W.sph_lower_one

lemma drop_kernel {x : b.H} (h : Stable q (flag q 1) x)
    (ker : ∀ i, b.drop q i x = 0) : New q 1 x :=
  ⟨h,ker false,ker true⟩

lemma drop_runoff (i) : Fiber.Runoff q (b.drop q i) where
  add _ _ := map_add _ _ _
  away e _ := b.drop_away _ _ e _
  sph h := b.drop_sph h.fixed _
  centered _ _ := SymH.centered _

variable {L : Level} {n : ℕ}

lemma shoal_stable {x : b.H} (fx : Fixed (shoal q L) x) :
    Stable q (flag q 1) x := (fixed_set_iff.mp fx).1

lemma drop_fixed {x : b.H} (fx : Fixed (shoal q L) x) (i) :
    Fixed L (b.drop q i x) := by
  intro r
  by_cases h : q = r
  · subst r; exact (b.drop_sph (b.shoal_stable fx) i).stable _
  intro k hk
  rw [← b.drop_away _ _ (evG_hereK_ne h k), (fixed_set_iff.mp fx).2 r (Ne.symm h) k hk]

variable [Chebot] [Cofree] [Current] [TyphoonLaw]

lemma dropping {Q₀ Q : Finset Primes} (d : Dry b n Q₀) (hq : Q ⊆ Q₀) (L : Level) :
    ∃ s : Finset (End ℤ_[p] b.H), s.card ≤ 2 ^ Q.card ∧
      (∀ f ∈ s, (∀ u, Commute f (b.wheel u)) ∧ ∀ g, Commute f (b.tr g)) ∧
      ∀ x : b.H, Fixed (rim Q L) x →
        (∀ f ∈ s, Fixed L (f x)) ∧ ((∀ f ∈ s, f x = 0) → x = 0) := by
  classical
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    rcases Q.eq_empty_or_nonempty with rfl|⟨q,h⟩
    · use {1}
      simp [Commute.one_left, rim_empty]
    obtain ⟨s,c,comm,desc⟩ := ih _ (Finset.erase_ssubset h) ((Finset.erase_subset _ _).trans hq)
    have qm := hq h
    let t := (s ×ˢ Finset.univ).image (fun z => z.1 * b.drop q z.2)
    have tm (f) : f ∈ t ↔ ∃ g ∈ s, ∃ i, g * b.drop q i = f := by simp [t]
    refine ⟨t,Finset.card_image_le.trans ?_,?_,?_⟩
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_bool,
        ← Finset.card_erase_add_one h, pow_succ]
      exact Nat.mul_le_mul_right 2 c

    · intro f hf
      obtain ⟨g,hg,i,rfl⟩ := (tm _).mp hf
      exact ⟨fun u => ((comm g hg).1 u).mul_left (b.drop_wheel (d.ne qm) i u),
        fun a => ((comm g hg).2 a).mul_left (b.drop_tr _ _ _)⟩
    · intro x fx
      rw [rim_erase _ h] at fx
      have D i := desc _ (b.drop_fixed fx i)
      constructor
      · intro f hf
        obtain ⟨g,hg,i,rfl⟩ := (tm _).mp hf
        exact (D i).1 g hg
      intro ker
      refine d.vanish qm (b.drop_kernel (b.shoal_stable fx) (fun i => (D i).2 ?_))
      intro g hg
      exact ker _ ((tm _).mpr ⟨g,hg,i,rfl⟩)

lemma control {Q} (d : Dry b n Q) (clear : ∀ q ∈ Q, L q = ⊤) :
    Control b.wheel b.tr (b.j Q) (b.pier L) (b.pier (dress Q (p.val ^ n) L)) where
  sub := fun _ hx => Fixed.mono hx (dress_le.trans (rim_le clear))
  fixed _ hx i := (Fixed.sph hx (clear _ i.2)).eq _
  descend := by
    obtain ⟨s,c,comm,h⟩ := b.dropping d (Q := Q) (fun _ h => h) L
    exact ⟨s,c,comm,fun x hx fix => h x
      (undress d.ord d.dv hx (fun _ hq => fix ⟨_,hq⟩))⟩
  inertia_tr i := by
    obtain ⟨g,hg,e⟩ := b.jewel_inert (d.ne i.2) (p.val^n)
    exact ⟨g,hg,fun x hx => e x (dressed_cut hx i.2)⟩
