module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Station
public import OAI.NumberTheory.RankCircuits.Sharp.Test.Routing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} {T : Tripods S} {P : Setup F S} {α β : Type}

namespace Purchase

variable {γ : Type} {d : ℝ}

section Hot

variable (z : Desk P γ) (v : FinPlace F)

/-- Free read, even after reading u too. -/
def Gift (t q : Test (ports S (some v)) γ) :=
  ∀ u, z.ctx.Q (some v) 0 (t + u + q) ≤ z.ctx.Q (some v) 0 (t+u)

variable {z v} {t q r : Test (ports S (some v)) γ}

lemma Gift.add (hq : Gift z v t q) (hr : Gift z v t r) :
    Gift z v t (q+r) := by
  intro u
  refine le_trans ?_ (hq u)
  rw [← add_assoc,add_assoc t u q]
  exact hr _

lemma Gift.sum {I : Type} {s : Finset I} {q : I → Test (ports S (some v)) γ}
    (h : ∀ i, Gift z v t (q i)) : Gift z v t (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction with
  | empty => intro; simp
  | insert _ _ ne ih => rw [Finset.sum_insert ne]; exact (h _).add ih

lemma Gift.of_le [Flow.Laws P.flow] (h : Gift z v t q) (e : r ≤ q) :
    Gift z v t r :=
  fun u => (Flow.Ctx.Q_mono _ _ _ (add_le_add le_rfl e)).trans (h u)

lemma Gift.separate [Flow.Laws P.flow] {A : Type} {f : γ → A}
    (h : ∀ a b, f a ≠ f b →
      ∃ q, Gift z v t q ∧ ¬ q.Agree d a b) :
    Gift z v t (Test.exact d f) := by
  have := z.finite
  let I := {p : γ × γ // f p.1 ≠ f p.2}
  choose q g bad using fun i : I => h _ _ i.property
  let := Fintype.ofFinite I
  refine (Gift.sum (s := Finset.univ) g).of_le (Test.exact_le.mpr ?_)
  intro a b he
  by_contra ne
  exact bad ⟨(a,b),ne⟩ (he.of_le (Test.le_total q _))

lemma paid_gift [Flow.Laws P.flow] [Finite γ]
    {u : Radio K S v.1 γ} {anchor : ℝ}
    (hs : Sound z.ctx v 0 t anchor u.w)
    (hd : anchor ≤ d)
    {N : Type} {y : γ → N → 𝓞 K}
    (hy : ∀ n, u.Paid (d-anchor) (fun a => y a n)) :
    Gift z v t (Test.exact d y) := by
  apply Gift.separate
  intro a b ne
  obtain ⟨n,hn⟩ := Function.ne_iff.mp ne
  obtain ⟨i,hi⟩ := not_forall.mp (mt Radio.coeff_ext hn)
  let f (a) := Radio.coeff i (y a n)
  have hprime := v.1.property.one_lt
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (f a - f b).natAbs hprime
  let g a := (f a : ZMod (v.1.val ^ k))
  let c : Band := ⟨1,v.1.val, one_pos,by exact_mod_cast hprime⟩
  refine ⟨Test.exact d g, fun r =>
    hs.add_digit r d Classical.ofNonempty c k f (one_mul _) hd
      ((u.paid_hit ..).mp (hy n) i _), fun e => hk.not_ge ?_⟩
  have h : ((v.1.val ^ k : ℕ) : ℤ) ∣ f a - f b :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (by rw [Int.cast_sub]; exact sub_eq_zero.mpr (e.eq le_rfl))
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hi))
    (by simpa using Int.natAbs_dvd_natAbs.mpr h)

end Hot

end Purchase

namespace Station

variable {y : Desk P β} {v : FinPlace F}

/-- A station has paid for all reads in t (with all integral
payloads). -/
def Funded (s : Station K T y v) (t : Exact β) (σ anchor : ℝ) :=
  ∀ ⦃A : Type⦄ ⦃g : β → A⦄ ⦃d : ℝ⦄, Read.exact d g ∈ t →
    ∀ l : A → 𝓞 K, s.u.Paid (σ*d-anchor) (l ∘ g ∘ s.sym)

end Station

namespace Purchase

open Filter

variable [Flow.Laws P.flow] [Probing P]

/-- Cold output read is free by checking payment at
funded stations. -/
theorem free {y : Desk P β} {t : Exact β}
    {N : Type} {Y : β → N → 𝓞 K} {d : ℝ}
    (h : ∀ v (s : Station K T y v) (σ anchor : ℝ),
      0 < σ → s.Funded t σ anchor →
        ∀ n, s.u.Paid (σ*d-anchor) (fun a => Y (s.sym a) n)) :
    Free y t Y d := by
  intro γ z f carry r hr
  have := z.finite
  let t' := t.pull f + r
  refine (z.ctx.Q_mono _ _ (add_le_add (show r ≤ t' from Test.snd_le) le_rfl)).trans ?_
  refine le_trans ?_ (z.ctx.Q_mono _ _ (show t' ≤ r from Test.add_le.mpr ⟨hr,le_rfl⟩))
  let v : FinPlace F := Classical.ofNonempty

  refine le_of_tendsto_of_tendsto (Probing.cold z.ctx v _ _) (Probing.cold z.ctx v _ _) ?_
  apply (eventually_gt_atTop 0).mono
  intro σ hσ
  apply div_le_div_of_nonneg_right _ hσ.le
  rw [smul_zero,Test.add_retime,Test.exact_retime,map_add,widen_exact]
  let q : Test (ports S (some v)) γ := widen (t'.retime (σ * ·))
  let anchor := min 0 (σ*d)
  obtain ⟨w,hs⟩ := Probing.sound z.ctx v 0 q anchor (fun _ => min_le_left ..)
  let s : Station K T y v :=
    { Sym := γ
      w := w
      pos := hs.forward
      sym := f
      carry := (carry v).trans ((hs.carry ()).comp f) }
  have bill : s.Funded t σ anchor := by
    intro A g e read l
    have rq : Read.exact (σ*e) (g ∘ f) ∈ q := by
      apply Multiset.mem_map.mpr
      refine ⟨Read.exact _ _,Test.mem_retime.mpr ?_,rfl⟩
      exact ⟨_,Test.mem_add.mpr (.inl (Test.mem_pull.mpr ⟨_,read,rfl⟩)),rfl⟩
    exact (s.u.paid_hit ..).mpr fun i label =>
      hs.exact (Test.mem_add.mpr (.inl rq)) (fun v => Radio.coeff i (l v)) label
  have e : Gift z v q (Test.exact (σ*d) (Y ∘ f)) :=
    paid_gift (u := s.u) hs (min_le_right ..) (h _ s _ _ hσ bill)
  simpa only [add_zero] using e 0

end Purchase

end OAI.NumberTheory.RankCircuits.Sharp
