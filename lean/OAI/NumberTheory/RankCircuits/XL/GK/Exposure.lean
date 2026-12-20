module

public import OAI.NumberTheory.RankCircuits.XL.GK.Envelope
public import OAI.NumberTheory.RankCircuits.XL.GK.Kindle
public import OAI.NumberTheory.RankCircuits.XL.GK.Slots
public import OAI.NumberTheory.RankCircuits.XL.GK.Free
public import OAI.NumberTheory.RankCircuits.XL.GK.Film

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Auto Analytic Analytic.FieldChart North

variable {p : Primes} {U : Subgroup GQ} {N N' b n : ℕ}
    {t : Primes → ℤ_[p]} {s s' : Sect (V p)}

namespace Admissible


lemma sub (h : Admissible U N b t s) (h' : Admissible U N b t s') :
    Admissible U N b t (s-s') where
  kill := by rw [smul_sub,h.kill,h'.kill,sub_zero]
  centered := h.centered.sub h'.centered
  fixed := h.fixed.sub h'.fixed
  galois σ m := by rw [smul_sub,h.galois σ m,h'.galois σ m]
  stage k := (h.stage k).sub (h'.stage k)
  eigen q g d := by rw [Hec_sub,h.eigen q g d,h'.eigen q g d,smul_sub]

lemma enlarge (h : Admissible U N b t s) (z : N' ≠ 0) (d : N ∣ N') :
    Admissible U N' b t s where
  kill := h.kill
  centered := h.centered
  fixed := h.fixed.mono (Level.full_anti z d)
  galois := h.galois
  stage k := (h.stage k).mono d
  eigen q g qn := h.eigen q g fun qd => qn (qd.trans d)

section
variable [Globe]

lemma move (h : Admissible U N b t s)
    (σ : GQ) (m : σ ∈ U) (a : UnitHat) :
    Duo.diag cyclHat σ • s (flank a) = s (flank (cyclHat σ * a)) := by
  rw [flank_mul, ← sect_action]
  exact congrArg (fun v : Sect (V p) => v _) (h.galois σ m)

variable [NeZero N]

lemma unique (h : Admissible U N b t s) (h' : Admissible U N b t s')
    (eq : ∀ i : GQ ⧸ U, s (flank (slot i)) = s' (flank (slot i))) :
    s = s' := by
  refine flank_ext h.fixed h'.fixed fun a => ?_

  obtain ⟨i,σ,m,rfl⟩ := slot_exists U a
  rw [← h.move _ m, ← h'.move _ m,eq]

lemma hidden (h : Admissible U N b t s)
    (hz : ∀ i : GQ ⧸ U, Hidden N n (s (flank (slot i)))) (a : UnitHat) :
    Hidden N n (s (flank a)) := by
  obtain ⟨i,σ,m,rfl⟩ := slot_exists U a
  rw [← h.move _ m]
  obtain ⟨_,r⟩ := hz i
  refine (r.map σ.toRingEquiv.toRingHom (diagAct σ)
    (fun _ _ => diagAct_coeff ..) ?_).hidden
  intro x hx
  rw [← cxCV_diag, ← companion_diag]
  exact hx.smul _

lemma propagate (h : Admissible U N b t s)
    (pd : p.val ∣ N) (hn : 0 < n) (q : Primes) (g : b < q.val)
    (qn : ¬ q.val ∣ N) (qd : q.val ∣ n)
    (hz : ∀ i : GQ ⧸ U, Hidden N n (s (flank (slot i)))) (a : UnitHat) :
    Hidden N (n+1) (s (flank a)) :=
  letI := tack
  pass_free (fun g _ _ hx => by rw [← companion_rat]; exact hx.rat g)
    h.fixed h.centered qn (by rintro rfl; exact qn pd)
    (h.eigen q g qn) hn qd (h.hidden hz) a

lemma over_slot (h : Admissible U N b t s)
    {L : Subfield ℂ} (o : Oversees L U) (hl : HasRoots L N) (a : UnitHat) :
    OverField L (s (flank a)) :=
  fun σ m => (h.move _ (o σ m) a).trans
    (flank_res h.fixed (by rw [map_mul,slot_fixed hl m,one_mul]))

end

lemma seen [Candles] [NeZero N] (h : Admissible U N b t s)
    (nn : 10 ≤ N) (d : 3 ∣ N) (pd : p.val ∣ N)
    {L : Subfield ℂ} [NumberField L] (o : Oversees L U)
    (hl : HasRoots L N) (a : UnitHat) :
    Seen L N (s (flank a)) := by
  refine seen_of_candles (by omega) d hl pd (h.stage _) ?_
    (h.over_slot o hl a)
  exact DFunLike.congr_fun h.kill (flank a)

end Admissible

variable [Candles]

private lemma count_here [NeZero N]
    (nn : 10 ≤ N) (d : 3 ∣ N) (pd : p.val ∣ N)
    (hU : IsOpen (U : Set GQ))
    {L : Subfield ℂ} [NumberField L] (o : Oversees L U)
    (hl : HasRoots L N) (dl : ∃ D, Lamp L N D)
    (b' : ℕ) (bb : b < b') (good : ∀ q : Primes, b' ≤ q.val → ¬ q.val ∣ N)
    {H : ℕ} (hh : N^10 ≤ 2^H)
    (S : Finset (Sect (V p))) (hs : ∀ s ∈ S, Admissible U N b t s) :
    S.card ≤ p.val ^ ((dim L * (H+1)^b' + (1+N*29+dim L))*Nat.card (GQ ⧸ U)) :=
  letI := tack
  haveI := U.quotient_finite_of_isOpen hU
  film nn (Nat.le_of_dvd (NeZero.pos _) pd) hl dl
    (Admissible U N b t) (fun s i => s (flank (slot i)))
    (fun _ _ => Admissible.sub) (fun _ _ _ => rfl)

    (fun _ _ => Admissible.unique) (fun _ h _ => h.seen nn d pd o hl _) b'
    (fun _ hn q g qd _ h hz _ =>
      h.propagate pd hn q (bb.trans_le g) (good q g) qd hz _)
    hh S hs

theorem envelope : Envelope where
  bound p U hU B hB b := by
    obtain ⟨K₀,_,h₀⟩ := oversees_exists hU
    obtain ⟨K,_,k₀,r₃,_⟩ := adjoin_mu K₀ 3
    obtain ⟨_,l,m,xn,xf⟩ := Candles.wick r₃
    obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp
      (glint_lamp (glint_exists l m xn xf))
    let A := B*3*p.val*(R+10)
    have bp := Nat.pos_of_ne_zero hB
    have rp := p.prop.pos
    have ra : R+10 ≤ A := Nat.le_mul_of_pos_left _ (by positivity)
    let b' := b + A + p.val + 1
    obtain ⟨C,hC⟩ := envelope_cash p A (dim K) b' (Nat.card (GQ ⧸ U))
    refine ⟨C,fun r t S hs => ?_⟩
    let N := A*p.val^r
    have an : A ≤ N := Nat.le_mul_of_pos_right _ (pow_pos rp r)
    have : NeZero N := ⟨by omega⟩

    have d : 3 ∣ N := by
      simp only [N,A,mul_assoc]
      exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
    have pd : p.val ∣ N := by
      exact (dvd_mul_left ..).trans ((dvd_mul_right ..).trans (dvd_mul_right ..))
    have e : B*p.val^r ∣ N :=
      mul_dvd_mul_right (((dvd_mul_right ..).trans (dvd_mul_right ..)).trans (dvd_mul_right ..)) _
    have good (q : Primes) (g : b' ≤ q.val) : ¬ q.val ∣ N := by
      intro h
      rcases q.prop.dvd_mul.mp h with a | z
      · have := Nat.le_of_dvd (by omega : 0 < A) a; omega
      · have := Nat.le_of_dvd rp (q.prop.dvd_of_dvd_pow z); omega

    obtain ⟨L,_,kl,hl,ld⟩ := adjoin_mu K N
    obtain ⟨H,hh,money⟩ := hC r N _ le_rfl ld
    exact (count_here (by omega) d pd hU (h₀.mono (k₀.trans kl)) hl
      (hR N (by omega) d L kl)
      b' (by omega) good hh S
      (fun s m => (hs s m).enlarge (NeZero.ne _) e)).trans
      (Nat.pow_le_pow_right rp money)

end OAI.NumberTheory.RankCircuits.XL.GK
