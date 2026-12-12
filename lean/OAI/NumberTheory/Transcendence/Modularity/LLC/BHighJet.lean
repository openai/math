module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.BMarker

import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift

/-!
# Effect of near-identity isogenies on jets

Write d for the level depth in the target. If the special-fiber link φ
is congruent to a prime-to-q scalar N modulo q^(d+s), and the transition
adelic element at q matches N, we deduce equality with the forgetful map
on s-jets (actually s+1). This is a qualitative continuity tool.
-/

noncomputable section

open AlgebraicGeometry
open scoped Matrix

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

variable {q : Nat.Primes} {m n : Lvl} {g : GLAd}
    {R : Type} [CommRing R]

public lemma Mark.away_col (α : Mark m R) (hm : Safe q m) {x y : Col}
    (he : Col.atQ q x = Col.atQ q y) :
    hm.away.val • α.col x = hm.away.val • α.col y := by
  have hp : Col.proj q x = Col.proj q y := funext fun _ => Subtype.ext (congrFun he _)
  obtain ⟨z,hz⟩ := (Col.mod_eq (q.val ^ m.depth q) x y).mp
    (funext fun _ => by rw [Col.mod_prime_pow, Col.mod_prime_pow, hp])
  rw [← sub_eq_zero, ← smul_sub, ← map_sub,hz,map_nsmul,
    ← mul_smul,hm.away_mul, α.killed_col]

namespace StrataSpec

variable {s N : ℕ} {hg : Scaled m n g} {α : Mark n R} {β : Mark m R}
    {f : α.E.Hom β.E}

private lemma action (hm : Safe q m) (H : ColLink α β hg f) (hk : (g q)⁻¹.val = N) (v) :
    hm.away.val • f.pt ((α.restrict hg.le).mark v) = hm.away.val • N • β.mark v := by
  obtain ⟨x,rfl⟩ := Col.mod_surjective m v
  rw [← Mark.col_apply, Mark.restrict_col, H.right, ← Mark.col_apply, ← map_nsmul _ N x]
  exact β.away_col hm (by
    rw [Col.atQ_mulVec, hg.localMat_right,hk,map_nsmul,
      ← nsmul_one, Matrix.smul_mulVec, Matrix.one_mulVec])

variable [IsLocalRing R]

open CategoryTheory IsLocalRing

private lemma inj (h : maximalIdeal R ^ (s+1) = ⊥) (r : R →+* kBar q)
    {a : ℕ} (hu : IsUnit (a : R)) {E : EC R} {P Q : E.Pt}
    (he : a • P = a • Q) (he' : P.map r = Q.map r) : P = Q := by
  have sub (p : Sp R) : p.asIdeal = maximalIdeal R := by
    have : p.asIdeal.IsPrime := p.isPrime
    exact le_antisymm (le_maximalIdeal p.isPrime.ne_top)
      (Ideal.IsPrime.le_of_pow_le (h.le.trans bot_le))
  have : Surjective (Sp.map r) :=
    ⟨fun _ => ⟨closedPoint _, PrimeSpectrum.ext ((sub _).trans (sub _).symm)⟩⟩
  let i := RingHom.id R
  let u : E.End := a
  have : Etale u.mor.hom := EC.Hom.etale_natCast a hu
  apply E.lift_injective i
  apply Scheme.pt.ext
  apply FormallyUnramified.hom_ext_of_surjective u.mor.hom (Sp.map r)
  · have hp := E.map_lift i (show (E.map i).Pt from P) r
    have hq := E.map_lift i (show (E.map i).Pt from Q) r
    exact congrArg Scheme.pt.hom (hp.trans ((congrArg (E.lift r) he').trans hq.symm))
  · have hp := u.lift_act i (show (E.map i).Pt from P)
    have hq := u.lift_act i (show (E.map i).Pt from Q)
    have hPQ : u.pt P = u.pt Q := by simpa [u] using he
    exact congrArg Scheme.pt.hom (hp.symm.trans ((congrArg (E.lift i) hPQ).trans hq))

variable [EC.LiftTheory]

private lemma adjust (hm : Safe q m) (H : ColLink α β hg f)
    (r : R →+* kBar q) (hr : Function.Surjective r)
    (hs : maximalIdeal R ^ (s+1) = ⊥)
    (hp : ¬ q.val ∣ N) (hk : (g q)⁻¹.val = N)
    (e : ((α.map r).restrict hg.le).Iso (β.map r))
    (δ : (α.E.map r).Hom (β.E.map r))
    (hδ : f.map r - N • (show (α.E.map r).Hom (β.E.map r) from e.iso.hom) = (q.val ^ (s + m.depth q)) • δ) :
    Nonempty ((α.restrict hg.le).Iso β) := by
  have : IsLocalHom r := .of_surjective _ hr
  have hq : ¬ IsUnit (q.val : R) := by
    rw [← isUnit_map_iff r,map_natCast,CharP.cast_eq_zero]; simp
  have hu : IsUnit (N : R) := (Lvl.isUnit_of_residue hq).mpr hp
  have hs' : RingHom.ker r ^ (s+1) = ⊥ := by rwa [ker_eq_maximalIdeal _ hr]
  obtain ⟨d,hd⟩ := EC.LiftTheory.lift_nil r hr q s (CharP.cast_eq_zero ..) hs' α.E β.E δ
  obtain ⟨ψ,hψ,hψ'⟩ := EC.LiftTheory.divisible_nil r hr ⟨_,hs'⟩
    (f - (q.val ^ m.depth q) • d) hu e.iso.hom (by
      rw [EC.Hom.map_sub, EC.Hom.map_nsmul, hd, smul_smul, ← pow_add, add_comm (m.depth q),
        ← hδ]
      exact sub_sub_cancel _ _)
  have ho : ψ.degree = 1 := by rw [← EC.Hom.degree_map ψ r, hψ]; exact e.iso.degree
  obtain ⟨i,rfl⟩ := EC.Hom.of_degree_one ho
  refine ⟨i,fun v => ?_⟩
  change i.hom.pt _ = _
  refine inj hs r (a := hm.away.val * N)
    (by rw [Nat.cast_mul]; exact (hm.away_unit hq).mul hu) ?_ ?_
  · rw [mul_smul,mul_smul, ← EC.Hom.nsmul_pt, hψ',
      EC.Hom.sub_pt, EC.Hom.nsmul_pt, smul_sub, action hm H hk v,
      ← mul_smul hm.away.val (q.val ^ _), hm.away_mul, ← map_nsmul d.pt, Mark.killed,
      map_zero, sub_zero]
  · rw [i.hom.map_pt', hψ]
    exact e.pt_mark v

variable [EC.KernelTheory]
    {a : Mark n (kBar q)} {φ : a.E.End}

private lemma nil_test (hm : Safe q m) (hp : ¬ q.val ∣ N) (hk : (g q)⁻¹.val = N)
    (hφ : Links a (a.restrict hg.le) hg φ)
    (hc : ∃ δ, φ - N = (q.val ^ (s + m.depth q)) • δ)
    {x : (X n).pt R} (hx : Models x α)
    (hy : Models ((move hg.dom).pt x) β)
    (r : R →+* kBar q) (hr : Function.Surjective r)
    (ha : Models (x.map r) a)
    (H : ColLink α β hg f)
    (J : Links (α.map r) (β.map r) hg (f.map r))
    (hs : maximalIdeal R ^ (s+1) = ⊥) :
    (move hg.dom).pt x = (move (Dom.one hg.le)).pt x := by
  rw [move_one hg.le]
  symm
  apply ((hx.restrict hg.le hy.good).eq_iff hy).mpr
  let i := (hx.map r).toIso ha
  obtain ⟨j,hj⟩ := (hφ.pre i).factor_mark J
  obtain ⟨δ,hδ⟩ := hc
  apply adjust hm H r hr hs hp hk ((i.restrict hg.le).trans j)
    (j.iso.hom.comp (δ.comp i.iso.hom))
  rw [← hj, Mark.Iso.trans_iso, Mark.Iso.restrict_iso, EC.Iso.trans_hom,
      ← EC.Hom.comp_nsmul, ← EC.Hom.natCast_comp, ← EC.Hom.comp_sub, ← EC.Hom.sub_comp,
      hδ, EC.Hom.nsmul_comp, EC.Hom.comp_nsmul]

open Jt

private lemma trunc_test (hm : Safe q m) (hp : ¬ q.val ∣ N) (hk : (g q)⁻¹.val = N)
    (hφ : Links a (a.restrict hg.le) hg φ)
    (hc : ∃ δ, φ - N = (q.val ^ (s + m.depth q)) • δ)
    {x : (X n).pt R} (hx : Models x α)
    (hy : Models ((move hg.dom).pt x) β)
    (r : R →+* kBar q) (hr : Function.Surjective r)
    (ha : Models (x.map r) a)
    (H : ColLink α β hg f)
    (J : Links (α.map r) (β.map r) hg (f.map r)) :
    (move hg.dom).pt (trunc x (s+1)) = (move (Dom.one hg.le)).pt (trunc x (s+1)) := by
  have h : maximalIdeal R ^ (s+1) ≤ RingHom.ker r := by
    rw [ker_eq_maximalIdeal r hr]
    exact Ideal.pow_le_self (Nat.succ_ne_zero _)
  let π := proj R (s+1)
  let ρ := Ideal.Quotient.lift _ r h
  have : IsLocalRing (Jt.Quotient R (s+1)) := Jt.localRing _ (Nat.succ_pos _)
  unfold trunc
  refine nil_test hm hp hk hφ hc (hx.map π)
    (by rw [Scheme.pt.pt_map]; exact hy.map π)
    ρ (Function.Surjective.of_comp (g := π) hr)
    (by rw [Scheme.pt.map_map]; exact ha) (H.map π) ?_ ?_
  · rw [EC.Hom.map_map]
    exact J.cast (α.map_map π ρ).symm (β.map_map π ρ).symm
  · rw [← map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective, ← Ideal.map_pow]
    exact Ideal.map_quotient_self _

variable [Moves]

public lemma jet (hm : Safe q m) (hp : ¬ q.val ∣ N) (hk : (g q)⁻¹.val = N)
    {x : (X n).pt (kBar q)} (ha : Models x a)
    (hφ : Links a (a.restrict hg.le) hg φ)
    (hc : ∃ δ, φ - N = (q.val ^ (s + m.depth q)) • δ) :
    JetEq (wholeMove q hg.dom) (wholeMove q (Dom.one hg.le)) (wholePt x) (s+1) := by
  refine JetDvr.test_jet ha _ _ _ ?_ (fun T => ?_)
  · rw [move_one hg.le]
    exact ha.move_spec (ha.restrict hg.le hm.good_kBar) hφ
  · obtain ⟨α,hα⟩ := T.mark ha
    obtain ⟨β,hβ⟩ := hα.exists_move hg.dom (T.good hm)
    obtain ⟨f,H,J⟩ := hα.integral_links hg hβ T.red T.onto
    exact trunc_test hm hp hk hφ hc hα hβ T.red T.onto (by rwa [T.spec]) H J

public theorem HighJet.assemblyStep : HighJet where
  jetEq_of_links := by
    intro _ _ _ _ _ hm _ hp hk _ _ ha _ hφ s hc
    exact (jet hm hp hk ha hφ hc).mono (Nat.le_succ s)

end StrataSpec
end OAI.NumberTheory.Transcendence.Modularity.LLC
