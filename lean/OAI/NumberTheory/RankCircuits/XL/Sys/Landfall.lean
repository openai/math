module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Sounding
public import OAI.NumberTheory.RankCircuits.XL.Sys.Jump

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch Iw

variable {p : Primes}

lemma trace_pair (V : GRep p) (g f : GQ) :
    V.tr g * V.tr f = V.tr (g*f) + chi p f * V.tr (g*f⁻¹) := by
  have e : (V.rho f).adjugate = chi p f • V.rho f⁻¹ := by
    have t := congrArg (· * V.rho f⁻¹) (Matrix.adjugate_mul (V.rho f))
    rw [V.det, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one,
      smul_mul_assoc, one_mul] at t
    exact t
  unfold GRep.tr
  rw [map_mul, map_mul, ← smul_eq_mul (chi p f), ← Matrix.trace_smul,
    ← mul_smul_comm, ← e, Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

namespace Bay
variable (b : Bay p)

abbrev line := FreeAlgebra.lift ℤ_[p] b.seed.tr

lemma page_seed {V : b.packets} (f : V.Fits b.seed) (s : Script p) :
    page V s = ink p (b.line s) := by
  induction s using FreeAlgebra.induction with
  | grade0 => rw [AlgHom.commutes, AlgHom.commutes]; rfl
  | grade1 => rw [page, line, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, f.tr]
  | mul _ _ h k => rw [map_mul, map_mul, map_mul, h, k]
  | add _ _ h k => rw [map_add, map_add, map_add, h, k]

include b
lemma unit_two : IsUnit (2 : ℤ_[p]) := by
  rw [padic_unit_iff, map_ofNat]
  exact two_ne_zero_mod p b.large

lemma play_roll (s : Script p) (g : GA) : Commute (play b.tr s) (roll p b.H g) := by
  induction s using FreeAlgebra.induction with
  | grade0 => rw [AlgHom.commutes]; exact Algebra.commutes _ _
  | grade1 => rw [play, FreeAlgebra.lift_ι_apply]; exact (b.roll_tr _ _).symm
  | mul _ _ h k => rw [map_mul]; exact h.mul_left k
  | add _ _ h k => rw [map_add]; exact h.add_left k

variable [Chebot] [Cofree] [Sea] [Width]

lemma hearing {N r} (h : Classic.Heard p N r b.seed.trFr) :
    ∃ t : Finset b.H, (∀ x ∈ t, Fixed (Level.gamma0 N) x) ∧
      ∀ s : Script p, (∀ x ∈ t, play b.tr s x = 0) →
        ‖b.line s‖ ≤ (p.val : ℝ)⁻¹ ^ r := by
  classical
  obtain ⟨ι, _, x, d, fx, -, e⟩ := h
  let z := Divs.coin p r
  let t : Finset b.H := Finset.univ.image x
  have mem i : x i ∈ t := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let L : End ℤ_[p] b.H →ₗ[ℤ_[p]] Divs p := ∑ i, (d i).comp (LinearMap.applyₗ (x i))
  have app u : L u = ∑ i, d i (u (x i)) := LinearMap.sum_apply ..

  have ht g : L (b.tr g) = b.seed.tr g • z := by
    obtain ⟨q,test,u,w⟩ := b.replace_seed g t (Divs.torsion p z) e
    rw [app,w]
    exact (Finset.sum_congr rfl (fun i _ => congrArg (d i) (u _ (mem i)))).trans test
  refine ⟨t, ?_, fun s k => ?_⟩
  · intro y hy
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hy
    exact fx i

  have one : b.seed.tr 1 = 2 := by simp [GRep.tr]
  have kill : b.line s • z = 0 := by
    have E : L (play b.tr s) = _ :=
      b.ringing.words b.unit_two L z one (trace_pair _) ht s
    rw [line, ← E, app]
    exact Finset.sum_eq_zero (fun i _ => by rw [k _ (mem i), map_zero])
  have := (Divs.smul_coin_eq_zero _ _ _).mp kill
  rw [← map_zero (residue p r), residue_eq_iff_norm, sub_zero] at this
  simpa using this

end Bay

variable [Chebot] [Cofree] [Sea] [Width]

lemma Voyage.visible [Gal.Inertia] [Classic.Voice]
    {b : Bay p} {goal N} (v : Voyage b goal N) (bud : Classic.Bud p N b.seed.trFr) :
    Visible b.tr (Harbor b.H v.L v.sourceU) v.Z := by
  classical
  intro ε hε
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ (show (1:ℝ) < p.val by exact_mod_cast p.property.one_lt))
  obtain ⟨e,step⟩ := bud r
  obtain ⟨t,f,test⟩ := b.hearing (Classic.Voice.detect b.large b.diagnostic
    (mul_ne_zero v.launch.level.ne' (pow_ne_zero _ p.property.ne_zero)) step)
  let g := heel v.slots
  refine ⟨t.image (g • ·), ?_, fun s hs => ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact v.heel_fixed x.centered (f x hx)
  rw [b.page_seed v.source, ink_norm]
  refine (test s (fun x hx => ?_)).trans_lt hr
  have u := DFunLike.congr_fun (b.play_roll s g).eq x
  have kz : g • play b.tr s x = 0 := u.symm.trans (hs _ (Finset.mem_image_of_mem _ hx))
  exact (smul_left_cancel_iff g).mp (kz.trans (smul_zero g).symm)

omit [Chebot] [Cofree] [Sea] [Width] in
lemma Bay.relocate (b : Bay p) (t : Primes → ℤ_[p]) {M d B r : ℕ} (hr : 0 < r)
    {x : b.H} (hx : Fixed (blank p (Level.full M)) x)
    (short : Cool (kPieces b.wheel) d x)
    (order : addOrderOf x = p.val ^ r)
    (e : ∀ q : Primes, B < q.val → Hec q x = t q • x) :
    ∃ y : SymH p t, Classic.Short p M d y ∧ p.val^r • y = 0 ∧ p.val^(r-1) • y ≠ 0 ∧
      ∀ q : Primes, B < q.val → Hec q y = t q • y := by
  have l : Localized p t x.val :=
    large_iff.mpr ⟨B, fun q h => nilAt.of_eigen (by rw [← SymH.val_Hec, e q h, map_smul])⟩
  obtain ⟨y,hy⟩ := (SymH.exists_val _).mpr ⟨x.centered_val,l⟩
  have k (a : ℕ) : a • y = 0 ↔ p.val ^ r ∣ a := by
    rw [← order, addOrderOf_dvd_iff_nsmul_eq_zero]
    rw [← (SymH.val_injective (t := t)).eq_iff, map_nsmul, hy, ← map_nsmul, map_zero,
      ← map_zero (SymH.val (t := b.seed.trFr)), SymH.val_injective.eq_iff]

  have f : Fixed (blank p (Level.full M)) y := by
    rwa [← SymH.fixed_val, hy, SymH.fixed_val]
  refine ⟨y,⟨fixed_blank.mp f,.inr ?_⟩,(k _).mpr dvd_rfl,?_,fun q h => ?_⟩
  · refine short.transfer (fun z w => w.val = z.val) hy ?_ ?_ ?_
    · exact fun e => SymH.val_injective (by rw [e,map_zero,map_zero])
    · intro _ _ e; rw [map_nsmul, map_nsmul, e]
    intro z w e i
    refine .inr ⟨i, ?_⟩
    change (hereK p (gen p i) • w - w).val = (hereK p (gen p i) • z - z).val
    rw [map_sub, map_sub, SymH.val_shift, SymH.val_shift, e]
  · exact mt (k _).mp (Nat.not_dvd_of_pos_of_lt (pow_pos p.property.pos _)
      (pow_lt_pow_right₀ p.property.one_lt (by omega)))
  · apply SymH.val_injective
    rw [SymH.val_Hec, map_smul, hy, ← SymH.val_Hec, e q h, map_smul]

theorem jump [Current] [Classic.Voice] [Gal.Inertia]
    [Ihara] [TyphoonLaw] [Patch.Standard] : Jump where
  signal {p seed goal N} h bud := by
    obtain ⟨b,rfl,⟨v⟩⟩ := h.voyage
    obtain ⟨M,nz,C,w⟩ := v.sunshine b.sounding (v.visible bud)
    obtain ⟨B,out⟩ := large_iff.mp ((eventually_cofinite_ne p).and (large_not_dvd nz))
    let := bell
    refine ⟨Bell.diagnostic goal h.three_le h.adequate.irred, M,B,C,nz,fun r hr => ?_⟩
    obtain ⟨x,f,n,c,e⟩ := w r
    refine b.relocate _ hr f c n (fun q hq => ?_)
    obtain ⟨ne,nd⟩ := out q hq
    exact (b.es ne (f.sph (by rw [blank_ne _ ne, Level.full_of_not_dvd nd]))).symm.trans (e _)
