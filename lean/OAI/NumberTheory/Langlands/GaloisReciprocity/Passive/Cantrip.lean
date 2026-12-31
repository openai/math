module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.API
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.Decoder
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.Payload
import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.DenomCost
import OAI.NumberTheory.Langlands.Study.StudyWittOps
import OAI.NumberTheory.Langlands.Study.StudyWittModule
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.Digit.MovesGraph
import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-!
# Casting the wand (chamber geometry)
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Passive
open Lab EN Digit WeightMonodromy.Lift ArithmeticIntersections.Meters

section Reading

variable {p : Nat.Primes} {G : Geo finiteKit} {S : PhysicalModel p G}
variable {ι : Type} {D E : ALab finiteKit}

@[expose] def heatGate (f : D →+ E) : (D.prod E) ≃+ (D.prod E) where
  toEquiv := (shear (A := D.lab) E ⟨f, trivial⟩).symm.toEquiv
  map_add' x y := by
    change ((x+y).1, (x+y).2 + -f (x+y).1) =
      (x.1, x.2 + -f x.1) + (y.1, y.2 + -f y.1)
    refine Prod.ext rfl ?_
    change (x.2 + y.2) + -f (x.1 + y.1) = (x.2 + -f x.1) + (y.2 + -f y.1)
    rw [map_add]
    abel

variable [ShellAPI]

lemma read_congr (hs : S.Valid 1) (D : ALab finiteKit) [PPower p.val D] {U V : DShell p D}
    (hU : IsShell U) (h : Set.EqOn U V (slit p)) :
    S.read D U = S.read D V := by
  have hV := hU.congr h
  rw [← dist_eq_zero, ← sq_eq_zero_iff, (hs.laws D).dSq hU hV, one_mul,
    (physical p D).dSq_eq_zero_iff hU hV, (physical p D).rank_eq_zero_iff hU hV]
  exact ⟨gapOn_of_le hU hV fun _ hx => (h hx).le,
    gapOn_of_le hV hU fun _ hx => (h hx).ge⟩

variable [Fintype ι] [DecidableEq ι] {T : ℝ} {m : ℕ}
variable (F : (ι → ZMod (p.val^m)) →+ (D →+ E))

lemma read_match (hs : S.Valid 1) (hT : 0 < T)
    (hD : Killed (p.val^m) D) (hE : Killed (p.val^m) E)
    {a : ι → ℤ_[p]} {b} {q : ℚ} (hm : Match T m b a q) (hq : 0 ≤ q)
    {t : ℝ} (ht : 0 ≤ t) (ht' : p.val * t ≤ q * logP p) :
    S.read (D.prod E) (swing T m (decode F b) t) =
      push (shear E ⟨F (fun i => PadicInt.toZModPow m (a i)), trivial⟩).symm
        (sensor S p m T D ⊗ₑ anchor G E.lab t) := by
  have : PPower p.val D := ⟨_,hD⟩
  have : PPower p.val E := ⟨_,hE⟩
  have : PPower p.val (D.prod E) := ⟨_,hD.prod hE⟩
  let e := heatGate (F (fun i => PadicInt.toZModPow m (a i)))
  refine (read_congr hs (D.prod E) (valid_swing _ hT hD ht)
    (match_swing F hE hm hq ht ht' e (fun _ _ => by rw [sub_eq_add_neg]; rfl))).trans ?_
  have v := valid_den m hT hD
  have r : IsShell (delta t (physical p E).std) := isShellOn_std.delta t
  rw [hs.project _ _ e (v.direct r), hs.direct D E v r]
  have he : S.read E (delta t (physical p E).std) = anchor G E.lab t :=
    ((hs.laws E).delta _ (physical p E).valid_std).trans (by rw [(hs.laws E).std]; rfl)
  rw [he, sensor, ite_eq_left rfl]
  rfl

open Polynomial

theorem cantrip
    {A : inertia p → ι → ℤ_[p]} {M : Model p} {w c k H N : ℕ}
    {t₀ : ℝ} (hT : 0 < T) (ht₀ : 0 ≤ t₀) (hsafe : cost p w c * t₀ ≤ T)
    (C : Chart A M m w c k H N)
    (Y : (Cp p)[X])
    (hY : ∀ z : Tilt p (Cp p), ‖z‖ ≤ 1 → ‖Y.eval z.sharp‖ < 1)
    (hi : ∀ z : Tilt p (Cp p), ‖z‖ ≤ 1 →
      prodDist M.roots (C.f.eval (Y.eval z.sharp)) ≤ radius p c)
    (hD : Killed (p.val^m) D) (hE : Killed (p.val^m) E) :
    ∃ b : Tilt p (Cp p) → ι → AinfC p, (∀ i, DiskCoeff (fun z => b z i)) ∧
      ∀ {G : Geo finiteKit} (S : PhysicalModel p G), S.Valid 1 →
        WandOK S T t₀ C Y F (fun t z => swing T m (decode F (b z)) t) := by
  choose B hc hd hn using payload hT C Y hY hi
  refine ⟨fun z i => B i z, hc, ?_⟩
  intro G S hs
  constructor
  · intro z _ t s ht hst
    have : PPower p.val D := ⟨_,hD⟩
    have : PPower p.val E := ⟨_,hE⟩
    have : PPower p.val (D.prod E) := ⟨_,hD.prod hE⟩
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    refine ((hs.laws (D.prod E)).dSq
      (valid_swing _ hT hD ht) (valid_swing _ hT hD hst)).trans ?_
    rw [one_mul, (hs.laws E).rate, one_mul, mul_pow, sq_abs,
      Real.sq_sqrt (physical p E).mass_nonneg]
    exact dSq_swing _ hT hD ht hst
  · intro z _ t ht htl
    have hle : p.val * t ≤ reserve p T * logP p :=
      (mul_le_mul_of_nonneg_left htl (by positivity)).trans (cost_safe p ht₀ hT hsafe).1.le
    refine (read_match F hs hT hD hE
      (match_zero (fun i => hd i z)) (Rat.cast_nonneg.mp (reserve_pos p hT).le) ht hle).trans ?_
    rw [show (fun i : ι => PadicInt.toZModPow m ((0 : ι → ℤ_[p]) i)) = 0 from
      funext fun _ => map_zero _, map_zero]
    have e : (shear (A := D.lab) E ⟨(0 : D →+ E), trivial⟩).symm = Gate.refl _ := by
      refine Gate.ext fun z => ?_
      rw [shear_symm_apply]
      change (z.1, (z.2 : E) - 0) = _
      rw [sub_zero]
      rfl
    rw [e, push_refl]
  · intro z hz h hk hH hh hp g hg t ht hth
    exact read_match F hs hT hD hE
      (fun i => hn i z hz h hk hH hp g hg) (paid_nonneg ..) ht
      ((mul_le_mul_of_nonneg_left hth (by positivity)).trans (paid_large ht₀ hT hsafe hh).le)

end Reading

section Analytic

variable {p : ℕ} [Fact p.Prime] {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}

open Study

lemma DiskCoeff.wRegOn {b : Tilt p (Cp p) → AinfC p} (hb : DiskCoeff b)
    (hr : V ⊆ S.region) (ho : IsOpen V)
    {f} (hf : S.RegOn V f) (hh : ∀ z, BLine.pt z ∈ V → ‖f z‖ ≤ 1) :
    S.WRegOn V (b ∘ f) := by
  obtain ⟨x,j,c,hx,e⟩ := hb
  rw [funext e]
  refine (wRegOn_const _).mul (WRegOn.boxPhi (f := x ∘ f) ?_ hr j)
  intro i
  obtain ⟨Q,hQ⟩ := hx i
  have h : S.RegOn V (fun z => Q.eval (f z)) := by
    clear hQ
    induction Q using Polynomial.induction_on' with
    | add _ _ ih jh =>
      simp only [Polynomial.eval_add]
      exact ih.add jh
    | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact (regOn_const _).mul (hf.pow n)
  apply h.congr hr
  intro y hy
  exact ⟨V, ho.mem_nhds hy, fun z hz => (hQ _ (hh z hz)).symm⟩

variable {ι D E : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup D] [AddCommGroup E]
  {b : Tilt p (Cp p) → ι → AinfC p}
  (T : ℝ) {m : ℕ}
  (F : (ι → ZMod (p^m)) →+ (D →+ E))

lemma mRegOn_blade (hb : ∀ i, S.WRegOn V (fun z => b z i)) :
    S.MRegOn V (fun z => blade T m (decode F (b z))) := by
  have h : S.MRegOn V (fun z => decode F (b z)) :=
    mRegOn_sum (f := fun i z => b z i • DA.map p (F (Pi.single i 1)))
      (fun i _ => .atom (hb i) _)
  exact (mRegOn_const _).add ((mRegOn_const _).comp
    ((mRegOn_const _).sub (h.comp (mRegOn_const _))))

theorem moves_swing [ShellAPI] [Finite D] [Finite E] [PPower p D] [PPower p E]
    {t : ℝ} (hT : 0 < T) (hD : ∀ x : D, (p^m) • x = 0) (ht : 0 ≤ t)
    (hb : ∀ i, S.WRegOn V (fun z => b z i)) :
    MovesOn S V (fun z => swing T m (decode F (b z)) t) where
  presented := by
    apply PresentedOn.images (plain p D E T m t) (delta t (start p D E T m))
      (fun _ z => blade T m (decode F (b z))) (valid_plain hT) ((valid_start E hT hD).delta t)
      (StepOn.const _) (fun _ _ x => (mRegOn_blade T F hb).app (mRegOn_const x))
    intro z _ u _
    exact (sup_eq_right.mpr (delta_le_swing T m (decode F (b z)) ht u)).symm
  harm := by
    simp_rw [cost_swing _ hT hD ht]
    exact BLine.harmOn_const _

end Analytic

end OAI.NumberTheory.Langlands.GaloisReciprocity.Passive
