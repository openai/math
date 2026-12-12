module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiInterface
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Eisen
public import OAI.NumberTheory.Transcendence.Modularity.Residual.Basic
public import OAI.NumberTheory.Transcendence.Modularity.LLC.EDomAW

/-!
# Away eigenconditions on scalar symbols

We treat eigenconditions on symbols rather than on parabolic classes,
so eigenconditions make literal sense at all levels. A nonzero
eigen-symbol remains nonzero on parabolic classes at any deeper level.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

namespace Pat.MZ

open Nat (Primes)
open Arith Arith.Local Filter LLC

variable {p q : Primes} {ρ : Res p}

abbrev Sym (p : Primes) := Ind → kBar p

abbrev rep (p : Primes) : Rep (kBar p) GLAd := raw _ (kBar p)

abbrev shiftOp (p : Primes) (g : GLAd) : Module.End (kBar p) (Sym p) := (rep p).ρ g

abbrev T (p : Primes) (v : Primes) : Module.End (kBar p) (Sym p) := GLAd.opT (rep p) v

abbrev S (p : Primes) (v : Primes) : Module.End (kBar p) (Sym p) := GLAd.opS (rep p) v

def eis (p : Primes) (v : Primes) : Module.End (kBar p) (Sym p) :=
  T p v - (v.val + 1 : kBar p) • (1 : Module.End (kBar p) (Sym p))

abbrev SymAt (p : Primes) (m : Lvl) : Submodule (kBar p) (Sym p) := Scalar (K m) (kBar p)

variable {m n : Lvl} {v : Primes} {x : Sym p}

lemma eis_apply (v) (x : Sym p) :
    eis p v x = T p v x - (v.val + 1 : kBar p) • x := rfl

/-- Level spherical at v. -/
def HasK (m : Lvl) (v : Primes) := ∀ g ∈ GLq.K v, GLAd.single v g ∈ K m

lemma ae_HasK (m : Lvl) : ∀ᶠ v in cofinite, HasK m v :=
  R.eventually_single GLq.K (K_co m).nhds

lemma HasK.low (m : DLvl v 0) : HasK m v :=
  fun g hg => (single_mem_K ..).mpr (by simpa)

lemma HasK.sym (hv : HasK m v) (hx : x ∈ SymAt p m) :
    x ∈ GLAd.fixedAt (rep p) (GLq.K v) :=
  GLAd.fixed_le_fixedAt _ hv (trivialOn_trivial.fixed hx.2)

lemma shift_mem {g : GLAd} (hg : Dom m n g) (hx : x ∈ SymAt p m) :
    shiftOp p g x ∈ SymAt p n :=
  (Scalar.pull g hg.2 ⟨_, hx⟩).prop

lemma SymAt_mono (hle : m ≤ n) : SymAt p m ≤ SymAt p n :=
  fun _ hx => by simpa [shiftOp] using shift_mem (Dom.one hle) hx

lemma S_mem (v) (hx : x ∈ SymAt p m) : S p v x ∈ SymAt p m :=
  opS_symbols v hx

lemma T_mem [GLq.Hecke] (hv : HasK m v) (hx : x ∈ SymAt p m) : T p v x ∈ SymAt p m :=
  opT_scalar (K_le m) hv hx

lemma eis_mem [GLq.Hecke] (hv : HasK m v) (hx : x ∈ SymAt p m) :
    eis p v x ∈ SymAt p m :=
  sub_mem (T_mem hv hx) (Submodule.smul_mem _ _ hx)

lemma eis_T (v w) (x : Sym p) :
    eis p v (T p w x) = T p w (eis p v x) := by
  simp only [eis_apply, map_sub, map_smul]
  exact congrArg (· - _) (LinearMap.congr_fun (GLAd.commute_opT_opT (rep p) v w).eq x)

lemma eis_S (v w) (x : Sym p) :
    eis p v (S p w x) = S p w (eis p v x) := by
  simp only [eis_apply, map_sub, map_smul]
  exact congrArg (· - _) (LinearMap.congr_fun (GLAd.commute_opT_opS (rep p) v w).eq x)

lemma eis_shift [GLq.Hecke] (hv : HasK m v) {g : GLAd} (hg : g ∈ GLAd.K)
    (hx : x ∈ SymAt p m) :
    eis p v (shiftOp p g x) = shiftOp p g (eis p v x) := by
  simp only [eis_apply, map_sub, map_smul]
  exact congrArg (· - _) (GLAd.opT_comm_ρ_of_fixed (hv.sym hx) ((GLAd.mem_K _).mp hg v))

def EigenAt (ρ : Res p) (v : Primes) (x : Sym p) :=
  T p v x = ρ.toBar.tr (FrobQ v) • x ∧ S p v x = x

/-- Residual eigen-symbol equation, away from a finite set. -/
def Eigen (ρ : Res p) (x : Sym p) :=
  ∀ᶠ v in cofinite, EigenAt ρ v x

def eps (ρ : Res p) (v : Primes) :=
  ρ.toBar.tr (FrobQ v) - (v.val + 1 : kBar p)

lemma EigenAt.eis_eval (h : EigenAt ρ v x) : eis p v x = eps ρ v • x := by
  rw [eis_apply, h.1, eps, sub_smul]

lemma exists_aux [FrobeniusDensity] (hρ : ρ.Good) (m : Lvl)
    {P : Primes → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∃ v, P v ∧ v.val ≡ 1 [MOD m.val] ∧ eps ρ v ≠ 0 := by
  obtain ⟨v, hv, hc, hn⟩ := hρ.exists_aux P h (mul_ne_zero m.ne p.prop.ne_zero)
  refine ⟨v, hv, hc.of_dvd (dvd_mul_right ..), ?_⟩
  have hv1 : (v.val : ZMod p) = 1 := by
    rw [(ZMod.natCast_eq_natCast_iff ..).mpr (hc.of_dvd (dvd_mul_left ..)), Nat.cast_one]
  rw [eps, sub_ne_zero, Res.toBar, GR.tr_map]
  simpa using (algebraMap (ZMod p) (kBar p)).injective.ne
    (show ρ.tr (FrobQ v) ≠ v.val + 1 by rwa [hv1, one_add_one_eq_two])

def Boundary (x : Sym p) (m : Lvl) :=
  ∃ hx : x ∈ SymAt p m, Scalar.restrict ⟨_, hx⟩ = 0

lemma Boundary.eis_zero [ParBoundary] (hx : Boundary x m)
    (hv : v.val ≡ 1 [MOD m.val]) : eis p v x = 0 := by
  obtain ⟨_, hx⟩ := hx
  exact sub_eq_zero.mpr (ParBoundary.opT_ker m.ne le_rfl (K_le m) hv _ hx)

lemma Boundary.eigen_zero [ParBoundary] [FrobeniusDensity]
    (hx : Boundary x m) (he : Eigen ρ x) (hρ : ρ.Good) : x = 0 := by
  obtain ⟨_, hv, hc, hn⟩ := exists_aux hρ m he
  exact (smul_eq_zero.mp (hv.eis_eval.symm.trans (hx.eis_zero hc))).resolve_left hn

lemma exists_eis_zero [ParBoundary] [FrobeniusDensity]
    (hρ : ρ.Good) {B : Submodule (kBar p) (Sym p)}
    (hf : Module.Finite (kBar p) B) (hb : ∀ x ∈ B, ∃ m, Boundary x m)
    {P : Primes → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∃ v, P v ∧ eps ρ v ≠ 0 ∧ ∀ x ∈ B, eis p v x = 0 := by
  let b := Module.finBasis (kBar p) B
  choose n hn using fun i => hb _ (b i).prop
  obtain ⟨m, hm⟩ := (eventually_all.mpr fun i => eventually_ge_atTop (n i)).exists
  obtain ⟨v, hv, hc, hne⟩ := exists_aux hρ m h
  have : (eis p v).comp B.subtype = 0 :=
    b.ext (fun i => (hn i).eis_zero (hc.of_dvd (hm i)))
  exact ⟨v, hv, hne, fun x hx => LinearMap.congr_fun this ⟨x, hx⟩⟩


end Pat.MZ
end OAI.NumberTheory.Transcendence.Modularity
