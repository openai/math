module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.F.GoodEtale
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Measure
public import OAI.NumberTheory.Transcendence.MumfordTate.F.UnramModel

/-!
# Unramifiedness

The finite étale covers measuring all levels prime to `p` imply
unramifiedness for all prime-to-`p` realizations, since the action
on top labels is recorded by the action on the specialized values of the
separator.
-/

public section

namespace OAI.NumberTheory.Transcendence

open MumfordTate L F M Matrix Filter Arith.Local

namespace MumfordTate.F

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
variable {C : Core T F} {ρ : GQ →* GL T ZHat}
variable {p : Nat.Primes} {n : ℕ} [NeZero n]

lemma GoodModel.label_unram {l : Level C ρ n}
    (h : GoodModel C.toBase l.A p) (ha : AnchorGood C.toBase p)
    (ι : qbar →+* Qpbar p) (u : T → ZMod n) :
    ι (l.η u) ∈ unram p := by
  obtain ⟨s, hs⟩ := l.bijective.2 (Sum.elim 0 u)
  have ht : l.mark.top s = u := by ext; simp [Mark.top, hs]
  have he : C.sheetMap s l.separator = l.η u := ht ▸ Subtype.ext (l.separates s)
  rw [← he]
  exact h.sheet_unram ha s ι _

lemma GoodLevels.mod_trivial (h : GoodLevels C ρ p) (ha : AnchorGood C.toBase p)
    (ι : qbar →+* Qpbar p) {g} (hg : g ∈ inertia p)
    {σ : GQ} (hσ : ∀ x, ι (σ x) = g (ι x))
    (hn : p.val.Coprime n) :
    (ρ σ).val.map (ZHat.mod n) = (1 : Matrix T T ZHat).map (ZHat.mod n) := by
  obtain ⟨l, hl⟩ := h n hn
  apply ext_of_mulVec_single
  intro i
  rw [Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _), one_mulVec]
  let u : T → ZMod n := Pi.single i (1 : ZMod n)
  change labAct ρ σ u = u
  apply l.η_injective
  apply ι.injective
  rw [l.η_eqv, hσ]
  exact (mem_unram _).mp (hl.label_unram ha ι u) g hg

lemma GoodLevels.goodEtaleAt (h : GoodLevels C ρ p) (ha : AnchorGood C.toBase p)
    {X : Sys ⊥ T} (hr : Realizes X C ρ) :
    X.GoodEtaleAt p := by
  intro ℓ hℓ ι g hg σ hσ
  have hcop : p.val.Coprime ℓ.val :=
    (Nat.coprime_primes p.2 ℓ.2).mpr fun e => hℓ (Subtype.ext e.symm)
  rw [hr.rho, realize_apply]
  rw [← map_one (GeneralLinearGroup.map (ZHat.std ℓ))]
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply (ZHat.std_eq ℓ _ _).mpr
  refine PadicInt.ext_of_toZModPow.mp fun k => ?_
  rw [← ZHat.mod_prime_pow, ← ZHat.mod_prime_pow]
  exact congrArg (fun m => m i j) (h.mod_trivial ha ι hg hσ (hcop.pow_right k))

lemma tendsto_primes : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact Subtype.val_injective.tendsto_cofinite

lemma goodEtale_of_realizes {X : Sys ⊥ T} (hr : Realizes X C ρ)
    (h : ∀ᶠ p : Nat.Primes in cofinite, GoodLevels C ρ p) :
    X.GoodEtale := by
  unfold Groups.RSys.GoodEtale
  filter_upwards [h, tendsto_primes.eventually (eventually_anchorGood C.toBase)] with p hp ha
  exact hp.goodEtaleAt ha hr

end MumfordTate.F

namespace Groups.RSys

variable {K L : IntermediateField ℚ ℂ}
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {X : Sys K m} {Y : Sys K n}

lemma GoodEtale.base (h : X.GoodEtale) (le : K ≤ L) :
    (X.base le).GoodEtale :=
  h.mono fun _ hp ℓ hℓ ι g hg _ hσ => hp ℓ hℓ ι g hg _ hσ

lemma GoodEtale.subquotient (h : X.GoodEtale) (hy : Y.Subquotient X) :
    Y.GoodEtale := by
  obtain ⟨_, Z, i, q, hi, hinj, hq, hsurj⟩ := hy
  refine h.mono fun _ hp ℓ hℓ ι g hg σ hσ => ?_
  have hz (x) : (Z.rho ℓ σ).val *ᵥ x = x := by
    apply hinj
    rw [mulVec_mulVec, hi.rho_comm, hp ℓ hℓ ι g hg σ hσ, Units.val_one, Matrix.one_mul]
  apply Units.ext
  apply ext_of_mulVec_single
  intro j
  obtain ⟨x, hx⟩ := hsurj (Pi.single j 1)
  rw [← hx, Units.val_one, one_mulVec, mulVec_mulVec, ← hq.rho_comm, ← mulVec_mulVec, hz]

lemma GoodEtale.untwist {t : Sys K Unit}
    (h : (X.lineTwist t).GoodEtale) (ht : t.GoodEtale) :
    X.GoodEtale := by
  refine (h.and ht).mono fun _ hp ℓ hℓ ι g hg σ hσ => ?_
  simpa [hp.2 ℓ hℓ ι g hg σ hσ] using hp.1 ℓ hℓ ι g hg σ hσ

end Groups.RSys

namespace MumfordTate.F

open Groups

lemma goodEtale_of_measures {geo : GeoPred} {t : Sys ⊥ Unit}
    (hc : GeoClosed geo)
    (hm : Measures geo t (fun _ _ _ _ _ _ _ _ C ρ =>
      ∀ᶠ p : Nat.Primes in cofinite, GoodLevels C ρ p)) :
    AllSys geo (fun _ _ _ _ _ X => X.GoodEtale) := by
  have twisted : AllRat geo (fun _ _ _ X =>
      ∀ᶠ d : ℕ in atTop, (X.lineTwist (t.linePow d)).GoodEtale) := by
    intro _ _ _ X h
    apply (hm ⟨2, Nat.prime_two⟩ X h).mono
    rintro d ⟨T, F, _, _, _, _, Y, C, ρ, _, hr, hl, hs⟩
    exact (goodEtale_of_realizes hr hl).subquotient hs
  intro K _ _ _ _ Z hz
  obtain ⟨_, X, hx, hs⟩ := hc.descend hz
  obtain ⟨d, hh, ht⟩ := ((twisted _ hx).and (twisted _ (hc.tens ⊥).unit)).exists
  rw [RSys.unit_lineTwist] at ht
  exact ((hh.untwist ht).base bot_le).subquotient hs

end MumfordTate.F
end OAI.NumberTheory.Transcendence
