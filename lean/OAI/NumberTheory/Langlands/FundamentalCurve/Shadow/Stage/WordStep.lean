module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model
public import OAI.NumberTheory.Langlands.FundamentalCurve.Steps.Stone

/-!
# Step detection by a word
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

open Set Topology

variable {k W : Type} [Field k] {P : Pool W} {M : Type} {m : M → Model k P}

abbrev CrispSpec (B : Stage m) := PrimeSpectrum B.Chart

/-- Agreement on all idempotents from a single word. -/
def Shares (B : Stage m) (w : Finset P.I) (x y : B.CrispSpec) : Prop :=
  ∀ e ∈ B.word w, e * e = e → (e ∈ x.asIdeal ↔ e ∈ y.asIdeal)

variable (B : Stage m) {α β : Type*}

/-- Dependence on idempotents supported on one word. -/
def Crisp (f : B.CrispSpec → α) : Prop :=
  ∃ w, ∀ x y, B.Shares w x y → f x = f y

variable {B} {f : B.CrispSpec → α}

theorem Crisp.const (a : α) : B.Crisp (fun _ => a) :=
  ⟨∅, fun _ _ _ => rfl⟩

theorem Crisp.post (h : B.Crisp f) (g : α → β) :
    B.Crisp (fun x => g (f x)) :=
  ⟨_, fun x y j => congrArg g (h.choose_spec x y j)⟩

theorem Shares.mono {x y v w} (h : B.Shares w x y) (le : v ≤ w) : B.Shares v x y :=
  fun e m => h e (B.word_mono le m)

theorem Crisp.prod (h : B.Crisp f) {g : B.CrispSpec → β} (k : B.Crisp g) :
    B.Crisp (fun x => (f x,g x)) := by
  classical
  obtain ⟨v,h⟩ := h
  obtain ⟨w,k⟩ := k
  exact ⟨v ⊔ w, fun x y j => Prod.ext (h x y (j.mono le_sup_left)) (k x y (j.mono le_sup_right))⟩

private abbrev Events (R : Type) [CommRing R] := {e : R // e * e = e}

variable {R : Type} [CommRing R]

private def bit : C(PrimeSpectrum R, Events R → Bool) := by
  classical
  refine ⟨fun x e => if e.val ∈ x.asIdeal then true else false, ?_⟩
  refine continuous_pi fun e => ?_
  have he : IsClopen {x : PrimeSpectrum R | e.val ∈ x.asIdeal} := by
    have h := PrimeSpectrum.isClopen_basicOpen_of_mul_add e.val (1-e.val)
      (by rw [mul_sub, mul_one, e.property, sub_self]) (by simp)
    change IsClopen {x : PrimeSpectrum R | e.val ∈ x.asIdeal}ᶜ at h
    simpa using h.compl
  exact continuous_const.if (by rw [he.frontier_eq]; simp) continuous_const

private theorem bit_eq {x y : PrimeSpectrum R} (e : R) (he : e * e = e)
    (h : bit x = bit y) : e ∈ x.asIdeal ↔ e ∈ y.asIdeal := by
  simpa [bit] using congrFun h ⟨e,he⟩

/-- CrispSpec map for the subalgebra. -/
abbrev wordSpec (B : Stage m) (w : Finset P.I) :
    C(B.CrispSpec, PrimeSpectrum ↥(B.word w)) :=
  ⟨_, PrimeSpectrum.continuous_comap (B.word w).val⟩

theorem Crisp.step {f : C(B.CrispSpec,ℂ)} (h : B.Crisp f) :
    ∃ w, ∃ g : Steps (PrimeSpectrum ↥(B.word w)), (Steps.map (B.wordSpec w) g).val = f := by
  obtain ⟨w, hw⟩ := h
  let A := B.word w
  have hd : DenseRange (B.wordSpec w) :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical A.val.toRingHom).mpr
      (le_trans ((RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective).le bot_le)
  let Z := ↥(range (bit (R := A)))
  let p : C(PrimeSpectrum A, Z) :=
    ⟨Set.rangeFactorization bit, bit.continuous.subtype_mk _⟩
  let q := p.comp (B.wordSpec w)
  have hz : DenseRange q :=
    (show Function.Surjective p from Set.rangeFactorization_surjective).denseRange.comp hd p.continuous
  have hq : IsQuotientMap q :=
    q.continuous.isClosedMap.isQuotientMap q.continuous fun z => by
      rw [← Set.mem_range, ← q.continuous.isClosedMap.isClosed_range.closure_eq]
      exact hz z
  have hh : Function.FactorsThrough f q := by
    intro x y e
    refine hw x y fun a m b =>
      bit_eq (x := B.wordSpec w x) (y := B.wordSpec w y) ⟨a,m⟩ (Subtype.ext b)
        (congrArg Subtype.val e)
  have : CompactSpace Z := isCompact_iff_compactSpace.mp (isCompact_range bit.continuous)
  exact ⟨w, Steps.map p ⟨_, Steps.profinite (hq.lift f hh)⟩, hq.lift_comp f hh⟩

theorem Crisp.steps {f : C(B.CrispSpec,ℂ)} (h : B.Crisp f) : f ∈ Steps B.CrispSpec := by
  obtain ⟨w,g,rfl⟩ := h.step
  exact (Steps.map _ g).property

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
